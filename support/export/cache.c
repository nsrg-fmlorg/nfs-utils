/*
 * Handle communication with knfsd internal cache
 *
 * We open /proc/net/rpc/{auth.unix.ip,nfsd.export,nfsd.fh}/channel
 * and listen for requests (using my_svc_run)
 *
 */

#ifdef HAVE_CONFIG_H
#include <config.h>
#endif

#include <sys/sysmacros.h>
#include <sys/types.h>
#include <sys/select.h>
#include <sys/signalfd.h>
#include <sys/stat.h>
#include <sys/vfs.h>
#include <sys/wait.h>
#include <time.h>
#include <signal.h>
#include <netinet/in.h>
#include <arpa/inet.h>
#include <unistd.h>
#include <fcntl.h>
#include <errno.h>
#include <ctype.h>
#include <pwd.h>
#include <grp.h>
#include <mntent.h>
#include "misc.h"
#include "nfsd_path.h"
#include "nfslib.h"
#include "exportfs.h"
#include "export.h"
#include "pseudoflavors.h"
#include "xcommon.h"
#include "reexport.h"
#include "fsloc.h"

#include <netlink/genl/genl.h>
#include <netlink/genl/ctrl.h>
#include <netlink/msg.h>
#include <netlink/attr.h>
#include "compat.h"

#ifdef USE_SYSTEM_NFSD_NETLINK_H
#include <linux/nfsd_netlink.h>
#else
#include "nfsd_netlink.h"
#endif

#ifdef USE_SYSTEM_SUNRPC_NETLINK_H
#include <linux/sunrpc_netlink.h>
#else
#include "sunrpc_netlink.h"
#endif

#ifdef USE_BLKID
#include "blkid/blkid.h"
#endif

enum nfsd_fsid {
	FSID_DEV = 0,
	FSID_NUM,
	FSID_MAJOR_MINOR,
	FSID_ENCODE_DEV,
	FSID_UUID4_INUM,
	FSID_UUID8,
	FSID_UUID16,
	FSID_UUID16_INUM,
};

#undef is_mountpoint
static int is_mountpoint(const char *path)
{
	return check_is_mountpoint(path, nfsd_path_lstat);
}

static ssize_t cache_read(int fd, char *buf, size_t len)
{
	return nfsd_path_read(fd, buf, len);
}

static ssize_t cache_write(int fd, void *buf, size_t len)
{
	return nfsd_path_write(fd, buf, len);
}

static bool path_lookup_error(int err)
{
	switch (err) {
	case ELOOP:
	case ENAMETOOLONG:
	case ENOENT:
	case ENOTDIR:
	case EACCES:
		return 1;
	}
	return 0;
}

/*
 * Support routines for text-based upcalls.
 * Fields are separated by spaces.
 * Fields are either mangled to quote space tab newline slosh with slosh
 * or a hexified with a leading \x
 * Record is terminated with newline.
 *
 */

#define INITIAL_MANAGED_GROUPS 100
#define MANAGED_GROUPS_ERROR_TTL 5

extern int use_ipaddr;
extern int manage_gids;
extern int no_netlink;

static void auth_unix_ip(int f)
{
	/* requests are
	 *  class IP-ADDR
	 * Ignore if class != "nfsd"
	 * Otherwise find domainname and write back:
	 *
	 *  "nfsd" IP-ADDR expiry domainname
	 */
	char class[20];
	char ipaddr[INET6_ADDRSTRLEN + 1];
	char *client = NULL;
	struct addrinfo *ai = NULL;
	struct addrinfo *tmp = NULL;
	char buf[RPC_CHAN_BUF_SIZE], *bp;
	int blen;

	blen = read(f, buf, sizeof(buf));
	if (blen <= 0 || buf[blen-1] != '\n') return;
	buf[blen-1] = 0;

	xlog(D_CALL, "auth_unix_ip: inbuf '%s'", buf);

	bp = buf;

	if (qword_get(&bp, class, 20) <= 0 ||
	    strcmp(class, "nfsd") != 0)
		return;

	if (qword_get(&bp, ipaddr, sizeof(ipaddr) - 1) <= 0)
		return;

	tmp = host_pton(ipaddr);
	if (tmp == NULL)
		return;

	auth_reload();

	/* addr is a valid address, find the domain name... */
	ai = client_resolve(tmp->ai_addr);
	if (ai) {
		client = client_compose(ai);
		nfs_freeaddrinfo(ai);
	}
	if (!client)
		xlog(D_AUTH, "failed authentication for IP %s", ipaddr);
	else if	(!use_ipaddr)
		xlog(D_AUTH, "successful authentication for IP %s as %s",
		     ipaddr, *client ? client : "DEFAULT");
	else
		xlog(D_AUTH, "successful authentication for IP %s",
			     ipaddr);

	bp = buf; blen = sizeof(buf);
	qword_add(&bp, &blen, "nfsd");
	qword_add(&bp, &blen, ipaddr);
	qword_adduint(&bp, &blen, time(0) + default_ttl);
	if (use_ipaddr && client) {
		memmove(ipaddr + 1, ipaddr, strlen(ipaddr) + 1);
		ipaddr[0] = '$';
		qword_add(&bp, &blen, ipaddr);
	} else if (client)
		qword_add(&bp, &blen, *client?client:"DEFAULT");
	qword_addeol(&bp, &blen);
	if (blen <= 0 || write(f, buf, bp - buf) != bp - buf)
		xlog(L_ERROR, "auth_unix_ip: error writing reply");

	xlog(D_CALL, "auth_unix_ip: client %p '%s'", client, client?client: "DEFAULT");

	free(client);
	nfs_freeaddrinfo(tmp);

}

/* A directory-service error is not authoritative evidence of a missing user. */
static int passwd_lookup_ttl(const struct passwd *pw, int err)
{
	if (pw)
		return default_ttl;

	/* getpwuid() implementations use these values for "not found". */
	switch (err) {
	case 0:
	case ENOENT:
	case ESRCH:
	case EBADF:
	case EPERM:
		return default_ttl;
	}

	/* Answer the upcall, but let an active client trigger a new lookup soon. */
	return default_ttl < MANAGED_GROUPS_ERROR_TTL ?
		default_ttl : MANAGED_GROUPS_ERROR_TTL;
}

static void auth_unix_gid(int f)
{
	/* Request are
	 *  uid
	 * reply is
	 *  uid expiry count list of group ids
	 */
	uid_t uid;
	struct passwd *pw;
	static gid_t *groups = NULL;
	static int groups_len = 0;
	gid_t *more_groups;
	int ngroups;
	int rv, i;
	int ttl;
	char buf[RPC_CHAN_BUF_SIZE], *bp;
	int blen;

	if (groups_len == 0) {
		groups = malloc(sizeof(gid_t) * INITIAL_MANAGED_GROUPS);
		if (!groups)
			return;

		groups_len = INITIAL_MANAGED_GROUPS;
	}

	ngroups = groups_len;

	blen = read(f, buf, sizeof(buf));
	if (blen <= 0 || buf[blen-1] != '\n') return;
	buf[blen-1] = 0;

	bp = buf;
	if (qword_get_uint(&bp, &uid) != 0)
		return;

	errno = 0;
	pw = getpwuid(uid);
	ttl = passwd_lookup_ttl(pw, errno);
	if (!pw)
		rv = -1;
	else {
		rv = getgrouplist(pw->pw_name, pw->pw_gid, groups, &ngroups);
		if (rv == -1 && ngroups >= groups_len) {
			more_groups = realloc(groups, sizeof(gid_t)*ngroups);
			if (!more_groups)
				rv = -1;
			else {
				groups = more_groups;
				groups_len = ngroups;
				rv = getgrouplist(pw->pw_name, pw->pw_gid,
						  groups, &ngroups);
			}
		}
	}

	bp = buf; blen = sizeof(buf);
	qword_adduint(&bp, &blen, uid);
	qword_adduint(&bp, &blen, time(0) + ttl);
	if (rv >= 0) {
		qword_adduint(&bp, &blen, ngroups);
		for (i=0; i<ngroups; i++)
			qword_adduint(&bp, &blen, groups[i]);
	} else
		qword_adduint(&bp, &blen, 0);
	qword_addeol(&bp, &blen);
	if (blen <= 0 || write(f, buf, bp - buf) != bp - buf)
		xlog(L_ERROR, "auth_unix_gid: error writing reply");
}

static int match_crossmnt_fsidnum(uint32_t parsed_fsidnum, char *path)
{
	uint32_t fsidnum;

	if (reexpdb_fsidnum_by_path(path, &fsidnum, 0) == 0)
		return 0;

	return fsidnum == parsed_fsidnum;
}

#ifdef USE_BLKID
static const char *get_uuid_blkdev(char *path)
{
	/* We set *safe if we know that we need the
	 * fsid from statfs too.
	 */
	static blkid_cache cache = NULL;
	struct stat stb;
	char *devname;
	blkid_tag_iterate iter;
	blkid_dev dev;
	const char *type;
	const char *val, *uuid = NULL;

	if (cache == NULL)
		blkid_get_cache(&cache, NULL);

	if (nfsd_path_stat(path, &stb) != 0)
		return NULL;
	devname = blkid_devno_to_devname(stb.st_dev);
	if (!devname)
		return NULL;
	dev = blkid_get_dev(cache, devname, BLKID_DEV_NORMAL);
	free(devname);
	if (!dev)
		return NULL;
	iter = blkid_tag_iterate_begin(dev);
	if (!iter)
		return NULL;
	while (blkid_tag_next(iter, &type, &val) == 0) {
		if (strcmp(type, "UUID") == 0)
			uuid = val;
		if (strcmp(type, "TYPE") == 0 &&
		    strcmp(val, "btrfs") == 0) {
			uuid = NULL;
			break;
		}
	}
	blkid_tag_iterate_end(iter);
	return uuid;
}
#else
#define get_uuid_blkdev(path) (NULL)
#endif

static int get_uuid(const char *val, size_t uuidlen, char *u)
{
	/* extract hex digits from uuidstr and compose a uuid
	 * of the given length (max 16), xoring bytes to make
	 * a smaller uuid.
	 */
	size_t i = 0;
	
	memset(u, 0, uuidlen);
	for ( ; *val ; val++) {
		int c = *val;
		if (!isxdigit(c))
			continue;
		if (isalpha(c)) {
			if (isupper(c))
				c = c - 'A' + 10;
			else
				c = c - 'a' + 10;
		} else
			c = c - '0' + 0;
		if ((i&1) == 0)
			c <<= 4;
		u[i/2] ^= (char)c;
		i++;
		if (i == uuidlen*2)
			i = 0;
	}
	return 1;
}


/*
 * Don't ask libblkid for these filesystems. Note that BTRF is ignored, because
 * we generate the identifier from statfs->f_fsid. The rest are network or
 * pseudo filesystems. (See <linux/magic.h> for the basic IDs.)
 */
static const unsigned long nonblkid_filesystems[] = {
    0x2fc12fc1,    /* ZFS_SUPER_MAGIC */
    0x9123683E,    /* BTRFS_SUPER_MAGIC */
    0xFF534D42,    /* CIFS_MAGIC_NUMBER */
    0x1373,        /* DEVFS_SUPER_MAGIC */
    0x73757245,    /* CODA_SUPER_MAGIC */
    0x564C,        /* NCP_SUPER_MAGIC */
    0x6969,        /* NFS_SUPER_MAGIC */
    0x9FA0,        /* PROC_SUPER_MAGIC */
    0x62656572,    /* SYSFS_MAGIC */
    0x517B,        /* SMB_SUPER_MAGIC */
    0x01021994,    /* TMPFS_SUPER_MAGIC */
    0        /* last */
};

static int uuid_by_path(char *path, int type, size_t uuidlen, char *uuid)
{
	/* get a uuid for the filesystem found at 'path'.
	 * There are several possible ways of generating the
	 * uuids (types).
	 * Type 0 is used for new filehandles, while other types
	 * may be used to interpret old filehandle - to ensure smooth
	 * forward migration.
	 * We return 1 if a uuid was found (and it might be worth 
	 * trying the next type) or 0 if no more uuid types can be
	 * extracted.
	 */

	/* Possible sources of uuid are
	 * - blkid uuid
	 * - statfs uuid
	 *
	 * On some filesystems (e.g. vfat) the statfs uuid is simply an
	 * encoding of the device that the filesystem is mounted from, so
	 * it we be very bad to use that (as device numbers change).  blkid
	 * must be preferred.
	 * On other filesystems (e.g. btrfs) the statfs uuid contains
	 * important info that the blkid uuid cannot contain:  This happens
	 * when multiple subvolumes are exported (they have the same
	 * blkid uuid but different statfs uuids).
	 * We rely on get_uuid_blkdev *knowing* which is which and not returning
	 * a uuid for filesystems where the statfs uuid is better.
	 *
	 */
	struct statfs st;
	char fsid_val[17];
	const char *blkid_val = NULL;
	const char *val;
	int rc;

	rc = nfsd_path_statfs(path, &st);

	if (type == 0 && rc == 0) {
		const unsigned long *bad;
		for (bad = nonblkid_filesystems; *bad; bad++) {
			if (*bad == (unsigned long)st.f_type)
				break;
		}
		if (*bad == 0)
			blkid_val = get_uuid_blkdev(path);
	}

	if (rc == 0 &&
	    (st.f_fsid.__val[0] || st.f_fsid.__val[1]))
		snprintf(fsid_val, 17, "%08x%08x",
			 st.f_fsid.__val[0], st.f_fsid.__val[1]);
	else
		fsid_val[0] = 0;

	if (blkid_val && (type--) == 0)
		val = blkid_val;
	else if (fsid_val[0] && (type--) == 0)
		val = fsid_val;
	else
		return 0;

	get_uuid(val, uuidlen, uuid);
	return 1;
}

/* Iterate through /etc/mtab, finding mountpoints
 * at or below a given path
 */
static char *next_mnt(void **v, char *p)
{
	FILE *f;
	struct mntent *me;
	size_t l = strlen(p);

	if (*v == NULL) {
		f = setmntent("/etc/mtab", "r");
		*v = f;
	} else
		f = *v;
	while ((me = getmntent(f)) != NULL && l >= 1) {
		char *mnt_dir = nfsd_path_strip_root(me->mnt_dir);

		if (!mnt_dir)
			continue;

		/* Everything below "/" is a proper sub-mount */
		if (strcmp(p, "/") == 0)
			return mnt_dir;

		if (strncmp(mnt_dir, p, l) == 0 && mnt_dir[l] == '/')
			return mnt_dir;
	}
	endmntent(f);
	*v = NULL;
	return NULL;
}

/* same_path() check is two paths refer to the same directory.
 * We don't rely on 'strcmp()' as some filesystems support case-insensitive
 * names and we might have two different names for the one directory.
 * Theoretically the lengths of the names could be different, but the
 * number of components must be the same.
 * So if the paths have the same number of components (but aren't identical)
 * we ask the kernel if they are the same thing.
 * By preference we use name_to_handle_at(), as the mntid it returns
 * will distinguish between bind-mount points.  If that isn't available
 * we fall back on lstat, which is usually good enough.
 */
static inline int count_slashes(char *p)
{
	int cnt = 0;
	while (*p)
		if (*p++ == '/')
			cnt++;
	return cnt;
}

#if defined(HAVE_STRUCT_FILE_HANDLE)
static int check_same_path_by_handle(const char *child, const char *parent)
{
	struct {
		struct file_handle fh;
		unsigned char handle[128];
	} fchild, fparent;
	int mnt_child, mnt_parent;

	fchild.fh.handle_bytes = 128;
	fparent.fh.handle_bytes = 128;

	/* This process should have the CAP_DAC_READ_SEARCH capability */
	if (nfsd_name_to_handle_at(AT_FDCWD, child, &fchild.fh, &mnt_child, 0) < 0)
		return -1;
	if (nfsd_name_to_handle_at(AT_FDCWD, parent, &fparent.fh, &mnt_parent, 0) < 0) {
		/* If the child resolved, but the parent did not, they differ */
		if (path_lookup_error(errno))
			return 0;
		/* Otherwise, we just don't know */
		return -1;
	}

	if (mnt_child != mnt_parent ||
	    fchild.fh.handle_bytes != fparent.fh.handle_bytes ||
	    fchild.fh.handle_type != fparent.fh.handle_type ||
	    memcmp(fchild.handle, fparent.handle,
		   fchild.fh.handle_bytes) != 0)
		return 0;

	return 1;
}
#else
static int check_same_path_by_handle(const char *child, const char *parent)
{
	errno = ENOSYS;
	return -1;
}
#endif

static int check_same_path_by_inode(const char *child, const char *parent)
{
	struct stat sc, sp;

	/* This is nearly good enough.  However if a directory is
	 * bind-mounted in two places and both are exported, it
	 * could give a false positive
	 */
	if (nfsd_path_lstat(child, &sc) != 0)
		return 0;
	if (nfsd_path_lstat(parent, &sp) != 0)
		return 0;
	if (sc.st_dev != sp.st_dev)
		return 0;
	if (sc.st_ino != sp.st_ino)
		return 0;

	return 1;
}

static int same_path(char *child, char *parent, int len)
{
	static char p[PATH_MAX];
	int err;

	if (len <= 0)
		len = strlen(child);
	strncpy(p, child, len);
	p[len] = 0;
	if (strcmp(p, parent) == 0)
		return 1;

	/* If number of '/' are different, they must be different */
	if (count_slashes(p) != count_slashes(parent))
		return 0;

	/* Try to use filehandle approach before falling back to stat() */
	err = check_same_path_by_handle(p, parent);
	if (err != -1)
		return err;
	return check_same_path_by_inode(p, parent);
}

static int is_subdirectory(char *child, char *parent)
{
	/* Check is child is strictly a subdirectory of
	 * parent or a more distant descendant.
	 */
	size_t l = strlen(parent);

	if (strcmp(parent, "/") == 0 && child[1] != 0)
		return 1;

	return (same_path(child, parent, l) && child[l] == '/');
}

static int path_matches(nfs_export *exp, char *path)
{
	/* Does the path match the export?  I.e. is it an
	 * exact match, or does the export have CROSSMOUNT, and path
	 * is a descendant?
	 */
	return same_path(path, exp->m_export.e_path, 0)
		|| ((exp->m_export.e_flags & NFSEXP_CROSSMOUNT)
		    && is_subdirectory(path, exp->m_export.e_path));
}

static int
export_matches(nfs_export *exp, char *dom, char *path, struct addrinfo *ai)
{
	return path_matches(exp, path) && client_matches(exp, dom, ai);
}

/* True iff e1 is a child of e2 (or descendant) and e2 has crossmnt set: */
static bool subexport(struct exportent *e1, struct exportent *e2)
{
	char *p1 = e1->e_path, *p2 = e2->e_path;

	return e2->e_flags & NFSEXP_CROSSMOUNT
		&& is_subdirectory(p1, p2);
}

struct parsed_fsid {
	int fsidtype;
	/* We could use a union for this, but it would be more
	 * complicated; why bother? */
	uint64_t inode;
	unsigned int minor;
	unsigned int major;
	uint32_t fsidnum;
	size_t uuidlen;
	char *fhuuid;
};

static int parse_fsid(int fsidtype, int fsidlen, char *fsid,
		struct parsed_fsid *parsed)
{
	uint32_t dev;
	uint32_t inode32;

	memset(parsed, 0, sizeof(*parsed));
	parsed->fsidtype = fsidtype;
	switch(fsidtype) {
	case FSID_DEV: /* 4 bytes: 2 major, 2 minor, 4 inode */
		if (fsidlen != 8)
			return -1;
		memcpy(&dev, fsid, 4);
		memcpy(&inode32, fsid+4, 4);
		parsed->inode = inode32;
		parsed->major = ntohl(dev)>>16;
		parsed->minor = ntohl(dev) & 0xFFFF;
		break;

	case FSID_NUM: /* 4 bytes - fsid */
		if (fsidlen != 4)
			return -1;
		memcpy(&parsed->fsidnum, fsid, 4);
		break;

	case FSID_MAJOR_MINOR: /* 12 bytes: 4 major, 4 minor, 4 inode
		 * This format is never actually used but was
		 * an historical accident
		 */
		if (fsidlen != 12)
			return -1;
		memcpy(&dev, fsid, 4);
		parsed->major = ntohl(dev);
		memcpy(&dev, fsid+4, 4);
		parsed->minor = ntohl(dev);
		memcpy(&inode32, fsid+8, 4);
		parsed->inode = inode32;
		break;

	case FSID_ENCODE_DEV: /* 8 bytes: 4 byte packed device number, 4 inode */
		/* This is *host* endian, not net-byte-order, because
		 * no-one outside this host has any business interpreting it
		 */
		if (fsidlen != 8)
			return -1;
		memcpy(&dev, fsid, 4);
		memcpy(&inode32, fsid+4, 4);
		parsed->inode = inode32;
		parsed->major = (dev & 0xfff00) >> 8;
		parsed->minor = (dev & 0xff) | ((dev >> 12) & 0xfff00);
		break;

	case FSID_UUID4_INUM: /* 4 byte inode number and 4 byte uuid */
		if (fsidlen != 8)
			return -1;
		memcpy(&inode32, fsid, 4);
		parsed->inode = inode32;
		parsed->uuidlen = 4;
		parsed->fhuuid = fsid+4;
		break;
	case FSID_UUID8: /* 8 byte uuid */
		if (fsidlen != 8)
			return -1;
		parsed->uuidlen = 8;
		parsed->fhuuid = fsid;
		break;
	case FSID_UUID16: /* 16 byte uuid */
		if (fsidlen != 16)
			return -1;
		parsed->uuidlen = 16;
		parsed->fhuuid = fsid;
		break;
	case FSID_UUID16_INUM: /* 8 byte inode number and 16 byte uuid */
		if (fsidlen != 24)
			return -1;
		memcpy(&parsed->inode, fsid, 8);
		parsed->uuidlen = 16;
		parsed->fhuuid = fsid+8;
		break;
	}
	return 0;
}

static int match_fsid(struct parsed_fsid *parsed, nfs_export *exp, char *path)
{
	struct stat stb;
	int type;
	char u[16];

	if (nfsd_path_stat(path, &stb) != 0)
		goto path_error;
	if (!S_ISDIR(stb.st_mode) && !S_ISREG(stb.st_mode))
		goto nomatch;

	switch (parsed->fsidtype) {
	case FSID_DEV:
	case FSID_MAJOR_MINOR:
	case FSID_ENCODE_DEV:
		if (stb.st_ino != parsed->inode)
			goto nomatch;
		if (parsed->major != major(stb.st_dev) ||
		    parsed->minor != minor(stb.st_dev))
			goto nomatch;
		goto match;
	case FSID_NUM:
		if (((exp->m_export.e_flags & NFSEXP_FSID) == 0 ||
		     exp->m_export.e_fsid != parsed->fsidnum)) {
			if ((exp->m_export.e_flags & NFSEXP_CROSSMOUNT) && exp->m_export.e_reexport != REEXP_NONE &&
			    match_crossmnt_fsidnum(parsed->fsidnum, path))
				goto match;

			goto nomatch;
		}
		goto match;
	case FSID_UUID4_INUM:
	case FSID_UUID16_INUM:
		if (stb.st_ino != parsed->inode)
			goto nomatch;
		goto check_uuid;
	case FSID_UUID8:
	case FSID_UUID16:
		errno = 0;
		if (!is_mountpoint(path)) {
			if (!errno)
				goto nomatch;
			goto path_error;
		}
	check_uuid:
		if (exp->m_export.e_uuid) {
			get_uuid(exp->m_export.e_uuid, parsed->uuidlen, u);
			if (memcmp(u, parsed->fhuuid, parsed->uuidlen) == 0)
				goto match;
		}
		else
			for (type = 0;
			     uuid_by_path(path, type, parsed->uuidlen, u);
			     type++)
				if (memcmp(u, parsed->fhuuid, parsed->uuidlen) == 0)
					goto match;
	}
nomatch:
	return 0;
match:
	return 1;
path_error:
	if (path_lookup_error(errno))
		goto nomatch;
	return -1;
}

static struct addrinfo *lookup_client_addr(char *dom)
{
	struct addrinfo *ret;
	struct addrinfo *tmp;

	dom++; /* skip initial "$" */

	tmp = host_pton(dom);
	if (tmp == NULL)
		return NULL;
	ret = client_resolve(tmp->ai_addr);
	nfs_freeaddrinfo(tmp);
	return ret;
}

#define RETRY_SEC 120

/*
 * Cap on each retry queue.  A request is deferred when we cannot yet say
 * whether its path or fsid is exportable, and the client picks the fsid out of
 * the filehandle it sends, so the queues are reachable from the network: any
 * export with an unmounted "mountpoint" makes lookup_fsid() defer every fsid it
 * cannot match, invented ones included.  Queuing is only an optimisation - the
 * kernel repeats the upcall when the client retries - so refusing to grow past
 * this costs latency, not correctness.
 */
#define MAX_DELAYED 1024

/*
 * Has the queue holding @count entries hit the cap?  Warns once when it fills,
 * and arms the warning again only once it has properly drained, so a queue
 * sitting at the limit does not turn into a stream of log messages.
 */
static bool delayed_is_full(unsigned int count, bool *warned, const char *what)
{
	if (count < MAX_DELAYED / 2)
		*warned = false;
	if (count < MAX_DELAYED)
		return false;

	if (!*warned) {
		*warned = true;
		xlog(L_WARNING, "%s retry queue is full (%u), dropping requests;"
		     " the kernel will ask again", what, MAX_DELAYED);
	}
	return true;
}

struct delayed {
	char *message;
	time_t last_attempt;
	int f;
	struct delayed *next;
} *delayed;

/* Fold one retry queue head's deadline into the running minimum */
static time_t retry_delay(time_t *last_attempt, time_t now, time_t delay)
{
	time_t d;

	if (*last_attempt > now)
		/* Clock updated - retry immediately */
		*last_attempt = now - RETRY_SEC;
	d = *last_attempt + RETRY_SEC - now;
	return d < delay ? d : delay;
}

enum fsid_lookup {
	FSID_LOOKUP_ANSWER,	/* definitive; *pathp NULL means deny access */
	FSID_LOOKUP_RETRY,	/* not resolvable yet, ask again later */
	FSID_LOOKUP_IGNORE,	/* unusable request, no reply possible */
};

/*
 * Find the export path that @fsid refers to for client @dom.  On
 * FSID_LOOKUP_ANSWER the caller owns *pathp.
 */
static enum fsid_lookup lookup_fsid(char *dom, int fsidtype, int fsidlen,
				    char *fsid, char **pathp)
{
	struct parsed_fsid parsed;
	struct exportent *found = NULL;
	struct addrinfo *ai = NULL;
	char *found_path = NULL;
	nfs_export *exp;
	int i;
	int dev_missing = 0;
	int did_uncover = 0;
	enum fsid_lookup ret = FSID_LOOKUP_IGNORE;

	*pathp = NULL;

	if (fsidtype < 0 || fsidtype > 7)
		goto out; /* unknown type */
	if (parse_fsid(fsidtype, fsidlen, fsid, &parsed))
		goto out;

	auth_reload();

	if (is_ipaddr_client(dom)) {
		ai = lookup_client_addr(dom);
		if (!ai)
			goto out;
	}

	/* Now determine export point for this fsid/domain */
	for (i=0 ; i < MCL_MAXTYPES; i++) {
		nfs_export *prev = NULL;
		nfs_export *next_exp;
		void *mnt = NULL;

		for (exp = exportlist[i].p_head; exp; exp = next_exp) {
			char *path;

			if (!did_uncover && parsed.fsidnum && parsed.fsidtype == FSID_NUM && exp->m_export.e_reexport != REEXP_NONE) {
				reexpdb_uncover_subvolume(parsed.fsidnum);
				did_uncover = 1;
			}

			if (exp->m_export.e_flags & NFSEXP_CROSSMOUNT) {
				if (prev == exp) {
					/* try a submount */
					path = next_mnt(&mnt, exp->m_export.e_path);
					if (!path) {
						next_exp = exp->m_next;
						prev = NULL;
						continue;
					}
					next_exp = exp;
				} else {
					prev = exp;
					mnt = NULL;
					path = exp->m_export.e_path;
					next_exp = exp;
				}
			} else {
				path = exp->m_export.e_path;
				next_exp = exp->m_next;
			}

			if (!is_ipaddr_client(dom)
					&& !namelist_client_matches(exp, dom))
				continue;
			if (exp->m_export.e_mountpoint &&
			    !is_mountpoint(exp->m_export.e_mountpoint[0]?
					   exp->m_export.e_mountpoint:
					   exp->m_export.e_path))
				dev_missing ++;

			switch(match_fsid(&parsed, exp, path)) {
			case 0:
				continue;
			case -1:
				dev_missing ++;
				continue;
			}
			if (is_ipaddr_client(dom)
					&& !ipaddr_client_matches(exp, ai))
				continue;
			if (!found || subexport(&exp->m_export, found)) {
				found = &exp->m_export;
				free(found_path);
				found_path = strdup(path);
				if (found_path == NULL)
					goto out;
			} else if (strcmp(found->e_path, exp->m_export.e_path) != 0
				   && !subexport(found, &exp->m_export))
			{
				xlog(L_WARNING, "%s and %s have same filehandle for %s, using first",
				     found_path, path, dom);
			} else {
				/* same path, if one is V4ROOT, choose the other */
				if (found->e_flags & NFSEXP_V4ROOT) {
					found = &exp->m_export;
					free(found_path);
					found_path = strdup(path);
					if (found_path == NULL)
						goto out;
				}
			}
		}
	}

	if (!found) {
		/* The missing dev could be what we want, so just be
		 * quiet rather than returning stale yet
		 */
		if (dev_missing) {
			ret = FSID_LOOKUP_RETRY;
			goto out;
		}
	} else if (found->e_mountpoint &&
	    !is_mountpoint(found->e_mountpoint[0]?
			   found->e_mountpoint:
			   found->e_path)) {
		/* Cannot export this yet
		 * should log a warning, but need to rate limit
		   xlog(L_WARNING, "%s not exported as %d not a mountpoint",
		   found->e_path, found->e_mountpoint);
		 */
		ret = FSID_LOOKUP_RETRY;
		goto out;
	}

	ret = FSID_LOOKUP_ANSWER;
	*pathp = found_path;
	found_path = NULL;
out:
	if (ret != FSID_LOOKUP_RETRY)
		xlog(D_CALL, "%s: found %p path %s", __func__,
		     found, found ? found->e_path : NULL);
	free(found_path);
	nfs_freeaddrinfo(ai);
	return ret;
}

static int nfsd_handle_fh(int f, char *bp, int blen)
{
	/* request are:
	 *  domain fsidtype fsid
	 * interpret fsid, find export point and options, and write:
	 *  domain fsidtype fsid expiry path
	 */
	char *dom;
	int fsidtype;
	int fsidlen;
	char fsid[32];
	char *found_path = NULL;
	char buf[RPC_CHAN_BUF_SIZE];
	int ret = 0;

	dom = malloc(blen);
	if (dom == NULL)
		return ret;
	if (qword_get(&bp, dom, blen) <= 0)
		goto out;
	if (qword_get_int(&bp, &fsidtype) != 0)
		goto out;
	if ((fsidlen = qword_get(&bp, fsid, 32)) <= 0)
		goto out;

	switch (lookup_fsid(dom, fsidtype, fsidlen, fsid, &found_path)) {
	case FSID_LOOKUP_RETRY:
		ret = 1;
		goto out;
	case FSID_LOOKUP_IGNORE:
		goto out;
	case FSID_LOOKUP_ANSWER:
		break;
	}

	bp = buf; blen = sizeof(buf);
	qword_add(&bp, &blen, dom);
	qword_addint(&bp, &blen, fsidtype);
	qword_addhex(&bp, &blen, fsid, fsidlen);
	/* The fsid -> path lookup can be quite expensive as it
	 * potentially stats and reads lots of devices, and some of those
	 * might have spun-down.  The Answer is not likely to
	 * change underneath us, and an 'exportfs -f' can always
	 * remove this from the kernel, so use a really log
	 * timeout.  Maybe this should be configurable on the command
	 * line.
	 */
	qword_addint(&bp, &blen, 0x7fffffff);
	if (found_path)
		qword_add(&bp, &blen, found_path);
	qword_addeol(&bp, &blen);
	if (blen <= 0 || cache_write(f, buf, bp - buf) != bp - buf)
		xlog(L_ERROR, "nfsd_fh: error writing reply");
	if (!found_path)
		xlog(D_AUTH, "denied access to %s", *dom == '$' ? dom+1 : dom);
out:
	free(found_path);
	free(dom);
	return ret;
}

static void nfsd_fh(int f)
{
	static bool queue_full_warned;
	struct delayed *d, **dp;
	char inbuf[RPC_CHAN_BUF_SIZE];
	unsigned int count = 0;
	int blen;

	blen = cache_read(f, inbuf, sizeof(inbuf));
	if (blen <= 0 || inbuf[blen-1] != '\n') return;
	inbuf[blen-1] = 0;

	xlog(D_CALL, "nfsd_fh: inbuf '%s'", inbuf);

	if (nfsd_handle_fh(f, inbuf, blen) == 0)
		return;
	/* We don't have a definitive answer to give the kernel.
	 * This is because an export marked "mountpoint" isn't a
	 * mountpoint, or because a stat of a mountpoint fails with
	 * a strange error like ETIMEDOUT as is possible with an
	 * NFS mount marked "softerr" which is being re-exported.
	 *
	 * We cannot tell the kernel to retry, so we have to
	 * retry ourselves.
	 */
	for (dp = &delayed; *dp; dp = &(*dp)->next)
		count++;
	if (delayed_is_full(count, &queue_full_warned, "filehandle"))
		return;

	d = malloc(sizeof(*d));

	if (!d)
		return;
	d->message = strndup(inbuf, blen);
	if (!d->message) {
		free(d);
		return;
	}
	d->f = f;
	d->last_attempt = time(NULL);
	d->next = NULL;
	/* the count above left dp at the tail */
	*dp = d;
}

static void nfsd_retry_fh(struct delayed *d)
{
	struct delayed **dp;

	if (nfsd_handle_fh(d->f, d->message, strlen(d->message)+1) == 0) {
		free(d->message);
		free(d);
		return;
	}
	d->last_attempt = time(NULL);
	d->next = NULL;
	dp = &delayed;
	while (*dp)
		dp = &(*dp)->next;
	*dp = d;
}

static void write_fsloc(char **bp, int *blen, struct exportent *ep)
{
	struct servers *servers;

	if (ep->e_fslocmethod == FSLOC_NONE)
		return;

	servers = replicas_lookup(ep->e_fslocmethod, ep->e_fslocdata);
	if (!servers)
		return;
	qword_add(bp, blen, "fsloc");
	qword_addint(bp, blen, servers->h_num);
	if (servers->h_num >= 0) {
		int i;
		for (i=0; i<servers->h_num; i++) {
			qword_add(bp, blen, servers->h_mp[i]->h_host);
			qword_add(bp, blen, servers->h_mp[i]->h_path);
		}
	}
	qword_addint(bp, blen, servers->h_referral);
	release_replicas(servers);
}

static void write_secinfo(char **bp, int *blen, struct exportent *ep, int flag_mask, int extra_flag)
{
	struct sec_entry *p;

	for (p = ep->e_secinfo; p->flav; p++)
		; /* Do nothing */
	if (p == ep->e_secinfo) {
		/* There was no sec= option */
		return;
	}
	fix_pseudoflavor_flags(ep);
	qword_add(bp, blen, "secinfo");
	qword_addint(bp, blen, p - ep->e_secinfo);
	for (p = ep->e_secinfo; p->flav; p++) {
		qword_addint(bp, blen, p->flav->fnum);
		qword_addint(bp, blen, (p->flags | extra_flag) & flag_mask);
	}
}

static void write_xprtsec(char **bp, int *blen, struct exportent *ep)
{
	struct xprtsec_entry *p;

	for (p = ep->e_xprtsec; p->info; p++);
	if (p == ep->e_xprtsec)
		return;

	qword_add(bp, blen, "xprtsec");
	qword_addint(bp, blen, p - ep->e_xprtsec);
	for (p = ep->e_xprtsec; p->info; p++)
		qword_addint(bp, blen, p->info->number);
}

static int can_reexport_via_fsidnum(struct exportent *exp, struct statfs *st)
{
	if (st->f_type != 0x6969 /* NFS_SUPER_MAGIC */)
		return 0;

	return exp->e_reexport == REEXP_PREDEFINED_FSIDNUM ||
	       exp->e_reexport == REEXP_AUTO_FSIDNUM;
}

/* What to hand the kernel for one (path, export) pair */
struct export_attrs {
	int		flags;
	uint32_t	fsidnum;
	int		sec_mask;	/* mask for the per-flavor flags */
	int		sec_extra;	/* extra per-flavor flags */
	char		uuid[16];
	bool		have_uuid;
};

/*
 * An upcall path may be a submount below the exported one, when the export
 * is marked crossmnt.  Such a submount is a filesystem in its own right, so
 * it must not inherit the parent's fsid= or uuid= - if it does, both end up
 * claiming the same filehandles and the client sees ESTALE.
 *
 * Returns 0, or -1 with errno set: EAGAIN if we could not work the attributes
 * out this time and the caller should ask again, anything else if @path is
 * genuinely not exportable.
 */
static int export_attrs_build(struct export_attrs *ea, char *path,
			      struct exportent *exp)
{
	int different_fs = strcmp(path, exp->e_path) != 0;
	int flag_mask = different_fs ? ~NFSEXP_FSID : ~0;
	int do_fsidnum = 0;

	memset(ea, 0, sizeof(*ea));
	ea->fsidnum = exp->e_fsid;

	if (different_fs) {
		struct statfs st;

		if (nfsd_path_statfs(path, &st)) {
			int err = errno;

			xlog(L_WARNING, "unable to statfs %s", path);
			/*
			 * A strange error - the ETIMEDOUT a "softerr" NFS
			 * re-export gives, or the EIO a plain "soft" one gives
			 * - leaves us unable to say whether the path is
			 * exportable, so ask again later.  Two errors are not
			 * of that kind: ENOSYS, because a filesystem with no
			 * statfs will never answer, and 0, which means a
			 * chrooted worker thread ran the statfs and we never
			 * saw its errno - is_mountpoint() callers read that as
			 * definitive too.
			 */
			if (err != 0 && err != ENOSYS && !path_lookup_error(err))
				errno = EAGAIN;
			else
				errno = EINVAL;
			return -1;
		}

		/* A re-exported submount gets an fsid= of its own instead */
		if (can_reexport_via_fsidnum(exp, &st)) {
			do_fsidnum = 1;
			flag_mask = ~0;
		}
	}

	if (do_fsidnum) {
		uint32_t search_fsidnum = 0;

		if (exp->e_reexport != REEXP_NONE &&
		    reexpdb_fsidnum_by_path(path, &search_fsidnum,
			    exp->e_reexport == REEXP_AUTO_FSIDNUM) == 0) {
			/*
			 * fsidnum_get_by_path() answers the same way whether
			 * fsidd is unreachable, gave us nonsense, or has no
			 * fsid for this path.  A restarting fsidd must not
			 * deny a working re-export, so ask again later.
			 */
			errno = EAGAIN;
			return -1;
		}
		ea->fsidnum = search_fsidnum;
		ea->flags = exp->e_flags | NFSEXP_FSID;
		ea->sec_extra = NFSEXP_FSID;
	} else {
		ea->flags = exp->e_flags & flag_mask;
	}
	ea->sec_mask = flag_mask;

	if (exp->e_uuid && !different_fs) {
		get_uuid(exp->e_uuid, 16, ea->uuid);
		ea->have_uuid = true;
	} else if ((exp->e_flags & flag_mask & NFSEXP_FSID) == 0) {
		ea->have_uuid = uuid_by_path(path, 0, 16, ea->uuid);
	}

	return 0;
}

/*
 * Netlink-based svc_export cache support.
 *
 * The kernel can notify userspace of pending export cache requests via
 * the "exportd" genetlink multicast group. We listen for
 * NFSD_CMD_SVC_EXPORT_NOTIFY, then issue NFSD_CMD_SVC_EXPORT_GET_REQS
 * to retrieve pending requests, resolve them, and respond with
 * NFSD_CMD_SVC_EXPORT_SET_REQS.
 */
static nfs_export *lookup_export(char *dom, char *path, struct addrinfo *ai);
static struct exportent *lookup_nonexport_ent(char *dom, char *path,
					      struct addrinfo *ai);
static struct nl_msg *cache_nl_new_msg(int family, int cmd, int flags);

static void free_junction(struct exportent *eep)
{
	if (!eep)
		return;
	exportent_release(eep);
	free(eep);
}

static struct nl_sock *nfsd_nl_notify_sock;	/* multicast notifications */
static struct nl_sock *nfsd_nl_cmd_sock;	/* GET_REQS / SET_REQS commands */
static int nfsd_nl_family;

/* Does the running kernel accept read_io/write_io in SET_REQS? */
static bool nfsd_nl_iomode_ok;

#define NL_BUFFER_SIZE	65536

struct export_req {
	char	*client;
	char	*path;
};

static struct nl_sock *nl_sock_setup(void)
{
	struct nl_sock *sock;
	int val = 1;

	sock = nl_socket_alloc();
	if (!sock)
		return NULL;

	if (genl_connect(sock)) {
		nl_socket_free(sock);
		return NULL;
	}

	nl_socket_set_buffer_size(sock, NL_BUFFER_SIZE, NL_BUFFER_SIZE);
	setsockopt(nl_socket_get_fd(sock), SOL_NETLINK, NETLINK_EXT_ACK,
		   &val, sizeof(val));

	return sock;
}

static int cache_genl_open(const char *family_name, const char *mcgrp_name,
			   struct nl_sock **cmd_sock,
			   struct nl_sock **notify_sock, int *family_out)
{
	int grp;

	*family_out = 0;

	*cmd_sock = nl_sock_setup();
	if (!*cmd_sock) {
		xlog(D_NETLINK, "%s: failed to allocate command socket",
		     family_name);
		return -ENOMEM;
	}

	*family_out = genl_ctrl_resolve(*cmd_sock, family_name);
	if (*family_out < 0) {
		xlog(D_NETLINK, "%s: netlink family not found", family_name);
		goto out_free_cmd;
	}

	grp = genl_ctrl_resolve_grp(*cmd_sock, family_name, mcgrp_name);
	if (grp < 0) {
		xlog(D_NETLINK, "%s: %s multicast group not found",
		     family_name, mcgrp_name);
		goto out_free_cmd;
	}

	*notify_sock = nl_sock_setup();
	if (!*notify_sock) {
		xlog(D_NETLINK, "%s: failed to allocate notify socket",
		     family_name);
		goto out_free_cmd;
	}

	nl_socket_disable_seq_check(*notify_sock);

	if (nl_socket_add_membership(*notify_sock, grp)) {
		xlog(L_WARNING, "%s: failed to join %s multicast group",
		     family_name, mcgrp_name);
		goto out_free_notify;
	}

	nl_socket_set_nonblocking(*notify_sock);
	xlog(D_NETLINK, "%s: listening for %s notifications",
	     family_name, mcgrp_name);
	return 0;

out_free_notify:
	nl_socket_free(*notify_sock);
	*notify_sock = NULL;
out_free_cmd:
	nl_socket_free(*cmd_sock);
	*cmd_sock = NULL;
	*family_out = 0;
	return -ENOENT;
}

static int cache_nfsd_nl_open(void)
{
	int ret;

	ret = cache_genl_open(NFSD_FAMILY_NAME, NFSD_MCGRP_EXPORTD,
			      &nfsd_nl_cmd_sock, &nfsd_nl_notify_sock,
			      &nfsd_nl_family);
	if (ret == 0) {
		nfsd_nl_load_export_features();
		nfsd_nl_iomode_ok = nfsd_export_iomode_supported() > 0;
	}
	return ret;
}

static int nl_seq_check_handler(struct nl_msg *UNUSED(msg), void *UNUSED(arg))
{
	return NL_OK;
}

static int nfsd_notify_handler(struct nl_msg *msg, void *arg)
{
	unsigned int *cache_mask = arg;
	struct genlmsghdr *gnlh = nlmsg_data(nlmsg_hdr(msg));
	struct nlattr *tb[NFSD_A_CACHE_NOTIFY_MAX + 1];

	if (nla_parse(tb, NFSD_A_CACHE_NOTIFY_MAX,
		      genlmsg_attrdata(gnlh, 0),
		      genlmsg_attrlen(gnlh, 0), NULL) == 0 &&
	    tb[NFSD_A_CACHE_NOTIFY_CACHE_TYPE])
		*cache_mask |= nla_get_u32(tb[NFSD_A_CACHE_NOTIFY_CACHE_TYPE]);
	else
		*cache_mask = ~0U;

	xlog(D_NETLINK, "nfsd_notify_handler: cache_mask=%x", *cache_mask);
	return NL_OK;
}

static unsigned int cache_nfsd_nl_drain(void)
{
	unsigned int cache_mask = 0;
	struct nl_cb *cb;

	cb = nl_cb_alloc(NL_CB_DEFAULT);
	if (!cb)
		return ~0U;

	nl_cb_set(cb, NL_CB_SEQ_CHECK, NL_CB_CUSTOM,
		  nl_seq_check_handler, NULL);
	nl_cb_set(cb, NL_CB_VALID, NL_CB_CUSTOM, nfsd_notify_handler,
		  &cache_mask);
	nl_recvmsgs(nfsd_nl_notify_sock, cb);
	nl_cb_put(cb);
	return cache_mask;
}

struct get_export_reqs_data {
	struct export_req	*reqs;
	int			nreqs;
	int			maxreqs;
	int			err;
};

static int get_export_reqs_cb(struct nl_msg *msg, void *arg)
{
	struct get_export_reqs_data *data = arg;
	struct genlmsghdr *gnlh = nlmsg_data(nlmsg_hdr(msg));
	struct nlattr *attr;
	int rem;

	nla_for_each_attr(attr, genlmsg_attrdata(gnlh, 0),
			  genlmsg_attrlen(gnlh, 0), rem) {
		struct nlattr *tb[NFSD_A_SVC_EXPORT_PATH + 1];
		struct export_req *req;

		if (nla_type(attr) != NFSD_A_SVC_EXPORT_REQS_REQUESTS)
			continue;

		if (nla_parse_nested(tb, NFSD_A_SVC_EXPORT_PATH, attr,
				     NULL))
			continue;

		if (!tb[NFSD_A_SVC_EXPORT_CLIENT] ||
		    !tb[NFSD_A_SVC_EXPORT_PATH])
			continue;

		if (data->nreqs >= data->maxreqs) {
			int newmax = data->maxreqs ? data->maxreqs * 2 : 16;
			struct export_req *tmp;

			tmp = realloc(data->reqs,
				      newmax * sizeof(*tmp));
			if (!tmp) {
				data->err = -ENOMEM;
				return NL_STOP;
			}
			data->reqs = tmp;
			data->maxreqs = newmax;
		}

		req = &data->reqs[data->nreqs++];
		req->client = strdup(nla_get_string(tb[NFSD_A_SVC_EXPORT_CLIENT]));
		req->path = strdup(nla_get_string(tb[NFSD_A_SVC_EXPORT_PATH]));

		if (!req->client || !req->path) {
			data->err = -ENOMEM;
			return NL_STOP;
		}
	}

	return NL_OK;
}

static int nl_finish_cb(struct nl_msg *UNUSED(msg), void *arg)
{
	int *done = arg;

	*done = 1;
	return NL_STOP;
}

static int nl_error_cb(struct sockaddr_nl *UNUSED(nla),
		       struct nlmsgerr *UNUSED(nlerr), void *arg)
{
	int *done = arg;

	*done = 1;
	return NL_STOP;
}

static int cache_nl_get_export_reqs(struct export_req **reqs_out, int *nreqs_out)
{
	struct get_export_reqs_data data = { };
	struct nl_msg *msg;
	struct nl_cb *cb;
	int done = 0;
	int ret;

	msg = cache_nl_new_msg(nfsd_nl_family,
			       NFSD_CMD_SVC_EXPORT_GET_REQS, NLM_F_DUMP);
	if (!msg)
		return -ENOMEM;

	cb = nl_cb_alloc(NL_CB_DEFAULT);
	if (!cb) {
		nlmsg_free(msg);
		return -ENOMEM;
	}

	nl_cb_set(cb, NL_CB_VALID, NL_CB_CUSTOM, get_export_reqs_cb, &data);
	nl_cb_set(cb, NL_CB_FINISH, NL_CB_CUSTOM, nl_finish_cb, &done);
	nl_cb_err(cb, NL_CB_CUSTOM, nl_error_cb, &done);

	ret = nl_send_auto(nfsd_nl_cmd_sock, msg);
	nlmsg_free(msg);
	if (ret < 0) {
		nl_cb_put(cb);
		return ret;
	}

	while (!done) {
		ret = nl_recvmsgs(nfsd_nl_cmd_sock, cb);
		if (ret < 0)
			break;
	}

	nl_cb_put(cb);

	if (data.err) {
		int i;
		for (i = 0; i < data.nreqs; i++) {
			free(data.reqs[i].client);
			free(data.reqs[i].path);
		}
		free(data.reqs);
		return data.err;
	}

	*reqs_out = data.reqs;
	*nreqs_out = data.nreqs;
	return 0;
}

static int nfsd_nl_add_fsloc(struct nl_msg *msg, struct exportent *ep)
{
	struct servers *servers;
	struct nlattr *fslocs;
	int i;

	if (ep->e_fslocmethod == FSLOC_NONE)
		return 0;

	servers = replicas_lookup(ep->e_fslocmethod, ep->e_fslocdata);
	if (!servers)
		return 0;

	if (servers->h_num < 0) {
		release_replicas(servers);
		return 0;
	}

	fslocs = nla_nest_start(msg, NFSD_A_SVC_EXPORT_FSLOCATIONS);
	if (!fslocs) {
		release_replicas(servers);
		return -1;
	}

	for (i = 0; i < servers->h_num; i++) {
		struct nlattr *loc;

		loc = nla_nest_start(msg, NFSD_A_FSLOCATIONS_LOCATION);
		if (!loc) {
			release_replicas(servers);
			return -1;
		}

		if (nla_put_string(msg, NFSD_A_FSLOCATION_HOST,
				   servers->h_mp[i]->h_host) < 0 ||
		    nla_put_string(msg, NFSD_A_FSLOCATION_PATH,
				   servers->h_mp[i]->h_path) < 0) {
			nla_nest_cancel(msg, fslocs);
			release_replicas(servers);
			return -1;
		}
		nla_nest_end(msg, loc);
	}

	nla_nest_end(msg, fslocs);
	release_replicas(servers);
	return 0;
}

static int nfsd_nl_add_secinfo(struct nl_msg *msg, struct exportent *ep,
			       struct export_attrs *ea)
{
	struct sec_entry *p;

	for (p = ep->e_secinfo; p->flav; p++)
		; /* count */
	if (p == ep->e_secinfo)
		return 0;

	fix_pseudoflavor_flags(ep);
	for (p = ep->e_secinfo; p->flav; p++) {
		struct nlattr *sec;

		sec = nla_nest_start(msg, NFSD_A_SVC_EXPORT_SECINFO);
		if (!sec)
			return -1;

		if (nla_put_u32(msg, NFSD_A_AUTH_FLAVOR_PSEUDOFLAVOR,
				p->flav->fnum) < 0 ||
		    nla_put_u32(msg, NFSD_A_AUTH_FLAVOR_FLAGS,
				(p->flags | ea->sec_extra) & ea->sec_mask) < 0)
			return -1;
		nla_nest_end(msg, sec);
	}

	return 0;
}

static int nfsd_nl_add_xprtsec(struct nl_msg *msg, struct exportent *ep)
{
	struct xprtsec_entry *p;

	for (p = ep->e_xprtsec; p->info; p++)
		;
	if (p == ep->e_xprtsec)
		return 0;

	for (p = ep->e_xprtsec; p->info; p++)
		if (nla_put_u32(msg, NFSD_A_SVC_EXPORT_XPRTSEC,
				p->info->number) < 0)
			return -1;

	return 0;
}

static int nfsd_nl_add_iomode(struct nl_msg *msg, struct exportent *ep)
{
	static bool warned;

	if (ep->e_read_io == NFSD_IO_UNSET && ep->e_write_io == NFSD_IO_UNSET)
		return 0;

	/*
	 * A kernel without per-export I/O modes would refuse the entry,
	 * leaving the export unmountable.  Export it with the server's
	 * global I/O modes instead.
	 */
	if (!nfsd_nl_iomode_ok) {
		if (!warned) {
			xlog(L_WARNING, "%s: kernel does not support read_io= "
			     "or write_io=, ignoring", ep->e_path);
			warned = true;
		}
		return 0;
	}

	if (ep->e_read_io != NFSD_IO_UNSET &&
	    nla_put_u32(msg, NFSD_A_SVC_EXPORT_READ_IO,
			ep->e_read_io) < 0)
		return -1;

	if (ep->e_write_io != NFSD_IO_UNSET &&
	    nla_put_u32(msg, NFSD_A_SVC_EXPORT_WRITE_IO,
			ep->e_write_io) < 0)
		return -1;

	return 0;
}

/*
 * Add one svc_export response.  @ea must be the attributes computed by
 * export_attrs_build() for (@path, @exp), and is ignored when @exp is NULL.
 * The only failure mode is a full message, so the caller can retry with a
 * fresh one.
 */
static int nfsd_nl_add_export(struct nl_msg *msg, char *domain, char *path,
			 struct exportent *exp, struct export_attrs *ea,
			 int ttl)
{
	struct nlattr *nest;
	time_t now = time(0);
	uint64_t expiry;

	/* A positive entry carries the export's own ttl */
	if (exp)
		ttl = (int)exp->e_ttl;
	if (ttl <= 1)
		ttl = default_ttl;
	expiry = now + ttl;

	nest = nla_nest_start(msg, NFSD_A_SVC_EXPORT_REQS_REQUESTS);
	if (!nest)
		return -1;

	if (nla_put_string(msg, NFSD_A_SVC_EXPORT_CLIENT, domain) < 0 ||
	    nla_put_string(msg, NFSD_A_SVC_EXPORT_PATH, path) < 0 ||
	    nla_put_u64(msg, NFSD_A_SVC_EXPORT_EXPIRY, expiry) < 0)
		goto nla_failure;

	if (!exp) {
		if (nla_put_flag(msg, NFSD_A_SVC_EXPORT_NEGATIVE) < 0)
			goto nla_failure;
	} else {
		if (nla_put_u32(msg, NFSD_A_SVC_EXPORT_ANON_UID,
				exp->e_anonuid) < 0 ||
		    nla_put_u32(msg, NFSD_A_SVC_EXPORT_ANON_GID,
				exp->e_anongid) < 0 ||
		    nla_put_u32(msg, NFSD_A_SVC_EXPORT_FLAGS,
				ea->flags) < 0 ||
		    nla_put_s32(msg, NFSD_A_SVC_EXPORT_FSID,
				ea->fsidnum) < 0)
			goto nla_failure;

		if (nfsd_nl_add_fsloc(msg, exp))
			goto nla_failure;

		if (ea->have_uuid &&
		    nla_put(msg, NFSD_A_SVC_EXPORT_UUID, 16, ea->uuid) < 0)
			goto nla_failure;

		if (nfsd_nl_add_secinfo(msg, exp, ea))
			goto nla_failure;

		if (nfsd_nl_add_xprtsec(msg, exp))
			goto nla_failure;

		if (nfsd_nl_add_iomode(msg, exp))
			goto nla_failure;
	}

	nla_nest_end(msg, nest);
	return 0;

nla_failure:
	nla_nest_cancel(msg, nest);
	return -1;
}

static struct nl_msg *cache_nl_new_msg(int family, int cmd, int flags)
{
	struct nl_msg *msg;

	msg = nlmsg_alloc();
	if (!msg)
		return NULL;

	if (!genlmsg_put(msg, NL_AUTO_PID, NL_AUTO_SEQ, family,
			 0, flags, cmd, 0)) {
		nlmsg_free(msg);
		return NULL;
	}
	return msg;
}

/* State for one SET_REQS round trip */
struct set_reqs_status {
	int	done;
	int	kern_err;	/* errno the kernel answered with */
};

static int nl_set_reqs_finish_cb(struct nl_msg *UNUSED(msg), void *arg)
{
	struct set_reqs_status *st = arg;

	st->done = 1;
	return NL_STOP;
}

static int nl_set_reqs_error_cb(struct sockaddr_nl *UNUSED(nla),
				struct nlmsgerr *nlerr, void *arg)
{
	struct set_reqs_status *st = arg;

	st->done = 1;
	st->kern_err = nlerr->error;
	return NL_STOP;
}

/*
 * Send @msg and wait for the kernel to ack it.  Returns 0 on success.
 *
 * libnl folds the kernel's errno into its own NLE_* space, and a local
 * failure lands in the same space, so the return value cannot say whether
 * the kernel looked at the message at all.  When @kern_errp is given it is
 * set to the negative errno the kernel replied with, or left at 0 if it
 * never got that far.
 *
 * A refusal is routine - the batch path uses one to find the entry the
 * kernel would not take - so only trace it here and leave it to the caller
 * to decide what is worth a warning.
 */
static int cache_nl_set_reqs(struct nl_sock *sock, struct nl_msg *msg,
			     int *kern_errp)
{
	struct set_reqs_status st = {};
	struct nl_cb *cb;
	int ret;

	if (kern_errp)
		*kern_errp = 0;

	cb = nl_cb_alloc(NL_CB_DEFAULT);
	if (!cb)
		return -NLE_NOMEM;

	nl_cb_set(cb, NL_CB_ACK, NL_CB_CUSTOM, nl_set_reqs_finish_cb, &st);
	nl_cb_err(cb, NL_CB_CUSTOM, nl_set_reqs_error_cb, &st);

	ret = nl_send_auto(sock, msg);
	if (ret < 0) {
		nl_cb_put(cb);
		return ret;
	}

	while (!st.done) {
		ret = nl_recvmsgs(sock, cb);
		if (ret < 0)
			break;
	}

	nl_cb_put(cb);
	if (kern_errp)
		*kern_errp = st.kern_err;
	if (ret < 0)
		xlog(D_NETLINK, "%s: SET_REQS failed: %s (kernel: %s)",
		     __func__, nl_geterror(ret),
		     st.kern_err ? strerror(-st.kern_err) : "no answer");
	return ret;
}

static bool nl_msg_has_reqs(struct nl_msg *msg)
{
	return genlmsg_attrlen(nlmsg_data(nlmsg_hdr(msg)), 0) > 0;
}

/*
 * Send a message the caller has no fallback for.  There is nothing to try
 * instead when the kernel refuses an ip_map or unix_gid answer, so warn.
 */
static void cache_nl_flush_reqs(struct nl_sock *sock, struct nl_msg *msg,
				const char *what)
{
	int ret;

	if (!nl_msg_has_reqs(msg))
		return;

	ret = cache_nl_set_reqs(sock, msg, NULL);
	if (ret < 0)
		xlog(L_WARNING, "failed to answer %s requests: %s",
		     what, nl_geterror(ret));
}

enum export_result {
	EXPORT_ANSWERED,	/* positive entry added */
	EXPORT_DENIED,		/* negative entry added */
	EXPORT_RETRY,		/* not resolvable yet, ask again later */
	EXPORT_FULL,		/* did not fit, flush the message and re-add */
};

/*
 * Did the admin ask for @path itself, or did we get here from a crossmnt
 * parent or the v4 pseudoroot?  A filesystem nobody asked to export - /proc
 * or /sys below a crossmnt "/", say - is expected to be unexportable, and
 * saying so once per TTL is just noise.
 */
static bool export_is_explicit(nfs_export *found, char *path)
{
	return found && !strcmp(found->m_export.e_path, path);
}

/*
 * Resolve one svc_export request and append the answer to @msg.  @explicitp,
 * when given, says whether @path is an export in its own right.
 */
static enum export_result nl_add_export_req(struct nl_msg *msg, char *dom,
					    char *path, bool *explicitp)
{
	struct addrinfo *ai = NULL;
	nfs_export *found = NULL;
	struct exportent *epp = NULL;
	struct exportent *junction = NULL;
	struct export_attrs ea = {};
	enum export_result res;
	bool explicit_export;
	int ttl = 0;

	if (is_ipaddr_client(dom)) {
		ai = lookup_client_addr(dom);
		if (!ai)
			xlog(D_AUTH, "%s: failed to resolve client %s",
			     __func__, dom);
	}

	if (ai || !is_ipaddr_client(dom)) {
		found = lookup_export(dom, path, ai);
		if (!found) {
			junction = lookup_nonexport_ent(dom, path, ai);
			epp = junction;
		}
	}

	explicit_export = export_is_explicit(found, path);
	if (explicitp)
		*explicitp = explicit_export;

	if (found) {
		char *mp = found->m_export.e_mountpoint;

		if (mp && !*mp)
			mp = found->m_export.e_path;
		errno = 0;
		if (mp && !is_mountpoint(mp)) {
			/*
			 * A strange error means we can't tell whether it is a
			 * mountpoint.  Retry later rather than answer wrongly.
			 */
			if (errno != 0 && !path_lookup_error(errno)) {
				res = EXPORT_RETRY;
				goto out;
			}
			/* Exportpoint is not mounted, so tell kernel it
			 * is not available.  This will cause it not to
			 * appear in the V4 Pseudo-root, so a "mount" of
			 * this path will fail, just like with V3.
			 */
			xlog(L_WARNING,
			     "Cannot export path '%s': not a mountpoint", path);
			ttl = 60;
		} else {
			epp = &found->m_export;
		}
	}

	if (epp && export_attrs_build(&ea, path, epp) < 0) {
		if (errno == EAGAIN) {
			res = EXPORT_RETRY;
			goto out;
		}
		xlog(explicit_export ? L_WARNING : D_GENERAL,
		     "Cannot export %s, possibly unsupported"
		     " filesystem or fsid= required", path);
		epp = NULL;
		ttl = 0;
	}

	if (nfsd_nl_add_export(msg, dom, path, epp, &ea, ttl) < 0)
		res = EXPORT_FULL;
	else
		res = epp ? EXPORT_ANSWERED : EXPORT_DENIED;
out:
	free_junction(junction);
	nfs_freeaddrinfo(ai);
	return res;
}

/*
 * Answer @path negative in a message of its own.  Returns EXPORT_ANSWERED once
 * the kernel has seen the answer - including when it refused it, as a second
 * attempt would fare no better - and EXPORT_RETRY when the answer never got
 * that far and is worth sending again.
 */
static enum export_result nl_export_negative(char *dom, char *path)
{
	struct nl_msg *msg;
	int kern_err = 0;
	int ret;

	msg = cache_nl_new_msg(nfsd_nl_family,
			       NFSD_CMD_SVC_EXPORT_SET_REQS, 0);
	if (!msg)
		return EXPORT_RETRY;

	if (nfsd_nl_add_export(msg, dom, path, NULL, NULL, 0) < 0) {
		nlmsg_free(msg);
		return EXPORT_RETRY;
	}

	ret = cache_nl_set_reqs(nfsd_nl_cmd_sock, msg, &kern_err);
	nlmsg_free(msg);

	if (ret < 0 && !kern_err)
		return EXPORT_RETRY;
	return EXPORT_ANSWERED;
}

/*
 * Errors the kernel gives for an export it can never accept.  check_export()
 * answers EINVAL for a filesystem with no export ops, one that needs an fsid=
 * and has none, and an idmapped mount; ENOTDIR is an inode that is neither a
 * directory, a symlink, nor a regular file.  Anything else it can return -
 * ENOENT for an auth_domain or a path that is not there yet, ENOMEM, ENODEV
 * while nfsd shuts down - may well work on the next try.
 */
static bool kernel_refused_for_good(int kern_err)
{
	switch (kern_err) {
	case -EINVAL:
	case -ENOTDIR:
		return true;
	}
	return false;
}

/*
 * Answer one request in a message of its own.  The kernel rejects an export
 * it cannot build a filehandle for - a 9p or other filesystem with no export
 * ops, say - so fall back to a negative entry rather than leaving the request
 * pending, which is what dump_to_cache() does when the channel write fails.
 */
static enum export_result nl_export_one(char *dom, char *path)
{
	bool explicit_export = false;
	enum export_result res;
	struct nl_msg *msg;
	int kern_err = 0;
	bool sent;

	msg = cache_nl_new_msg(nfsd_nl_family,
			       NFSD_CMD_SVC_EXPORT_SET_REQS, 0);
	if (!msg)
		return EXPORT_RETRY;

	res = nl_add_export_req(msg, dom, path, &explicit_export);
	if (res == EXPORT_RETRY) {
		nlmsg_free(msg);
		return res;
	}

	/*
	 * An entry that does not fit a message of its own can never be sent,
	 * and this is not the kernel refusing it.  Answer negative rather
	 * than leave the client hung on a request we cannot satisfy.
	 */
	if (res == EXPORT_FULL) {
		nlmsg_free(msg);
		xlog(L_WARNING, "%s: entry for %s is too large to send",
		     __func__, path);
		return nl_export_negative(dom, path);
	}

	sent = cache_nl_set_reqs(nfsd_nl_cmd_sock, msg, &kern_err) == 0;
	nlmsg_free(msg);

	if (sent)
		return EXPORT_ANSWERED;

	/*
	 * The kernel never answered - a broken socket, or a message we could
	 * not send - so we cannot tell whether the export is usable.  Retry
	 * rather than cache a negative entry for default_ttl.
	 */
	if (!kern_err)
		return EXPORT_RETRY;

	/*
	 * It may recover from this one.  Denying the path would hide a working
	 * export for default_ttl, and a negative entry needs the very
	 * auth_domain the kernel may have just failed to find, so it would
	 * likely be refused as well.  Ask again later instead.
	 */
	if (!kernel_refused_for_good(kern_err)) {
		xlog(D_GENERAL, "%s: kernel refused %s: %s, will retry",
		     __func__, path, strerror(-kern_err));
		return EXPORT_RETRY;
	}

	/* It refused a negative entry; a second one will fare no better */
	if (res == EXPORT_DENIED)
		return EXPORT_ANSWERED;

	xlog(explicit_export ? L_WARNING : D_GENERAL,
	     "Cannot export %s, possibly unsupported filesystem"
	     " or fsid= required", path);
	return nl_export_negative(dom, path);
}

/*
 * is_mountpoint() can fail with a strange error - the ETIMEDOUT a re-exported
 * "softerr" NFS mount can give, say - leaving us unable to say whether the
 * path is exportable.  Set the request aside and try again later.
 */
struct delayed_export {
	char			*client;
	char			*path;
	time_t			last_attempt;
	struct delayed_export	*next;
};

static struct delayed_export *delayed_export;

static void delayed_export_enqueue(struct delayed_export *d)
{
	struct delayed_export **dp = &delayed_export;

	d->last_attempt = time(NULL);
	d->next = NULL;
	while (*dp)
		dp = &(*dp)->next;
	*dp = d;
}

static void delayed_export_free(struct delayed_export *d)
{
	free(d->client);
	free(d->path);
	free(d);
}

static void delayed_export_flush(void)
{
	while (delayed_export) {
		struct delayed_export *d = delayed_export;

		delayed_export = d->next;
		delayed_export_free(d);
	}
}

/* Forget any deferred request for @dom and @path; it has been answered */
static void delayed_export_remove(char *dom, char *path)
{
	struct delayed_export **dp = &delayed_export;

	while (*dp) {
		struct delayed_export *d = *dp;

		if (!strcmp(d->client, dom) && !strcmp(d->path, path)) {
			*dp = d->next;
			delayed_export_free(d);
			return;
		}
		dp = &d->next;
	}
}

static void nl_delay_export(char *dom, char *path)
{
	static bool queue_full_warned;
	unsigned int count = 0;
	struct delayed_export *d;

	for (d = delayed_export; d; d = d->next, count++)
		if (!strcmp(d->client, dom) && !strcmp(d->path, path))
			return;

	if (delayed_is_full(count, &queue_full_warned, "export"))
		return;

	d = calloc(1, sizeof(*d));
	if (!d)
		return;

	d->client = strdup(dom);
	d->path = strdup(path);
	if (!d->client || !d->path) {
		delayed_export_free(d);
		return;
	}

	delayed_export_enqueue(d);
}

/*
 * Retry the oldest deferred request if it is due.  Entries are queued in
 * time order, so only the head can be ready.
 */
static void nl_retry_export(void)
{
	struct delayed_export *d = delayed_export;

	if (!d || d->last_attempt + RETRY_SEC > time(NULL))
		return;

	delayed_export = d->next;
	d->next = NULL;

	auth_reload();

	if (nl_export_one(d->client, d->path) == EXPORT_RETRY)
		delayed_export_enqueue(d);
	else
		delayed_export_free(d);
}

/*
 * Answer [@start, @end) one at a time.  Building the batch may already have
 * deferred some of these, so an entry that resolves this time has to come back
 * off the retry queue, or it gets answered a second time.
 */
static void nl_export_singly(struct export_req *reqs, int start, int end)
{
	int i;

	for (i = start; i < end; i++)
		if (nl_export_one(reqs[i].client, reqs[i].path) == EXPORT_RETRY)
			nl_delay_export(reqs[i].client, reqs[i].path);
		else
			delayed_export_remove(reqs[i].client, reqs[i].path);
}

static void cache_nl_process_export(void)
{
	struct export_req *reqs = NULL;
	int nreqs = 0;
	int i = 0;

	/* Fetch all pending requests from the kernel */
	if (cache_nl_get_export_reqs(&reqs, &nreqs)) {
		xlog(L_WARNING, "cache_nl_process_export: failed to get export requests");
		return;
	}

	if (!nreqs)
		return;

	xlog(D_CALL, "cache_nl_process_export: %d pending export requests", nreqs);

	while (i < nreqs) {
		int start = i;
		struct nl_msg *msg;

		msg = cache_nl_new_msg(nfsd_nl_family,
				       NFSD_CMD_SVC_EXPORT_SET_REQS, 0);
		if (!msg)
			break;

		for (; i < nreqs; i++) {
			enum export_result res;

			res = nl_add_export_req(msg, reqs[i].client,
						reqs[i].path, NULL);
			if (res == EXPORT_FULL)
				break;
			if (res == EXPORT_RETRY)
				nl_delay_export(reqs[i].client, reqs[i].path);
		}

		/*
		 * One bad entry fails the whole message, so resubmit the
		 * batch singly to find out which and answer the rest.
		 */
		if (nl_msg_has_reqs(msg) &&
		    cache_nl_set_reqs(nfsd_nl_cmd_sock, msg, NULL) < 0) {
			xlog(D_CALL, "%s: batch refused, answering %d request%s"
			     " singly", __func__, i - start,
			     i - start == 1 ? "" : "s");
			nl_export_singly(reqs, start, i);
		}
		nlmsg_free(msg);

		/* First entry did not fit an empty message: answer it alone */
		if (i == start) {
			nl_export_singly(reqs, i, i + 1);
			i++;
		}
	}

	for (i = 0; i < nreqs; i++) {
		free(reqs[i].client);
		free(reqs[i].path);
	}
	free(reqs);
}

/*
 * Netlink-based expkey (nfsd.fh) cache support.
 *
 * Uses the same nfsd genl family as svc_export. The kernel sends
 * NFSD_CMD_CACHE_NOTIFY with NFSD_CACHE_TYPE_EXPKEY to signal
 * pending expkey cache requests.
 */
struct expkey_req {
	char	*client;
	int	fsidtype;
	char	*fsid;
	int	fsidlen;
};

struct get_expkey_reqs_data {
	struct expkey_req	*reqs;
	int			nreqs;
	int			maxreqs;
	int			err;
};

static int get_expkey_reqs_cb(struct nl_msg *msg, void *arg)
{
	struct get_expkey_reqs_data *data = arg;
	struct genlmsghdr *gnlh = nlmsg_data(nlmsg_hdr(msg));
	struct nlattr *attr;
	int rem;

	nla_for_each_attr(attr, genlmsg_attrdata(gnlh, 0),
			  genlmsg_attrlen(gnlh, 0), rem) {
		struct nlattr *tb[NFSD_A_EXPKEY_PATH + 1];
		struct expkey_req *req;

		if (nla_type(attr) != NFSD_A_EXPKEY_REQS_REQUESTS)
			continue;

		if (nla_parse_nested(tb, NFSD_A_EXPKEY_PATH, attr, NULL))
			continue;

		if (!tb[NFSD_A_EXPKEY_CLIENT] ||
		    !tb[NFSD_A_EXPKEY_FSIDTYPE] ||
		    !tb[NFSD_A_EXPKEY_FSID])
			continue;

		if (data->nreqs >= data->maxreqs) {
			int newmax = data->maxreqs ? data->maxreqs * 2 : 16;
			struct expkey_req *tmp;

			tmp = realloc(data->reqs, newmax * sizeof(*tmp));
			if (!tmp) {
				data->err = -ENOMEM;
				return NL_STOP;
			}
			data->reqs = tmp;
			data->maxreqs = newmax;
		}

		req = &data->reqs[data->nreqs++];
		req->client = strdup(nla_get_string(tb[NFSD_A_EXPKEY_CLIENT]));
		req->fsidtype = nla_get_u8(tb[NFSD_A_EXPKEY_FSIDTYPE]);
		req->fsidlen = nla_len(tb[NFSD_A_EXPKEY_FSID]);
		req->fsid = malloc(req->fsidlen);

		if (!req->client || !req->fsid) {
			data->err = -ENOMEM;
			return NL_STOP;
		}
		memcpy(req->fsid, nla_data(tb[NFSD_A_EXPKEY_FSID]),
		       req->fsidlen);
	}

	return NL_OK;
}

static int cache_nl_get_expkey_reqs(struct expkey_req **reqs_out,
				    int *nreqs_out)
{
	struct get_expkey_reqs_data data = { };
	struct nl_msg *msg;
	struct nl_cb *cb;
	int done = 0;
	int ret;

	msg = cache_nl_new_msg(nfsd_nl_family,
			       NFSD_CMD_EXPKEY_GET_REQS, NLM_F_DUMP);
	if (!msg)
		return -ENOMEM;

	cb = nl_cb_alloc(NL_CB_DEFAULT);
	if (!cb) {
		nlmsg_free(msg);
		return -ENOMEM;
	}

	nl_cb_set(cb, NL_CB_VALID, NL_CB_CUSTOM, get_expkey_reqs_cb, &data);
	nl_cb_set(cb, NL_CB_FINISH, NL_CB_CUSTOM, nl_finish_cb, &done);
	nl_cb_err(cb, NL_CB_CUSTOM, nl_error_cb, &done);

	ret = nl_send_auto(nfsd_nl_cmd_sock, msg);
	nlmsg_free(msg);
	if (ret < 0) {
		nl_cb_put(cb);
		return ret;
	}

	while (!done) {
		ret = nl_recvmsgs(nfsd_nl_cmd_sock, cb);
		if (ret < 0)
			break;
	}

	nl_cb_put(cb);

	if (data.err) {
		int i;
		for (i = 0; i < data.nreqs; i++) {
			free(data.reqs[i].client);
			free(data.reqs[i].fsid);
		}
		free(data.reqs);
		return data.err;
	}

	*reqs_out = data.reqs;
	*nreqs_out = data.nreqs;
	return 0;
}

static int nfsd_nl_add_expkey(struct nl_msg *msg, char *dom, int fsidtype,
			 char *fsid, int fsidlen, char *found_path)
{
	struct nlattr *nest;

	nest = nla_nest_start(msg, NFSD_A_EXPKEY_REQS_REQUESTS);
	if (!nest)
		return -1;

	if (nla_put_string(msg, NFSD_A_EXPKEY_CLIENT, dom) < 0 ||
	    nla_put_u8(msg, NFSD_A_EXPKEY_FSIDTYPE, fsidtype) < 0 ||
	    nla_put(msg, NFSD_A_EXPKEY_FSID, fsidlen, fsid) < 0 ||
	    nla_put_u64(msg, NFSD_A_EXPKEY_EXPIRY, 0x7fffffff) < 0)
		goto nla_failure;

	if (found_path) {
		if (nla_put_string(msg, NFSD_A_EXPKEY_PATH,
				   found_path) < 0)
			goto nla_failure;
	} else {
		if (nla_put_flag(msg, NFSD_A_EXPKEY_NEGATIVE) < 0)
			goto nla_failure;
	}

	nla_nest_end(msg, nest);
	return 0;

nla_failure:
	nla_nest_cancel(msg, nest);
	return -1;
}

/*
 * An fsid can name a filesystem that isn't mounted yet - an autofs
 * mountpoint, or a re-exported NFS server that is slow to answer.  Set the
 * request aside and try again later rather than declaring it stale, which
 * is what nfsd_fh() does with the "delayed" list on pipefs.
 */
struct delayed_expkey {
	char			*client;
	char			*fsid;
	int			fsidlen;
	int			fsidtype;
	time_t			last_attempt;
	struct delayed_expkey	*next;
};

static struct delayed_expkey *delayed_expkey;

static void delayed_expkey_enqueue(struct delayed_expkey *d)
{
	struct delayed_expkey **dp = &delayed_expkey;

	d->last_attempt = time(NULL);
	d->next = NULL;
	while (*dp)
		dp = &(*dp)->next;
	*dp = d;
}

static void delayed_expkey_free(struct delayed_expkey *d)
{
	free(d->client);
	free(d->fsid);
	free(d);
}

static void delayed_expkey_flush(void)
{
	while (delayed_expkey) {
		struct delayed_expkey *d = delayed_expkey;

		delayed_expkey = d->next;
		delayed_expkey_free(d);
	}
}

/* Does @d hold the deferred form of @req? */
static bool delayed_expkey_matches(struct delayed_expkey *d,
				   struct expkey_req *req)
{
	return d->fsidtype == req->fsidtype &&
	       d->fsidlen == req->fsidlen &&
	       !strcmp(d->client, req->client) &&
	       !memcmp(d->fsid, req->fsid, req->fsidlen);
}

/* Forget any deferred form of @req; it has been answered */
static void delayed_expkey_remove(struct expkey_req *req)
{
	struct delayed_expkey **dp = &delayed_expkey;

	while (*dp) {
		struct delayed_expkey *d = *dp;

		if (delayed_expkey_matches(d, req)) {
			*dp = d->next;
			delayed_expkey_free(d);
			return;
		}
		dp = &d->next;
	}
}

static void nl_delay_expkey(struct expkey_req *req)
{
	static bool queue_full_warned;
	unsigned int count = 0;
	struct delayed_expkey *d;

	for (d = delayed_expkey; d; d = d->next, count++)
		if (delayed_expkey_matches(d, req))
			return;

	if (delayed_is_full(count, &queue_full_warned, "fsid"))
		return;

	d = calloc(1, sizeof(*d));
	if (!d)
		return;

	d->client = strdup(req->client);
	d->fsid = malloc(req->fsidlen);
	if (!d->client || !d->fsid) {
		delayed_expkey_free(d);
		return;
	}
	memcpy(d->fsid, req->fsid, req->fsidlen);
	d->fsidlen = req->fsidlen;
	d->fsidtype = req->fsidtype;

	delayed_expkey_enqueue(d);
}

enum expkey_result {
	EXPKEY_ANSWERED,
	EXPKEY_RETRY,		/* not resolvable yet, ask again later */
	EXPKEY_FULL,		/* did not fit, flush the message and re-add */
};

/* Resolve one expkey request and append the answer to @msg */
static enum expkey_result nl_add_expkey_req(struct nl_msg *msg,
					    struct expkey_req *req)
{
	enum expkey_result res = EXPKEY_ANSWERED;
	char *found_path = NULL;
	char *dom = req->client;

	switch (lookup_fsid(dom, req->fsidtype, req->fsidlen, req->fsid,
			    &found_path)) {
	case FSID_LOOKUP_RETRY:
		return EXPKEY_RETRY;
	case FSID_LOOKUP_IGNORE:	/* answer negative rather than hang */
	case FSID_LOOKUP_ANSWER:
		break;
	}

	if (nfsd_nl_add_expkey(msg, dom, req->fsidtype, req->fsid,
			       req->fsidlen, found_path) < 0)
		res = EXPKEY_FULL;
	else if (!found_path)
		xlog(D_AUTH, "denied access to %s", *dom == '$' ? dom + 1 : dom);

	free(found_path);
	return res;
}

/*
 * Answer one request in a message of its own.  The kernel refuses an entry
 * whose path or whose client's auth_domain has gone away, and fails the
 * whole message when it does, so a rejected entry must not take the rest of
 * a batch down with it.
 */
static enum expkey_result nl_expkey_one(struct expkey_req *req)
{
	enum expkey_result res;
	struct nl_msg *msg;
	int kern_err = 0;

	msg = cache_nl_new_msg(nfsd_nl_family, NFSD_CMD_EXPKEY_SET_REQS, 0);
	if (!msg)
		return EXPKEY_RETRY;

	res = nl_add_expkey_req(msg, req);
	switch (res) {
	case EXPKEY_ANSWERED:
		if (cache_nl_set_reqs(nfsd_nl_cmd_sock, msg, &kern_err) < 0) {
			/*
			 * The kernel never answered - a broken socket, or a
			 * message we could not send - so the request is still
			 * unanswered.  Ask again later rather than drop it.
			 */
			if (!kern_err) {
				res = EXPKEY_RETRY;
				break;
			}
			/*
			 * Nothing to fall back on: a negative entry needs the
			 * same auth_domain the kernel may have just failed to
			 * find, and we cannot tell that apart from a path it
			 * refused.  Leave the request pending for the next
			 * upcall, as pipefs does when the channel write fails.
			 */
			xlog(L_WARNING, "%s: kernel rejected the fsid answer"
			     " for %s: %s", __func__, req->client,
			     strerror(-kern_err));
		}
		break;
	case EXPKEY_FULL:
		xlog(L_WARNING, "%s: skipping oversized entry", __func__);
		break;
	case EXPKEY_RETRY:
		break;
	}
	nlmsg_free(msg);
	return res;
}

/*
 * Answer [@start, @end) one at a time.  Building the batch may already have
 * deferred some of these, so an entry that resolves this time has to come back
 * off the retry queue, or it gets answered a second time.
 */
static void nl_expkey_singly(struct expkey_req *reqs, int start, int end)
{
	int i;

	for (i = start; i < end; i++)
		if (nl_expkey_one(&reqs[i]) == EXPKEY_RETRY)
			nl_delay_expkey(&reqs[i]);
		else
			delayed_expkey_remove(&reqs[i]);
}

/*
 * Retry the oldest deferred lookup if it is due.  Entries are queued in
 * time order, so only the head can be ready.
 */
static void nl_retry_expkey(void)
{
	struct delayed_expkey *d = delayed_expkey;
	struct expkey_req req;

	if (!d || d->last_attempt + RETRY_SEC > time(NULL))
		return;

	delayed_expkey = d->next;
	d->next = NULL;

	req.client = d->client;
	req.fsidtype = d->fsidtype;
	req.fsid = d->fsid;
	req.fsidlen = d->fsidlen;

	if (nl_expkey_one(&req) == EXPKEY_RETRY)
		delayed_expkey_enqueue(d);
	else
		delayed_expkey_free(d);
}

static void cache_nl_process_expkey(void)
{
	struct expkey_req *reqs = NULL;
	int nreqs = 0;
	int i = 0;

	if (cache_nl_get_expkey_reqs(&reqs, &nreqs)) {
		xlog(L_WARNING, "cache_nl_process_expkey: failed to get expkey requests");
		return;
	}

	if (!nreqs)
		return;

	xlog(D_CALL, "cache_nl_process_expkey: %d pending expkey requests", nreqs);

	while (i < nreqs) {
		int start = i;
		struct nl_msg *msg;

		msg = cache_nl_new_msg(nfsd_nl_family,
				       NFSD_CMD_EXPKEY_SET_REQS, 0);
		if (!msg)
			break;

		for (; i < nreqs; i++) {
			enum expkey_result res;

			res = nl_add_expkey_req(msg, &reqs[i]);
			if (res == EXPKEY_FULL)
				break;
			if (res == EXPKEY_RETRY)
				nl_delay_expkey(&reqs[i]);
		}

		/*
		 * One bad entry fails the whole message, so resubmit the
		 * batch singly to find out which and answer the rest.
		 */
		if (nl_msg_has_reqs(msg) &&
		    cache_nl_set_reqs(nfsd_nl_cmd_sock, msg, NULL) < 0) {
			xlog(D_CALL, "%s: batch refused, answering %d request%s"
			     " singly", __func__, i - start,
			     i - start == 1 ? "" : "s");
			nl_expkey_singly(reqs, start, i);
		}
		nlmsg_free(msg);

		/* First entry did not fit an empty message: answer it alone */
		if (i == start) {
			nl_expkey_singly(reqs, i, i + 1);
			i++;
		}
	}

	for (i = 0; i < nreqs; i++) {
		free(reqs[i].client);
		free(reqs[i].fsid);
	}
	free(reqs);
}

static void cache_nfsd_nl_process(void)
{
	unsigned int cache_mask;

	/* Drain pending nfsd notifications */
	cache_mask = cache_nfsd_nl_drain();

	auth_reload();

	/* Handle any pending svc_export requests */
	if (cache_mask & NFSD_CACHE_TYPE_SVC_EXPORT)
		cache_nl_process_export();

	/* Handle any pending expkey requests */
	if (cache_mask & NFSD_CACHE_TYPE_EXPKEY)
		cache_nl_process_expkey();
}

/*
 * Netlink-based sunrpc cache support.
 *
 * The sunrpc genl family handles auth.unix.ip and auth.unix.gid caches.
 * A SUNRPC_CMD_CACHE_NOTIFY on the "exportd" multicast group signals
 * pending cache requests.
 */
static struct nl_sock *sunrpc_nl_notify_sock;
static struct nl_sock *sunrpc_nl_cmd_sock;
static int sunrpc_nl_family;

static int cache_sunrpc_nl_open(void)
{
	return cache_genl_open(SUNRPC_FAMILY_NAME, SUNRPC_MCGRP_EXPORTD,
			       &sunrpc_nl_cmd_sock, &sunrpc_nl_notify_sock,
			       &sunrpc_nl_family);
}

static int sunrpc_notify_handler(struct nl_msg *msg, void *arg)
{
	unsigned int *cache_mask = arg;
	struct genlmsghdr *gnlh = nlmsg_data(nlmsg_hdr(msg));
	struct nlattr *tb[SUNRPC_A_CACHE_NOTIFY_MAX + 1];

	if (nla_parse(tb, SUNRPC_A_CACHE_NOTIFY_MAX,
		      genlmsg_attrdata(gnlh, 0),
		      genlmsg_attrlen(gnlh, 0), NULL) == 0 &&
	    tb[SUNRPC_A_CACHE_NOTIFY_CACHE_TYPE])
		*cache_mask |= nla_get_u32(tb[SUNRPC_A_CACHE_NOTIFY_CACHE_TYPE]);
	else
		*cache_mask = ~0U;

	xlog(D_NETLINK, "sunrpc_notify_handler: cache_mask=%x", *cache_mask);
	return NL_OK;
}

static unsigned int cache_sunrpc_nl_drain(void)
{
	unsigned int cache_mask = 0;
	struct nl_cb *cb;

	cb = nl_cb_alloc(NL_CB_DEFAULT);
	if (!cb)
		return ~0U;

	nl_cb_set(cb, NL_CB_SEQ_CHECK, NL_CB_CUSTOM,
		  nl_seq_check_handler, NULL);
	nl_cb_set(cb, NL_CB_VALID, NL_CB_CUSTOM, sunrpc_notify_handler,
		  &cache_mask);
	nl_recvmsgs(sunrpc_nl_notify_sock, cb);
	nl_cb_put(cb);
	return cache_mask;
}

/*
 * ip_map (auth.unix.ip) netlink handler
 */
struct ip_map_req {
	char	*class;
	char	*addr;
};

struct get_ip_map_reqs_data {
	struct ip_map_req	*reqs;
	int			nreqs;
	int			maxreqs;
	int			err;
};

static int get_ip_map_reqs_cb(struct nl_msg *msg, void *arg)
{
	struct get_ip_map_reqs_data *data = arg;
	struct genlmsghdr *gnlh = nlmsg_data(nlmsg_hdr(msg));
	struct nlattr *attr;
	int rem;

	nla_for_each_attr(attr, genlmsg_attrdata(gnlh, 0),
			  genlmsg_attrlen(gnlh, 0), rem) {
		struct nlattr *tb[SUNRPC_A_IP_MAP_EXPIRY + 1];
		struct ip_map_req *req;

		if (nla_type(attr) != SUNRPC_A_IP_MAP_REQS_REQUESTS)
			continue;

		if (nla_parse_nested(tb, SUNRPC_A_IP_MAP_EXPIRY, attr,
				     NULL))
			continue;

		if (!tb[SUNRPC_A_IP_MAP_CLASS] ||
		    !tb[SUNRPC_A_IP_MAP_ADDR])
			continue;

		if (data->nreqs >= data->maxreqs) {
			int newmax = data->maxreqs ? data->maxreqs * 2 : 16;
			struct ip_map_req *tmp;

			tmp = realloc(data->reqs, newmax * sizeof(*tmp));
			if (!tmp) {
				data->err = -ENOMEM;
				return NL_STOP;
			}
			data->reqs = tmp;
			data->maxreqs = newmax;
		}

		req = &data->reqs[data->nreqs++];
		req->class = strdup(nla_get_string(tb[SUNRPC_A_IP_MAP_CLASS]));
		req->addr = strdup(nla_get_string(tb[SUNRPC_A_IP_MAP_ADDR]));

		if (!req->class || !req->addr) {
			data->err = -ENOMEM;
			return NL_STOP;
		}
	}

	return NL_OK;
}

static int cache_nl_get_ip_map_reqs(struct ip_map_req **reqs_out,
				    int *nreqs_out)
{
	struct get_ip_map_reqs_data data = { };
	struct nl_msg *msg;
	struct nl_cb *cb;
	int done = 0;
	int ret;

	msg = cache_nl_new_msg(sunrpc_nl_family,
			       SUNRPC_CMD_IP_MAP_GET_REQS, NLM_F_DUMP);
	if (!msg)
		return -ENOMEM;

	cb = nl_cb_alloc(NL_CB_DEFAULT);
	if (!cb) {
		nlmsg_free(msg);
		return -ENOMEM;
	}

	nl_cb_set(cb, NL_CB_VALID, NL_CB_CUSTOM, get_ip_map_reqs_cb, &data);
	nl_cb_set(cb, NL_CB_FINISH, NL_CB_CUSTOM, nl_finish_cb, &done);
	nl_cb_err(cb, NL_CB_CUSTOM, nl_error_cb, &done);

	ret = nl_send_auto(sunrpc_nl_cmd_sock, msg);
	nlmsg_free(msg);
	if (ret < 0) {
		nl_cb_put(cb);
		return ret;
	}

	while (!done) {
		ret = nl_recvmsgs(sunrpc_nl_cmd_sock, cb);
		if (ret < 0)
			break;
	}

	nl_cb_put(cb);

	if (data.err) {
		int i;
		for (i = 0; i < data.nreqs; i++) {
			free(data.reqs[i].class);
			free(data.reqs[i].addr);
		}
		free(data.reqs);
		return data.err;
	}

	*reqs_out = data.reqs;
	*nreqs_out = data.nreqs;
	return 0;
}

static int nl_add_ip_map(struct nl_msg *msg, char *class, char *addr,
			 char *domain, int ttl)
{
	struct nlattr *nest;
	time_t now = time(0);

	nest = nla_nest_start(msg, SUNRPC_A_IP_MAP_REQS_REQUESTS);
	if (!nest)
		return -1;

	if (nla_put_string(msg, SUNRPC_A_IP_MAP_CLASS, class) < 0 ||
	    nla_put_string(msg, SUNRPC_A_IP_MAP_ADDR, addr) < 0 ||
	    nla_put_u64(msg, SUNRPC_A_IP_MAP_EXPIRY, now + ttl) < 0)
		goto nla_failure;

	if (domain) {
		if (nla_put_string(msg, SUNRPC_A_IP_MAP_DOMAIN,
				   domain) < 0)
			goto nla_failure;
	} else {
		if (nla_put_flag(msg, SUNRPC_A_IP_MAP_NEGATIVE) < 0)
			goto nla_failure;
	}

	nla_nest_end(msg, nest);
	return 0;

nla_failure:
	nla_nest_cancel(msg, nest);
	return -1;
}

static void cache_nl_process_ip_map(void)
{
	struct ip_map_req *reqs = NULL;
	int nreqs = 0;
	struct nl_msg *msg;
	int i;

	if (cache_nl_get_ip_map_reqs(&reqs, &nreqs)) {
		xlog(L_WARNING, "cache_nl_process_ip_map: failed to get ip_map requests");
		return;
	}

	if (!nreqs)
		return;

	xlog(D_CALL, "cache_nl_process_ip_map: %d pending ip_map requests",
	     nreqs);

	msg = cache_nl_new_msg(sunrpc_nl_family,
			       SUNRPC_CMD_IP_MAP_SET_REQS, 0);
	if (!msg)
		goto out_free;

	for (i = 0; i < nreqs; i++) {
		char *class = reqs[i].class;
		char *ipaddr = reqs[i].addr;
		char *client = NULL;
		char *domain = NULL;
		char *dom_alloc = NULL;
		struct addrinfo *tmp = NULL;

		if (strcmp(class, "nfsd") == 0) {
			tmp = host_pton(ipaddr);
			if (tmp) {
				struct addrinfo *ai;

				ai = client_resolve(tmp->ai_addr);
				if (ai) {
					client = client_compose(ai);
					nfs_freeaddrinfo(ai);
				}
			}

			if (use_ipaddr && client) {
				dom_alloc = malloc(strlen(ipaddr) + 2);
				if (dom_alloc) {
					dom_alloc[0] = '$';
					strcpy(dom_alloc + 1, ipaddr);
					domain = dom_alloc;
				}
			} else if (client) {
				domain = *client ? client : "DEFAULT";
			}
		}

		if (nl_add_ip_map(msg, class, ipaddr, domain,
				  default_ttl) < 0) {
			cache_nl_flush_reqs(sunrpc_nl_cmd_sock, msg, "ip_map");
			nlmsg_free(msg);
			msg = cache_nl_new_msg(sunrpc_nl_family,
					       SUNRPC_CMD_IP_MAP_SET_REQS, 0);
			if (!msg) {
				free(dom_alloc);
				free(client);
				nfs_freeaddrinfo(tmp);
				goto out_free;
			}
			if (nl_add_ip_map(msg, class, ipaddr, domain,
					  default_ttl) < 0)
				xlog(L_WARNING, "%s: skipping oversized "
				     "entry for %s", __func__, ipaddr);
		}

		if (tmp && !client)
			xlog(D_AUTH, "failed authentication for IP %s",
			     ipaddr);
		else if (client && !use_ipaddr)
			xlog(D_AUTH, "successful authentication for IP %s as %s",
			     ipaddr, *client ? client : "DEFAULT");
		else if (client)
			xlog(D_AUTH, "successful authentication for IP %s",
			     ipaddr);

		free(dom_alloc);
		free(client);
		nfs_freeaddrinfo(tmp);
	}

	cache_nl_flush_reqs(sunrpc_nl_cmd_sock, msg, "ip_map");
	nlmsg_free(msg);

out_free:
	for (i = 0; i < nreqs; i++) {
		free(reqs[i].class);
		free(reqs[i].addr);
	}
	free(reqs);
}

/*
 * unix_gid (auth.unix.gid) netlink handler
 */
struct unix_gid_req {
	uid_t	uid;
};

struct get_unix_gid_reqs_data {
	struct unix_gid_req	*reqs;
	int			nreqs;
	int			maxreqs;
	int			err;
};

static int get_unix_gid_reqs_cb(struct nl_msg *msg, void *arg)
{
	struct get_unix_gid_reqs_data *data = arg;
	struct genlmsghdr *gnlh = nlmsg_data(nlmsg_hdr(msg));
	struct nlattr *attr;
	int rem;

	nla_for_each_attr(attr, genlmsg_attrdata(gnlh, 0),
			  genlmsg_attrlen(gnlh, 0), rem) {
		struct nlattr *tb[SUNRPC_A_UNIX_GID_EXPIRY + 1];
		struct unix_gid_req *req;

		if (nla_type(attr) != SUNRPC_A_UNIX_GID_REQS_REQUESTS)
			continue;

		if (nla_parse_nested(tb, SUNRPC_A_UNIX_GID_EXPIRY, attr,
				     NULL))
			continue;

		if (!tb[SUNRPC_A_UNIX_GID_UID])
			continue;

		if (data->nreqs >= data->maxreqs) {
			int newmax = data->maxreqs ? data->maxreqs * 2 : 16;
			struct unix_gid_req *tmp;

			tmp = realloc(data->reqs, newmax * sizeof(*tmp));
			if (!tmp) {
				data->err = -ENOMEM;
				return NL_STOP;
			}
			data->reqs = tmp;
			data->maxreqs = newmax;
		}

		req = &data->reqs[data->nreqs++];
		req->uid = nla_get_u32(tb[SUNRPC_A_UNIX_GID_UID]);
	}

	return NL_OK;
}

static int cache_nl_get_unix_gid_reqs(struct unix_gid_req **reqs_out,
				      int *nreqs_out)
{
	struct get_unix_gid_reqs_data data = { };
	struct nl_msg *msg;
	struct nl_cb *cb;
	int done = 0;
	int ret;

	msg = cache_nl_new_msg(sunrpc_nl_family,
			       SUNRPC_CMD_UNIX_GID_GET_REQS, NLM_F_DUMP);
	if (!msg)
		return -ENOMEM;

	cb = nl_cb_alloc(NL_CB_DEFAULT);
	if (!cb) {
		nlmsg_free(msg);
		return -ENOMEM;
	}

	nl_cb_set(cb, NL_CB_VALID, NL_CB_CUSTOM, get_unix_gid_reqs_cb,
		  &data);
	nl_cb_set(cb, NL_CB_FINISH, NL_CB_CUSTOM, nl_finish_cb, &done);
	nl_cb_err(cb, NL_CB_CUSTOM, nl_error_cb, &done);

	ret = nl_send_auto(sunrpc_nl_cmd_sock, msg);
	nlmsg_free(msg);
	if (ret < 0) {
		nl_cb_put(cb);
		return ret;
	}

	while (!done) {
		ret = nl_recvmsgs(sunrpc_nl_cmd_sock, cb);
		if (ret < 0)
			break;
	}

	nl_cb_put(cb);

	if (data.err) {
		free(data.reqs);
		return data.err;
	}

	*reqs_out = data.reqs;
	*nreqs_out = data.nreqs;
	return 0;
}

static int nl_add_unix_gid(struct nl_msg *msg, uid_t uid, gid_t *groups,
			   int ngroups, int ttl)
{
	struct nlattr *nest;
	time_t now = time(0);
	int i;

	nest = nla_nest_start(msg, SUNRPC_A_UNIX_GID_REQS_REQUESTS);
	if (!nest)
		return -1;

	if (nla_put_u32(msg, SUNRPC_A_UNIX_GID_UID, uid) < 0 ||
	    nla_put_u64(msg, SUNRPC_A_UNIX_GID_EXPIRY, now + ttl) < 0)
		goto nla_failure;

	if (ngroups >= 0) {
		for (i = 0; i < ngroups; i++)
			if (nla_put_u32(msg, SUNRPC_A_UNIX_GID_GIDS, groups[i]) < 0)
				goto nla_failure;
	} else {
		if (nla_put_flag(msg, SUNRPC_A_UNIX_GID_NEGATIVE) < 0)
			goto nla_failure;
	}

	nla_nest_end(msg, nest);
	return 0;
nla_failure:
	nla_nest_cancel(msg, nest);
	return -1;
}

static void cache_nl_process_unix_gid(void)
{
	struct unix_gid_req *reqs = NULL;
	int nreqs = 0;
	struct nl_msg *msg;
	static gid_t *groups = NULL;
	static int groups_len = 0;
	int i;

	if (cache_nl_get_unix_gid_reqs(&reqs, &nreqs)) {
		xlog(L_WARNING, "cache_nl_process_unix_gid: failed to get unix_gid requests");
		return;
	}

	if (!nreqs)
		return;

	xlog(D_CALL, "cache_nl_process_unix_gid: %d pending unix_gid requests",
	     nreqs);

	if (groups_len == 0) {
		groups = malloc(sizeof(gid_t) * INITIAL_MANAGED_GROUPS);
		if (!groups)
			goto out_free;
		groups_len = INITIAL_MANAGED_GROUPS;
	}

	msg = cache_nl_new_msg(sunrpc_nl_family,
			       SUNRPC_CMD_UNIX_GID_SET_REQS, 0);
	if (!msg)
		goto out_free;

	for (i = 0; i < nreqs; i++) {
		uid_t uid = reqs[i].uid;
		struct passwd *pw;
		int ngroups;
		int rv;
		int ret;
		int ttl;

		ngroups = groups_len;
		errno = 0;
		pw = getpwuid(uid);
		ttl = passwd_lookup_ttl(pw, errno);
		if (!pw) {
			rv = -1;
		} else {
			rv = getgrouplist(pw->pw_name, pw->pw_gid,
					  groups, &ngroups);
			if (rv == -1 && ngroups >= groups_len) {
				gid_t *more_groups;

				more_groups = realloc(groups,
						      sizeof(gid_t) * ngroups);
				if (!more_groups) {
					rv = -1;
				} else {
					groups = more_groups;
					groups_len = ngroups;
					rv = getgrouplist(pw->pw_name,
							  pw->pw_gid,
							  groups, &ngroups);
				}
			}
		}

		if (rv >= 0)
			ret = nl_add_unix_gid(msg, uid, groups, ngroups, ttl);
		else
			ret = nl_add_unix_gid(msg, uid, NULL, -1, ttl);

		if (ret < 0) {
			/* Flush current message and retry with a fresh one */
			cache_nl_flush_reqs(sunrpc_nl_cmd_sock, msg, "unix_gid");
			nlmsg_free(msg);
			msg = cache_nl_new_msg(sunrpc_nl_family,
					       SUNRPC_CMD_UNIX_GID_SET_REQS, 0);
			if (!msg)
				goto out_free;

			if (rv >= 0)
				ret = nl_add_unix_gid(msg, uid, groups, ngroups, ttl);
			else
				ret = nl_add_unix_gid(msg, uid, NULL, -1, ttl);
			if (ret < 0)
				xlog(L_WARNING, "%s: skipping oversized entry for uid %u",
				     __func__, uid);
		}
	}

	cache_nl_flush_reqs(sunrpc_nl_cmd_sock, msg, "unix_gid");
	nlmsg_free(msg);

out_free:
	free(reqs);
}

static void cache_sunrpc_nl_process(void)
{
	unsigned int cache_mask;

	/* Drain pending sunrpc notifications */
	cache_mask = cache_sunrpc_nl_drain();

	auth_reload();

	/* Handle any pending ip_map requests */
	if (cache_mask & SUNRPC_CACHE_TYPE_IP_MAP)
		cache_nl_process_ip_map();

	/* Handle any pending unix_gid requests */
	if (manage_gids && (cache_mask & SUNRPC_CACHE_TYPE_UNIX_GID))
		cache_nl_process_unix_gid();
}

/* The kernel takes per-export I/O modes only over netlink */
static void warn_iomode_unsupported(struct exportent *exp)
{
	static bool warned;

	if (warned || (exp->e_read_io == NFSD_IO_UNSET &&
		       exp->e_write_io == NFSD_IO_UNSET))
		return;

	xlog(L_WARNING, "%s: read_io= and write_io= need the netlink "
	     "export interface, ignoring", exp->e_path);
	warned = true;
}

static int dump_to_cache(int f, char *buf, int blen, char *domain,
			 char *path, struct exportent *exp, int ttl)
{
	char *bp = buf;
	time_t now = time(0);
	size_t buflen;
	ssize_t err;

	if (ttl <= 1)
		ttl = default_ttl;

	qword_add(&bp, &blen, domain);
	qword_add(&bp, &blen, path);
	if (exp) {
		struct export_attrs ea;

		if (export_attrs_build(&ea, path, exp) < 0)
			return -1;

		qword_adduint(&bp, &blen, now + exp->e_ttl);
		qword_addint(&bp, &blen, ea.flags);
		qword_addint(&bp, &blen, exp->e_anonuid);
		qword_addint(&bp, &blen, exp->e_anongid);
		qword_addint(&bp, &blen, ea.fsidnum);

		write_fsloc(&bp, &blen, exp);
		write_secinfo(&bp, &blen, exp, ea.sec_mask, ea.sec_extra);
		if (ea.have_uuid) {
			qword_add(&bp, &blen, "uuid");
			qword_addhex(&bp, &blen, ea.uuid, 16);
		}
		write_xprtsec(&bp, &blen, exp);
		warn_iomode_unsupported(exp);
		xlog(D_AUTH, "granted access to %s for %s",
		     path, *domain == '$' ? domain+1 : domain);
	} else {
		qword_adduint(&bp, &blen, now + ttl);
		xlog(D_AUTH, "denied access to %s for %s",
		     path, *domain == '$' ? domain+1 : domain);
	}
	qword_addeol(&bp, &blen);
	if (blen <= 0) {
		errno = ENOBUFS;
		return -1;
	}
	buflen = bp - buf;
	err = cache_write(f, buf, buflen);
	if (err < 0)
		return err;
	if ((size_t)err != buflen) {
		errno = ENOSPC;
		return -1;
	}
	return 0;
}

static nfs_export *
lookup_export(char *dom, char *path, struct addrinfo *ai)
{
	nfs_export *exp;
	nfs_export *found = NULL;
	int found_type = 0;
	int i;

	for (i=0 ; i < MCL_MAXTYPES; i++) {
		for (exp = exportlist[i].p_head; exp; exp = exp->m_next) {
			if (!export_matches(exp, dom, path, ai))
				continue;
			if (!found) {
				found = exp;
				found_type = i;
				continue;
			}
			/* Always prefer non-V4ROOT exports */
			if (exp->m_export.e_flags & NFSEXP_V4ROOT)
				continue;
			if (found->m_export.e_flags & NFSEXP_V4ROOT) {
				found = exp;
				found_type = i;
				continue;
			}

			/* If one is a CROSSMOUNT, then prefer the longest path */
			if (((found->m_export.e_flags & NFSEXP_CROSSMOUNT) ||
			     (exp->m_export.e_flags & NFSEXP_CROSSMOUNT)) &&
			    strlen(found->m_export.e_path) !=
			    strlen(exp->m_export.e_path)) {

				if (strlen(exp->m_export.e_path) >
				    strlen(found->m_export.e_path)) {
					found = exp;
					found_type = i;
				}
				continue;

			} else if (found_type == i && found->m_warned == 0) {
				xlog(L_WARNING, "%s exported to both %s and %s, "
				     "arbitrarily choosing options from first",
				     path, found->m_client->m_hostname, exp->m_client->m_hostname);
				found->m_warned = 1;
			}
		}
	}
	return found;
}

#ifdef HAVE_JUNCTION_SUPPORT

#include <libxml/parser.h>
#include "junction.h"

struct nfs_fsloc_set {
	int			 ns_ttl;
	struct nfs_fsloc	*ns_current;
	struct nfs_fsloc	*ns_list;
};

/*
 * Find the export entry for the parent of "pathname".
 * Caller must not free returned exportent.
 */
static struct exportent *lookup_parent_export(char *dom,
		const char *pathname, struct addrinfo *ai)
{
	char *parent, *slash;
	nfs_export *result;

	parent = strdup(pathname);
	if (parent == NULL) {
		xlog(D_GENERAL, "%s: failed to allocate parent path buffer",
			__func__);
		goto out_default;
	}
	xlog(D_CALL, "%s: pathname = '%s'", __func__, pathname);

again:
	/* shorten pathname by one component */
	slash = strrchr(parent, '/');
	if (slash == NULL) {
		xlog(D_GENERAL, "%s: no slash found in pathname",
			__func__);
		goto out_default;
	}
	*slash = '\0';

	if (strlen(parent) == 0) {
		result = lookup_export(dom, "/", ai);
		if (result == NULL) {
			xlog(L_ERROR, "%s: no root export found.", __func__);
			goto out_default;
		}
		goto out;
	}

	result = lookup_export(dom, parent, ai);
	if (result == NULL) {
		xlog(D_GENERAL, "%s: lookup_export(%s) found nothing",
			__func__, parent);
		goto again;
	}

out:
	xlog(D_CALL, "%s: found export for %s", __func__, parent);
	free(parent);
	return &result->m_export;

out_default:
	free(parent);
	return mkexportent("*", "/", "insecure");
}

static int get_next_location(struct nfs_fsloc_set *locset,
		char **hostname, char **export_path, int *ttl)
{
	char *hostname_tmp, *export_path_tmp;
	struct nfs_fsloc *fsloc;

	if (locset->ns_current == NULL)
		return ENOENT;
	fsloc = locset->ns_current;

	hostname_tmp = strdup(fsloc->nfl_hostname);
	if (hostname_tmp == NULL)
		return ENOMEM;

	if (nsdb_path_array_to_posix(fsloc->nfl_rootpath,
					&export_path_tmp)) {
		free(hostname_tmp);
		return EINVAL;
	}

	*hostname = hostname_tmp;
	*export_path = export_path_tmp;
	*ttl = locset->ns_ttl;
	locset->ns_current = locset->ns_current->nfl_next;
	return 0;
}

/*
 * Walk through a set of FS locations and build an e_fslocdata string.
 * Returns true if all went to plan; otherwise, false.
 */
static bool locations_to_fslocdata(struct nfs_fsloc_set *locations,
		char *fslocdata, size_t remaining, int *ttl)
{
	char *server, *last_path, *rootpath, *ptr;
	_Bool seen = false;

	last_path = NULL;
	rootpath = NULL;
	server = NULL;
	ptr = fslocdata;
	*ttl = 0;

	for (;;) {
		int len, status;

		status = get_next_location(locations, &server,
							&rootpath, ttl);
		if (status == ENOENT)
			break;
		if (status) {
			xlog(D_GENERAL, "%s: failed to parse location: %s",
				__func__, strerror(status));
			goto out_false;
		}
		xlog(D_GENERAL, "%s: Location: %s:%s",
			__func__, server, rootpath);

		if (last_path && strcmp(rootpath, last_path) == 0) {
			len = snprintf(ptr, remaining, "+%s", server);
			if (len < 0) {
				xlog(D_GENERAL, "%s: snprintf: %m", __func__);
				goto out_false;
			}
			if ((size_t)len >= remaining) {
				xlog(D_GENERAL, "%s: fslocdata buffer overflow", __func__);
				goto out_false;
			}
			remaining -= (size_t)len;
			ptr += len;
		} else {
			if (last_path == NULL)
				len = snprintf(ptr, remaining, "%s@%s",
							rootpath, server);
			else
				len = snprintf(ptr, remaining, ":%s@%s",
							rootpath, server);
			if (len < 0) {
				xlog(D_GENERAL, "%s: snprintf: %m", __func__);
				goto out_false;
			}
			if ((size_t)len >= remaining) {
				xlog(D_GENERAL, "%s: fslocdata buffer overflow",
					__func__);
				goto out_false;
			}
			remaining -= (size_t)len;
			ptr += len;
			free(last_path);
			last_path = rootpath;
			rootpath = NULL;
		}

		seen = true;
		free(rootpath);
		rootpath = NULL;
		free(server);
		server = NULL;
	}

	free(last_path);
	xlog(D_CALL, "%s: fslocdata='%s', ttl=%d",
		__func__, fslocdata, *ttl);
	return seen;

out_false:
	free(last_path);
	free(rootpath);
	free(server);
	return false;
}

/*
 * Duplicate the junction's parent's export options and graft in
 * the fslocdata we constructed from the locations list.
 */
static struct exportent *create_junction_exportent(struct exportent *parent,
		const char *junction, const char *fslocdata, int ttl)
{
	static struct exportent *eep;

	if (strlen(junction) >= sizeof(eep->e_path)) {
		xlog(L_ERROR, "%s: junction path %s too long", __func__,
		     junction);
		return NULL;
	}

	eep = (struct exportent *)malloc(sizeof(*eep));
	if (eep == NULL)
		goto out_nomem;

	dupexportent(eep, parent);
	strcpy(eep->e_path, junction);
	eep->e_hostname = strdup(parent->e_hostname);
	if (eep->e_hostname == NULL) {
		free(eep);
		goto out_nomem;
	}
	free(eep->e_uuid);
	eep->e_uuid = NULL;
	eep->e_ttl = (unsigned int)ttl;

	free(eep->e_fslocdata);
	eep->e_fslocdata = strdup(fslocdata);
	if (eep->e_fslocdata == NULL) {
		free(eep->e_hostname);
		free(eep);
		goto out_nomem;
	}
	eep->e_fslocmethod = FSLOC_REFER;
	return eep;

out_nomem:
	xlog(L_ERROR, "%s: No memory", __func__);
	return NULL;
}

/*
 * Walk through the set of FS locations and build an exportent.
 * Returns pointer to an exportent if "junction" refers to a junction.
 */
static struct exportent *locations_to_export(struct nfs_fsloc_set *locations,
		const char *junction, struct exportent *parent)
{
	static char fslocdata[BUFSIZ];
	int ttl;

	fslocdata[0] = '\0';
	if (!locations_to_fslocdata(locations, fslocdata, sizeof(fslocdata), &ttl))
		return NULL;
	return create_junction_exportent(parent, junction, fslocdata, ttl);
}

static int
nfs_get_basic_junction(const char *junct_path, struct nfs_fsloc_set **locset)
{
	struct nfs_fsloc_set *new;
	FedFsStatus retval;

	new = calloc(1, sizeof(struct nfs_fsloc_set));
	if (new == NULL)
		return ENOMEM;

	retval = nfs_get_locations(junct_path, &new->ns_list);
	if (retval) {
		nfs_free_locations(new->ns_list);
		free(new);
		return EINVAL;
	}

	new->ns_current = new->ns_list;
	new->ns_ttl = 300;
	*locset = new;
	return 0;
}

static struct exportent *lookup_junction(char *dom, const char *pathname,
		struct addrinfo *ai)
{
	struct exportent *parent, *exp = NULL;
	struct nfs_fsloc_set *locations;
	int status;

	xmlInitParser();

	if (nfs_is_junction(pathname)) {
		xlog(D_GENERAL, "%s: %s is not a junction",
			__func__, pathname);
		goto out;
	}
	status = nfs_get_basic_junction(pathname, &locations);
	if (status) {
		xlog(L_WARNING, "Dangling junction %s: %s",
			pathname, strerror(status));
		goto out;
	}

	parent = lookup_parent_export(dom, pathname, ai);
	if (parent == NULL)
		goto free_locations;

	exp = locations_to_export(locations, pathname, parent);

free_locations:
	nfs_free_locations(locations->ns_list);
	free(locations);

out:
	xmlCleanupParser();
	return exp;
}

static struct exportent *lookup_nonexport_ent(char *dom, char *path,
		struct addrinfo *ai)
{
	return lookup_junction(dom, path, ai);
}

#else	/* !HAVE_JUNCTION_SUPPORT */

static struct exportent *lookup_nonexport_ent(char *UNUSED(dom),
		char *UNUSED(path), struct addrinfo *UNUSED(ai))
{
	return NULL;
}

#endif	/* !HAVE_JUNCTION_SUPPORT */

static void lookup_nonexport(int f, char *buf, int buflen, char *dom, char *path,
		struct addrinfo *ai)
{
	struct exportent *eep;

	eep = lookup_nonexport_ent(dom, path, ai);
	dump_to_cache(f, buf, buflen, dom, path, eep, 0);
	free_junction(eep);
}

static void nfsd_export(int f)
{
	/* requests are:
	 *  domain path
	 * determine export options and return:
	 *  domain path expiry flags anonuid anongid fsid
	 */

	char *dom, *path;
	nfs_export *found = NULL;
	struct addrinfo *ai = NULL;
	char buf[RPC_CHAN_BUF_SIZE], *bp;
	int blen;

	blen = cache_read(f, buf, sizeof(buf));
	if (blen <= 0 || buf[blen-1] != '\n') return;
	buf[blen-1] = 0;

	xlog(D_CALL, "nfsd_export: inbuf '%s'", buf);

	bp = buf;
	dom = malloc(blen);
	path = malloc(blen);

	if (!dom || !path)
		goto out;

	if (qword_get(&bp, dom, blen) <= 0)
		goto out;
	if (qword_get(&bp, path, blen) <= 0)
		goto out;

	auth_reload();

	if (is_ipaddr_client(dom)) {
		ai = lookup_client_addr(dom);
		if (!ai)
			goto out;
	}

	found = lookup_export(dom, path, ai);

	if (found) {
		char *mp = found->m_export.e_mountpoint;

		if (mp && !*mp)
			mp = found->m_export.e_path;
		errno = 0;
		if (mp && !is_mountpoint(mp)) {
			if (errno != 0 && !path_lookup_error(errno))
				goto out;
			/* Exportpoint is not mounted, so tell kernel it is
			 * not available.
			 * This will cause it not to appear in the V4 Pseudo-root
			 * and so a "mount" of this path will fail, just like with
			 * V3.
			 * Any filehandle for this mountpoint from an earlier
			 * mount will block in nfsd.fh lookup.
			 */
			xlog(L_WARNING,
			     "Cannot export path '%s': not a mountpoint",
			     path);
			dump_to_cache(f, buf, sizeof(buf), dom, path,
				      NULL, 60);
		} else if (dump_to_cache(f, buf, sizeof(buf), dom, path,
					 &found->m_export, 0) < 0) {
			/*
			 * We could not work out the attributes this time.
			 * Leave the request for the next upcall rather than
			 * denying an export that is probably fine.
			 */
			if (errno == EAGAIN)
				goto out;
			xlog(export_is_explicit(found, path) ? L_WARNING
							     : D_GENERAL,
			     "Cannot export %s, possibly unsupported filesystem"
			     " or fsid= required", path);
			dump_to_cache(f, buf, sizeof(buf), dom, path, NULL, 0);
		}
	} else
		lookup_nonexport(f, buf, sizeof(buf), dom, path, ai);

 out:
	xlog(D_CALL, "nfsd_export: found %p path %s", found, path ? path : NULL);
	if (dom) free(dom);
	if (path) free(path);
	nfs_freeaddrinfo(ai);
}


struct {
	char *cache_name;
	void (*cache_handle)(int f);
	int f;
} cachelist[] = {
	{ "auth.unix.ip", auth_unix_ip, -1 },
	{ "auth.unix.gid", auth_unix_gid, -1 },
	{ "nfsd.export", nfsd_export, -1 },
	{ "nfsd.fh", nfsd_fh, -1 },
	{ NULL, NULL, -1 }
};

extern int manage_gids;

/**
 * cache_open - prepare communications channels with kernel RPC caches
 *
 */
void cache_open(void)
{
	int i;

	if (!no_netlink && cache_nfsd_nl_open() == 0) {
		if (cache_sunrpc_nl_open() == 0) {
			/*
			 * Check for pending requests, in case any
			 * were queued before we opened the socket.
			 */
			auth_reload();
			if (no_netlink)
				goto fallback;
			cache_nl_process_export();
			cache_nl_process_expkey();
			cache_nl_process_ip_map();
			if (manage_gids)
				cache_nl_process_unix_gid();
			return;
		}
fallback:
		xlog(L_NOTICE, "sunrpc netlink family unavailable, falling back to /proc");
		nl_socket_free(nfsd_nl_notify_sock);
		nfsd_nl_notify_sock = NULL;
		nl_socket_free(nfsd_nl_cmd_sock);
		nfsd_nl_cmd_sock = NULL;
		nl_socket_free(sunrpc_nl_notify_sock);
		sunrpc_nl_notify_sock = NULL;
		nl_socket_free(sunrpc_nl_cmd_sock);
		sunrpc_nl_cmd_sock = NULL;
	}

	for (i=0; cachelist[i].cache_name; i++ ) {
		char path[100];
		if (!manage_gids && cachelist[i].cache_handle == auth_unix_gid)
			continue;
		sprintf(path, "/proc/net/rpc/%s/channel", cachelist[i].cache_name);
		cachelist[i].f = open(path, O_RDWR);
	}
}

/**
 * cache_set_fds - prepare cache file descriptors for one iteration of the service loop
 * @fdset: pointer to fd_set to prepare
 */
void cache_set_fds(fd_set *fdset)
{
	int i;
	for (i=0; cachelist[i].cache_name; i++) {
		if (cachelist[i].f >= 0)
			FD_SET(cachelist[i].f, fdset);
	}
	if (nfsd_nl_notify_sock)
		FD_SET(nl_socket_get_fd(nfsd_nl_notify_sock), fdset);
	if (sunrpc_nl_notify_sock)
		FD_SET(nl_socket_get_fd(sunrpc_nl_notify_sock), fdset);
}

/**
 * cache_process_req - process any active cache file descriptors during service loop iteration
 * @fdset: pointer to fd_set to examine for activity
 */
int cache_process_req(fd_set *readfds)
{
	int i;
	int cnt = 0;
	for (i=0; cachelist[i].cache_name; i++) {
		if (cachelist[i].f >= 0 &&
		    FD_ISSET(cachelist[i].f, readfds)) {
			cnt++;
			cachelist[i].cache_handle(cachelist[i].f);
			FD_CLR(cachelist[i].f, readfds);
		}
	}
	if (nfsd_nl_notify_sock &&
	    FD_ISSET(nl_socket_get_fd(nfsd_nl_notify_sock), readfds)) {
		cnt++;
		cache_nfsd_nl_process();
		FD_CLR(nl_socket_get_fd(nfsd_nl_notify_sock), readfds);
	}
	if (sunrpc_nl_notify_sock &&
	    FD_ISSET(nl_socket_get_fd(sunrpc_nl_notify_sock), readfds)) {
		cnt++;
		cache_sunrpc_nl_process();
		FD_CLR(nl_socket_get_fd(sunrpc_nl_notify_sock), readfds);
	}
	return cnt;
}

/*
 * SIGHUP, SIGINT and SIGTERM are held blocked from cache_block_signals()
 * on, so no handler can run while the daemon is in the middle of malloc()
 * or anything else that isn't async-signal-safe.  A single-process daemon
 * reads them from cache_sigfd in cache_process().  Worker children get the
 * default actions back, and the parent of the workers takes them with a
 * handler that does nothing but pass SIGTERM on to the process group.
 */
static int cache_sigfd = -1;
static volatile sig_atomic_t stop_signal;

static void cache_signal_mask(sigset_t *mask)
{
	sigemptyset(mask);
	sigaddset(mask, SIGHUP);
	sigaddset(mask, SIGINT);
	sigaddset(mask, SIGTERM);
}

/**
 * cache_block_signals - start taking termination signals via signalfd
 *
 * Call this where a daemon would otherwise install its SIGTERM handler.
 * Once cache_process() has picked up SIGINT or SIGTERM,
 * cache_stop_signal() returns it and the caller should shut down.
 */
void cache_block_signals(void)
{
	struct sigaction sa;
	sigset_t mask;

	cache_signal_mask(&mask);
	if (sigprocmask(SIG_BLOCK, &mask, NULL) < 0)
		xlog(L_FATAL, "cannot block signals: %m");

	/* An ignored signal is discarded, not left pending for signalfd */
	sa.sa_handler = SIG_DFL;
	sa.sa_flags = 0;
	sigemptyset(&sa.sa_mask);
	sigaction(SIGHUP, &sa, NULL);
	sigaction(SIGINT, &sa, NULL);
	sigaction(SIGTERM, &sa, NULL);

	cache_sigfd = signalfd(-1, &mask, SFD_NONBLOCK | SFD_CLOEXEC);
	if (cache_sigfd < 0)
		xlog(L_FATAL, "cannot create signalfd: %m");
}

/**
 * cache_stop_signal - the SIGINT or SIGTERM that asked us to exit, or 0
 */
int cache_stop_signal(void)
{
	return stop_signal;
}

static void cache_read_signals(void)
{
	struct signalfd_siginfo si;

	while (read(cache_sigfd, &si, sizeof(si)) == sizeof(si)) {
		if (si.ssi_signo == SIGHUP) {
			/* don't exit on SIGHUP */
			xlog(L_NOTICE, "Received SIGHUP... Ignoring.");
			continue;
		}
		stop_signal = si.ssi_signo;
	}
}

/**
 * cache_process - process incoming upcalls
 * Returns -ve on error, or number of fds in svc_fds
 * that might need processing.
 */
int cache_process(fd_set *readfds)
{
	fd_set fdset;
	int	selret;
	struct timeval tv = { 24*3600, 0 };

	if (!readfds) {
		FD_ZERO(&fdset);
		readfds = &fdset;
	}
	cache_set_fds(readfds);
	v4clients_set_fds(readfds);
	if (cache_sigfd >= 0)
		FD_SET(cache_sigfd, readfds);

	if (delayed || delayed_expkey || delayed_export) {
		time_t now = time(NULL);
		time_t delay = RETRY_SEC;

		if (delayed)
			delay = retry_delay(&delayed->last_attempt, now, delay);
		if (delayed_expkey)
			delay = retry_delay(&delayed_expkey->last_attempt, now,
					    delay);
		if (delayed_export)
			delay = retry_delay(&delayed_export->last_attempt, now,
					    delay);
		if (delay < 0)
			delay = 0;
		tv.tv_sec = delay;
	}
	selret = select(FD_SETSIZE, readfds, NULL, NULL, &tv);

	if (delayed) {
		time_t now = time(NULL);
		struct delayed *d = delayed;

		if (d->last_attempt + RETRY_SEC <= now) {
			delayed = d->next;
			d->next = NULL;
			nfsd_retry_fh(d);
		}
	}

	nl_retry_expkey();
	nl_retry_export();

	switch (selret) {
	case -1:
		if (errno == EINTR || errno == ECONNREFUSED
		    || errno == ENETUNREACH || errno == EHOSTUNREACH)
			return 0;
		return -1;

	default:
		if (cache_sigfd >= 0 && FD_ISSET(cache_sigfd, readfds)) {
			cache_read_signals();
			FD_CLR(cache_sigfd, readfds);
			selret--;
		}
		selret -= cache_process_req(readfds);
		selret -= v4clients_process(readfds);
		if (selret < 0)
			selret = 0;
	}
	return selret;
}

/*
 * Give IP->domain and domain+path->options to kernel
 * % echo nfsd $IP  $[now+DEFAULT_TTL] $domain > /proc/net/rpc/auth.unix.ip/channel
 * % echo $domain $path $[now+DEFAULT_TTL] $options $anonuid $anongid $fsid > /proc/net/rpc/nfsd.export/channel
 */

/*
 * Push one positive svc_export entry over netlink.  The kernel takes an entry
 * it did not ask for, so a MOUNT can prime the cache without /proc.
 *
 * Returns 0, or -1 if the kernel refused the entry or never saw it.
 */
static int nl_cache_export(char *domain, char *path, struct exportent *exp)
{
	struct export_attrs ea;
	struct nl_msg *msg;
	int ret;

	if (export_attrs_build(&ea, path, exp) < 0)
		return -1;

	msg = cache_nl_new_msg(nfsd_nl_family,
			       NFSD_CMD_SVC_EXPORT_SET_REQS, 0);
	if (!msg)
		return -1;

	if (nfsd_nl_add_export(msg, domain, path, exp, &ea, 0) < 0) {
		nlmsg_free(msg);
		return -1;
	}

	ret = cache_nl_set_reqs(nfsd_nl_cmd_sock, msg, NULL);
	nlmsg_free(msg);
	if (ret < 0)
		return -1;

	xlog(D_AUTH, "granted access to %s for %s",
	     path, *domain == '$' ? domain+1 : domain);
	return 0;
}

/* @f is the nfsd.export channel, or -1 when netlink is in use */
static int export_to_kernel(int f, char *buf, int buflen, char *domain,
			    char *path, struct exportent *exp)
{
	if (f < 0)
		return nl_cache_export(domain, path, exp);
	return dump_to_cache(f, buf, buflen, domain, path, exp, 0);
}

static int cache_export_ent(char *buf, int buflen, char *domain, struct exportent *exp, char *path)
{
	int f = -1, err;

	if (!nfsd_nl_cmd_sock) {
		f = open("/proc/net/rpc/nfsd.export/channel", O_WRONLY);
		if (f < 0)
			return -1;
	}

	err = export_to_kernel(f, buf, buflen, domain, exp->e_path, exp);
	if (err) {
		xlog(L_WARNING,
		     "Cannot export %s, possibly unsupported filesystem or"
		     " fsid= required", exp->e_path);
	}

	while (err == 0 && (exp->e_flags & NFSEXP_CROSSMOUNT) && path) {
		/* really an 'if', but we can break out of
		 * a 'while' more easily */
		/* Look along 'path' for other filesystems
		 * and export them with the same options
		 */
		struct stat stb;
		size_t l = strlen(exp->e_path);
		dev_t dev;

		if (strlen(path) <= l || path[l] != '/' ||
		    strncmp(exp->e_path, path, l) != 0)
			break;
		if (nfsd_path_stat(exp->e_path, &stb) != 0)
			break;
		dev = stb.st_dev;
		while(path[l] == '/') {
			char c;
			/* errors for submount should fail whole filesystem */
			int err2;

			l++;
			while (path[l] != '/' && path[l])
				l++;
			c = path[l];
			path[l] = 0;
			err2 = nfsd_path_lstat(path, &stb);
			path[l] = c;
			if (err2 < 0)
				break;
			if (stb.st_dev == dev)
				continue;
			dev = stb.st_dev;
			path[l] = 0;
			export_to_kernel(f, buf, buflen, domain, path, exp);
			path[l] = c;
		}
		break;
	}

	if (f >= 0)
		close(f);
	return err;
}

/*
 * Push the IP address -> domain mapping for a MOUNT over netlink.
 *
 * Returns 0, or -1 if the kernel refused the entry or never saw it.
 */
static int nl_cache_ip_map(char *addr, char *domain, int ttl)
{
	struct nl_msg *msg;
	int ret;

	msg = cache_nl_new_msg(sunrpc_nl_family,
			       SUNRPC_CMD_IP_MAP_SET_REQS, 0);
	if (!msg)
		return -1;

	if (nl_add_ip_map(msg, "nfsd", addr, domain, ttl) < 0) {
		nlmsg_free(msg);
		return -1;
	}

	ret = cache_nl_set_reqs(sunrpc_nl_cmd_sock, msg, NULL);
	nlmsg_free(msg);
	return ret < 0 ? -1 : 0;
}

/**
 * cache_export - Inform kernel of a new nfs_export
 * @exp: target nfs_export
 * @path: NUL-terminated C string containing export path
 */
int cache_export(nfs_export *exp, char *path)
{
	char ip[INET6_ADDRSTRLEN];
	char buf[RPC_CHAN_BUF_SIZE], *bp;
	char *domain = exp->m_client->m_hostname;
	char *addr;
	int blen, f;

	addr = host_ntop(get_addrlist(exp->m_client, 0), ip, sizeof(ip));

	if (sunrpc_nl_cmd_sock) {
		if (nl_cache_ip_map(addr, domain, exp->m_export.e_ttl) < 0)
			return -1;
		return cache_export_ent(buf, sizeof(buf), domain,
					&exp->m_export, path);
	}

	f = open("/proc/net/rpc/auth.unix.ip/channel", O_WRONLY);
	if (f < 0)
		return -1;

	bp = buf, blen = sizeof(buf);
	qword_add(&bp, &blen, "nfsd");
	qword_add(&bp, &blen, addr);
	qword_adduint(&bp, &blen, time(0) + exp->m_export.e_ttl);
	qword_add(&bp, &blen, domain);
	qword_addeol(&bp, &blen);
	if (blen <= 0 || cache_write(f, buf, bp - buf) != bp - buf) blen = -1;
	close(f);
	if (blen < 0) return -1;

	return cache_export_ent(buf, sizeof(buf), domain, &exp->m_export, path);
}

struct filehandle_get_data {
	struct nfs_fh_len	*fh;
	int			got_reply;
	int			kern_err;
	int			done;
};

static int filehandle_get_valid_cb(struct nl_msg *msg, void *arg)
{
	struct filehandle_get_data *data = arg;
	struct genlmsghdr *gnlh = nlmsg_data(nlmsg_hdr(msg));
	struct nlattr *tb[NFSD_A_FILEHANDLE_MAX + 1];
	int len;

	if (nla_parse(tb, NFSD_A_FILEHANDLE_MAX,
		      genlmsg_attrdata(gnlh, 0),
		      genlmsg_attrlen(gnlh, 0), NULL) < 0 ||
	    !tb[NFSD_A_FILEHANDLE_HANDLE]) {
		data->kern_err = -EBADMSG;
		return NL_SKIP;
	}

	len = nla_len(tb[NFSD_A_FILEHANDLE_HANDLE]);
	if (len <= 0 || len > NFS3_FHSIZE) {
		data->kern_err = -EBADMSG;
		return NL_SKIP;
	}

	memset(data->fh->fh_handle, 0, sizeof(data->fh->fh_handle));
	memcpy(data->fh->fh_handle,
	       nla_data(tb[NFSD_A_FILEHANDLE_HANDLE]), len);
	data->fh->fh_size = len;
	data->got_reply = 1;
	return NL_SKIP;
}

static int filehandle_get_ack_cb(struct nl_msg *UNUSED(msg), void *arg)
{
	struct filehandle_get_data *data = arg;

	data->done = 1;
	return NL_STOP;
}

static int filehandle_get_error_cb(struct sockaddr_nl *UNUSED(nla),
				   struct nlmsgerr *nlerr, void *arg)
{
	struct filehandle_get_data *data = arg;

	data->kern_err = nlerr->error;
	data->done = 1;
	return NL_STOP;
}

/*
 * Fetch an export's root filehandle over netlink.
 *
 * Returns 0 with @fh filled in, -EOPNOTSUPP when the running kernel
 * does not implement FILEHANDLE_GET, or another negative errno.
 */
static int nl_cache_filehandle(char *domain, char *path, int len,
			       struct nfs_fh_len *fh)
{
	struct filehandle_get_data data = { .fh = fh };
	struct nl_msg *msg;
	struct nl_cb *cb;
	int ret;

	msg = cache_nl_new_msg(nfsd_nl_family, NFSD_CMD_FILEHANDLE_GET, 0);
	if (!msg)
		return -ENOMEM;

	if (nla_put_string(msg, NFSD_A_FILEHANDLE_DOMAIN, domain) < 0 ||
	    nla_put_string(msg, NFSD_A_FILEHANDLE_PATH, path) < 0 ||
	    nla_put_u32(msg, NFSD_A_FILEHANDLE_MAXSIZE, len) < 0) {
		nlmsg_free(msg);
		return -ENOMEM;
	}

	cb = nl_cb_alloc(NL_CB_DEFAULT);
	if (!cb) {
		nlmsg_free(msg);
		return -ENOMEM;
	}

	nl_cb_set(cb, NL_CB_VALID, NL_CB_CUSTOM, filehandle_get_valid_cb, &data);
	nl_cb_set(cb, NL_CB_ACK, NL_CB_CUSTOM, filehandle_get_ack_cb, &data);
	nl_cb_err(cb, NL_CB_CUSTOM, filehandle_get_error_cb, &data);

	ret = nl_send_auto(nfsd_nl_cmd_sock, msg);
	nlmsg_free(msg);
	if (ret < 0) {
		nl_cb_put(cb);
		return ret;
	}

	while (!data.done) {
		ret = nl_recvmsgs(nfsd_nl_cmd_sock, cb);
		if (ret < 0)
			break;
	}
	nl_cb_put(cb);

	if (data.kern_err)
		return data.kern_err;
	if (!data.got_reply)
		return ret < 0 ? ret : -EIO;
	return 0;
}

/*
 * Fetch an export's root filehandle via /proc, for kernels that predate
 * FILEHANDLE_GET.
 *
 * {
 *   echo $domain $path $length
 *   read filehandle <&0
 * } <> /proc/fs/nfsd/filehandle
 */
static int proc_cache_filehandle(nfs_export *exp, int len, char *p,
				 struct nfs_fh_len *fh)
{
	char buf[RPC_CHAN_BUF_SIZE], *bp;
	int blen, f;

	f = open("/proc/fs/nfsd/filehandle", O_RDWR);
	if (f < 0) {
		f = open("/proc/fs/nfs/filehandle", O_RDWR);
		if (f < 0) return -1;
	}

	bp = buf, blen = sizeof(buf);
	qword_add(&bp, &blen, exp->m_client->m_hostname);
	qword_add(&bp, &blen, p);
	qword_addint(&bp, &blen, len);
	qword_addeol(&bp, &blen);
	if (blen <= 0 || cache_write(f, buf, bp - buf) != bp - buf) {
		close(f);
		return -1;
	}
	bp = buf;
	blen = cache_read(f, buf, sizeof(buf));
	close(f);

	if (blen <= 0 || buf[blen-1] != '\n')
		return -1;
	buf[blen-1] = 0;

	memset(fh->fh_handle, 0, sizeof(fh->fh_handle));
	fh->fh_size = qword_get(&bp, (char *)fh->fh_handle, NFS3_FHSIZE);
	return 0;
}

/**
 * cache_get_filehandle - given an nfs_export, get its root filehandle
 * @exp: target nfs_export
 * @len: length of requested file handle
 * @p: NUL-terminated C string containing export path
 *
 * Returns pointer to NFS file handle of root directory of export
 *
 * The handle is fetched over netlink whenever the command socket is up
 * and the kernel implements FILEHANDLE_GET, and via /proc otherwise.
 */
struct nfs_fh_len *
cache_get_filehandle(nfs_export *exp, int len, char *p)
{
	static struct nfs_fh_len fh;
	int err;

	if (nfsd_nl_cmd_sock) {
		err = nl_cache_filehandle(exp->m_client->m_hostname, p,
					  len, &fh);
		if (!err)
			return &fh;
		if (err != -EOPNOTSUPP)
			return NULL;
	}

	if (proc_cache_filehandle(exp, len, p, &fh) < 0)
		return NULL;
	return &fh;
}

/* Wait for all worker child processes to exit and reap them */
void
cache_wait_for_workers(char *prog)
{
	int status;
	pid_t pid;

	for (;;) {

		pid = waitpid(0, &status, 0);

		if (pid < 0) {
			if (errno == ECHILD)
				return; /* no more children */
			if (errno == EINTR)
				continue; /* cache_parent_signal() */
			xlog(L_FATAL, "%s: can't wait: %s\n", prog,
					strerror(errno));
		}

		/* Note: because we SIG_IGN'd SIGCHLD earlier, this
		 * does not happen on 2.6 kernels, and waitpid() blocks
		 * until all the children are dead then returns with
		 * -ECHILD.  But, we don't need to do anything on the
		 * death of individual workers, so we don't care. */
		xlog(L_NOTICE, "%s: reaped child %d, status %d\n",
		     prog, (int)pid, status);
	}
}

/*
 * Replace a command socket inherited across fork().  Returns @old if a new one
 * cannot be had; sharing it is worse than having one, but not by as much as
 * having none.
 */
static struct nl_sock *nl_cmd_sock_reopen(struct nl_sock *old)
{
	struct nl_sock *sock;

	if (!old)
		return NULL;

	sock = nl_sock_setup();
	if (!sock) {
		xlog(L_WARNING, "%s: cannot reopen netlink command socket,"
		     " sharing the inherited one", __func__);
		return old;
	}

	nl_socket_free(old);
	return sock;
}

/*
 * SIGINT/SIGTERM handler for the parent of the workers.  Only
 * async-signal-safe calls here: the workers die of the SIGTERM,
 * cache_wait_for_workers() returns, and the caller cleans up.
 */
static void cache_parent_signal(int sig)
{
	if (!stop_signal) {
		stop_signal = sig;
		/* play Kronos and eat our children */
		kill(0, SIGTERM);
	}
}

/* Fork num_threads worker children and wait for them */
int
cache_fork_workers(char *prog, int num_threads)
{
	struct sigaction sa;
	sigset_t mask;
	int i;
	pid_t pid;

	if (num_threads <= 1)
		return 1;

	xlog(L_NOTICE, "%s: starting %d threads\n", prog, num_threads);

	for (i = 0 ; i < num_threads ; i++) {
		pid = fork();
		if (pid < 0) {
			xlog(L_FATAL, "%s: cannot fork: %s\n", prog,
					strerror(errno));
		}
		if (pid == 0) {
			/* worker child */

			/*
			 * A command socket carries a reply back to the process
			 * that sent the request, so it cannot be shared.  Every
			 * worker inherits the same fd and the same copied
			 * sequence counters, and two of them mid-round-trip
			 * will take each other's ack.
			 */
			nfsd_nl_cmd_sock = nl_cmd_sock_reopen(nfsd_nl_cmd_sock);
			sunrpc_nl_cmd_sock =
				nl_cmd_sock_reopen(sunrpc_nl_cmd_sock);

			/*
			 * cache_open() drains the netlink downcalls before we
			 * get here, so anything it deferred is now on the retry
			 * queues of every worker.  Let the first worker own
			 * those, or they get answered once per worker.
			 */
			if (i > 0) {
				delayed_export_flush();
				delayed_expkey_flush();
			}

			/* Re-enable the default action on SIGTERM et al
			 * so that workers die naturally when sent them.
			 * Only the parent unregisters with pmap and
			 * hence needs to do special SIGTERM handling. */
			sa.sa_handler = SIG_DFL;
			sa.sa_flags = 0;
			sigemptyset(&sa.sa_mask);
			sigaction(SIGHUP, &sa, NULL);
			sigaction(SIGINT, &sa, NULL);
			sigaction(SIGTERM, &sa, NULL);

			if (cache_sigfd >= 0) {
				close(cache_sigfd);
				cache_sigfd = -1;
			}
			cache_signal_mask(&mask);
			sigprocmask(SIG_UNBLOCK, &mask, NULL);

			/* fall into my_svc_run in caller */
			return 1;
		}
	}

	/* in parent */
	if (cache_sigfd >= 0) {
		close(cache_sigfd);
		cache_sigfd = -1;
	}
	sa.sa_handler = cache_parent_signal;
	sa.sa_flags = 0;
	sigemptyset(&sa.sa_mask);
	sigaction(SIGINT, &sa, NULL);
	sigaction(SIGTERM, &sa, NULL);
	sa.sa_handler = SIG_IGN;
	sigaction(SIGHUP, &sa, NULL);
	cache_signal_mask(&mask);
	sigprocmask(SIG_UNBLOCK, &mask, NULL);

	cache_wait_for_workers(prog);
	if (stop_signal)
		xlog(L_NOTICE, "%s: caught signal %d, workers stopped",
		     prog, stop_signal);
	return 0;
}
