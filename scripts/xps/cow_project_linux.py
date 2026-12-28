"""Independent read-only Linux witness for a private Form project image."""
from hashlib import sha1, sha256
import re

if __package__:
    from . import cow_linux
else:
    import cow_linux


_PROBE = cow_linux._START + br'''export HOME=/mnt/project GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null
export GIT_OPTIONAL_LOCKS=0 GIT_NO_REPLACE_OBJECTS=1 GIT_ALLOW_PROTOCOL=''
btrfs check --readonly /dev/vda
printf 'BTRFS CHECK OK\n'
mount -n -t btrfs -o ro,nosuid,nodev,noexec,nodiscard /dev/vda /mnt
printf 'BTRFS FILES\n'
for d in /mnt /mnt/project; do
    test ! -L "$d"
    test -d "$d"
    for f in "$d"/* "$d"/.[!.]* "$d"/..?*; do
        test ! -L "$f"
        if test -e "$f"; then
            case "$f" in
                /mnt/marker|/mnt/project|/mnt/project/.git|/mnt/project/note|/mnt/project/dataset) ;;
                *) exit 1 ;;
            esac
        fi
    done
done
for f in /mnt/marker /mnt/project/dataset /mnt/project/note; do
    test -f "$f"
    stat -c '%n %s %a %u %g' "$f"
    sha256sum "$f"
done
cd /mnt/project
test -d .git
for f in .git/HEAD .git/config .git/index; do
    test ! -L "$f"
    test -f "$f"
done
g() {
    /usr/bin/git --no-pager -c core.hooksPath=/dev/null -c core.fsmonitor=false -c credential.helper= "$@"
}
g remote
g fsck --no-progress
g status --porcelain=v1 --untracked-files=all
printf 'BTRFS GIT '
g symbolic-ref HEAD
printf 'BTRFS GIT '
g show-ref
printf 'BTRFS GIT '
g rev-list --parents HEAD
printf 'BTRFS GIT '
g log -1 --format=%s HEAD
git_rows() {
    while IFS= read -r row; do printf 'BTRFS GIT %s\n' "$row"; done
}
tree=$(g ls-tree HEAD)
index=$(g ls-files --stage)
printf '%s\n' "$tree" | git_rows
printf '%s\n' "$index" | git_rows
printf '/mnt/project/note committed '
g cat-file blob HEAD:note
cd /
''' + cow_linux._UNMOUNT


def dataset(token):
    return bytes((3 << 20) - 33) + token


def verify(work, image, marker, token, head):
    if type(image) is not bytes or len(image) != cow_linux.cow_media.SIZE:
        raise ValueError('expected a private COW image')
    if (any(type(s) is not bytes or not re.fullmatch(rb'[a-f0-9]{32}\n', s)
            for s in (marker, token)) or type(head) is not bytes
            or not re.fullmatch(rb'[a-f0-9]{40}', head)):
        raise ValueError('invalid project challenge')
    blob = sha1(b'blob 33\0' + token).hexdigest().encode('ascii')
    content = dataset(token)
    sample = sha1(b'blob 3145728\0' + content).hexdigest().encode('ascii')
    digest = sha256(content).hexdigest().encode('ascii')
    run = cow_linux.cow_sectors.sectors(image)
    if sum(size == len(content) for _, _, _, size in run) != 1:
        raise ValueError('missing or duplicate project dataset extent')
    allocated = sum(length for _, length, _, _ in run)
    expected = cow_linux._expected({'marker': marker}) + [
        b'/mnt/project/dataset 3145728 644 0 0', digest + b'  /mnt/project/dataset',
        b'/mnt/project/note 33 644 0 0',
        sha256(token).hexdigest().encode('ascii') + b'  /mnt/project/note',
        b'BTRFS GIT refs/heads/main', b'BTRFS GIT ' + head + b' refs/heads/main',
        b'BTRFS GIT ' + head, b'BTRFS GIT checkpoint',
        b'BTRFS GIT 100644 blob ' + sample + b'\tdataset',
        b'BTRFS GIT 100644 blob ' + blob + b'\tnote',
        b'BTRFS GIT 100644 ' + sample + b' 0\tdataset',
        b'BTRFS GIT 100644 ' + blob + b' 0\tnote',
        b'/mnt/project/note committed ' + token[:-1],
    ]
    archive = cow_linux._control(_PROBE, ('/usr/bin/git',))
    if any(answer in archive for answer in (marker[:-1], token[:-1], head, blob, sample, digest)):
        raise ValueError('Linux archive contains project answers')
    cow_linux._check_image(work, image, archive, expected, exchange=False, data_bytes=allocated)
