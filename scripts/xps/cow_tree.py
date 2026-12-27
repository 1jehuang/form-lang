"""Linux side of a two-way private directory and symbolic link exchange."""
from hashlib import sha256
import re

if __package__:
    from . import cow_linux, cow_media
else:
    import cow_linux, cow_media


# Only inside the installed Linux *guest*. Move the original inode into a
# newer parent so a parser relying on inode order as traversal order fails.
_CREATE = br'''test "$(cat /sys/class/block/vda/size)" = 262144
btrfs check --readonly /dev/vda
mount -n -t btrfs -o rw,nosuid,nodev,noexec,noatime,nodiscard,space_cache=v2 /dev/vda /mnt
umask 022
test -f /mnt/marker
test ! -L /mnt/marker
mkdir /mnt/profile /mnt/run
mkdir /mnt/profile/cache /mnt/run/empty
mv /mnt/marker /mnt/profile/cache/value
ln -s cache/value /mnt/profile/current
sha256sum /mnt/profile/cache/value > /mnt/profile/answer
printf 'sibling\n' > /mnt/run/value
'''
_CHOWN = br'''chown 1000:100 /mnt/profile
chown 0:81 /mnt/profile/cache
chown 70000:80000 /mnt/profile/cache/value
chown -h 1001:1002 /mnt/profile/current
'''
_FINISH = br'''umount -n /mnt
printf 'BTRFS EDITED\n'
'''

_POPULATE = _CREATE + _FINISH
_OWNERS = {
    b'profile': b'1000 100',
    b'profile/cache': b'0 81',
    b'profile/cache/value': b'70000 80000',
    b'profile/current': b'1001 1002',
}

_REASSIGNED = {
    b'profile': b'1000 166',
    b'profile/cache': b'0 81',
    b'profile/cache/value': b'70001 80001',
    b'profile/current': b'1002 1003',
    b'run/session': b'1234 90',
    b'run/session/value': b'65537 65539',
}

# No dereferencing symlinks in the inventory. Check dotfiles too, reject
# special files and bound recursion even when the expected tree is missing.
_LIST = br'''btrfs check --readonly /dev/vda
printf 'BTRFS CHECK OK\n'
mount -n -t btrfs -o ro,nosuid,nodev,noexec,nodiscard /dev/vda /mnt
list_tree() {
    test "$2" -le 3
    for f in "$1"/* "$1"/.[!.]* "$1"/..?*; do
        if test -L "$f"; then
            stat -c '%n %f %u %g %h %s' "$f"
            printf '%s -> ' "$f"
            readlink "$f"
        elif test -d "$f"; then
            stat -c '%n %f %u %g %h' "$f"
            list_tree "$f" "$(( $2 + 1 ))"
        elif test -e "$f"; then
            test -f "$f"
            stat -c '%n %f %u %g %h %s' "$f"
            sha256sum "$f"
        fi
    done
}
printf 'BTRFS FILES\n'
list_tree /mnt 0
printf 'BTRFS END\n'
umount -n /mnt
printf 'FORM CONTROL DONE\n'
while :; do sleep 30; done
'''


def answer(token):
    if type(token) is not bytes or not re.fullmatch(rb'[a-f0-9]{32}\n', token):
        raise ValueError('expected a fresh marker')
    return sha256(token).hexdigest().encode('ascii') + b'  /mnt/profile/cache/value\n'


def _rows(content, *, initial, owned=False, reassigned=False, exchanged=False,
          swapped=False, sibling=b'sibling\n'):
    """Complete expected depth-first LC_ALL=C inventory. No guest-provided paths."""
    if reassigned and (initial or owned):
        raise ValueError('reassigned inventory requires a distinct final tree')
    owners = _REASSIGNED if reassigned else (_OWNERS if owned else {})
    child = b'new child\n'
    if swapped:
        if not reassigned or exchanged:
            raise ValueError('directory swap requires reassigned owners and restored leaves')
        # The two exchanges cancel for the values, but not their parents or latest.
        owners = owners.copy()
        left, right = b'profile/cache', b'run/session'
        owners[left], owners[right] = owners[right], owners[left]
    if exchanged:
        if not reassigned:
            raise ValueError('exchange requires reassigned owners')
        owners = owners.copy()
        left, right = b'profile/cache/value', b'run/session/value'
        owners[left], owners[right] = owners[right], owners[left]
        content, child = child, content
    rows = []

    def owner(path):
        return owners.get(path, b'0 0')

    def directory(path):
        rows.append(b'/mnt/' + path + b' 41ed ' + owner(path) + b' 1')

    def payload(path, data, link=False):
        name = b'/mnt/' + path
        mode = b' a1ff ' if link else b' 81a4 '
        meta = mode + owner(path) + b' 1 '
        rows.append(name + meta + str(len(data)).encode('ascii'))
        rows.append(name + b' -> ' + data if link else
                    sha256(data).hexdigest().encode('ascii') + b'  ' + name)

    directory(b'profile')
    if initial:
        payload(b'profile/answer', answer(content))
    payload_path = b'profile/cache/value'
    directory(b'profile/cache')
    if swapped:
        payload(b'profile/cache/latest', b'../../profile/current', link=True)
    payload(payload_path, content)
    payload(b'profile/current', b'cache/value', link=True)
    directory(b'run')
    if initial:
        directory(b'run/empty')
    else:
        directory(b'run/session')
        if not swapped:
            payload(b'run/session/latest', b'../../profile/current', link=True)
        payload(b'run/session/value', child)
    payload(b'run/value', sibling)
    return rows


def populate(work, token):
    """Linux creates the directory graph and computes a disk-only answer."""
    return _populate(work, token, owned=False)


def populate_owned(work, token):
    return _populate(work, token, owned=True)


def _populate(work, token, *, owned):
    reply = answer(token)
    data = cow_linux.initial(work, token)
    if reply in data:
        raise ValueError('unexpected initial answer')
    tools = ('/usr/bin/cat', '/usr/bin/mkdir', '/usr/bin/ln', '/usr/bin/mv', '/usr/bin/readlink')
    script = _POPULATE
    if owned:
        tools += ('/usr/bin/chown',)
        script = _CREATE + _CHOWN + _FINISH
    archive = cow_linux._control(cow_linux._START + script + _LIST, tools)
    if token in archive or reply in archive:
        raise ValueError('unexpected tree challenge in Linux archive')
    expected = _rows(token, initial=True, owned=owned)
    return cow_linux._check_image(work, data, archive, expected, exchange=True)


def verify(work, data, update):
    """Only a read-only Linux guest inspects the Form-written result."""
    return _verify(work, data, update, owned=False)


def verify_owned(work, data, update):
    return _verify(work, data, update, owned=True)


def verify_reassigned(work, data, update):
    """Check the final numeric owners and regular extent through Linux."""
    _verify_extent(work, data, update, exchanged=False)


def verify_exchanged(work, data, update):
    """Check both regular files after exchanging their names across directories."""
    _verify_extent(work, data, update, exchanged=True)


def verify_swapped(work, data, update):
    """Check the directory exchange following the cross-directory leaf exchange."""
    _verify_extent(work, data, update, exchanged=False, swapped=True)


def _verify_extent(work, data, update, *, exchanged, swapped=False):
    if type(update) is not bytes or len(update) != 2097152:
        raise ValueError('expected a 2 MiB extent update')
    archive = cow_linux._control(cow_linux._START + _LIST, ('/usr/bin/readlink',))
    if update in archive:
        raise ValueError('unexpected update in Linux archive')
    expected = _rows(update, initial=False, reassigned=True, exchanged=exchanged, swapped=swapped)
    cow_linux._check_image(work, data, archive, expected, data_bytes=2097152)


def _verify(work, data, update, *, owned):
    if type(update) is not bytes or len(update) != 2048:
        raise ValueError('expected an inline update')
    cow_media.inspect(data)
    archive = cow_linux._control(cow_linux._START + _LIST, ('/usr/bin/readlink',))
    if update in archive:
        raise ValueError('unexpected update in Linux archive')
    cow_linux._check_image(work, data, archive, _rows(update, initial=False, owned=owned))


_REWRITE = br'''test "$(cat /sys/class/block/vda/size)" = 262144
btrfs check --readonly /dev/vda
mount -n -t btrfs -o rw,nosuid,nodev,noexec,noatime,nodiscard,space_cache=v2 /dev/vda /mnt
test -L /mnt/profile/current
test -L /mnt/run/session/latest
cat /mnt/profile/current > /tmp/source
cat /tmp/source /mnt/run/value /tmp/source > /mnt/run/session/latest
umount -n /mnt
printf 'BTRFS EDITED\n'
'''


def rewrite(work, data, payload, sibling):
    """Linux grows a regular extent on a fresh copy without receiving its contents."""
    if (type(data) is not bytes or len(data) != cow_media.SIZE
            or type(payload) is not bytes or len(payload) != 8251
            or type(sibling) is not bytes or len(sibling) != 73):
        raise ValueError('wrong extent challenge')
    reply = payload + sibling + payload
    if reply in data:
        raise ValueError('invalid Linux result challenge')
    tools = ('/usr/bin/cat', '/usr/bin/readlink')
    archive = cow_linux._control(cow_linux._START + _REWRITE + _LIST, tools)
    if any(body in archive for body in (payload, sibling, reply)):
        raise ValueError('unexpected extent in Linux reader')
    expected = _rows(reply, initial=False, sibling=sibling)
    return cow_linux._check_image(work, data, archive, expected, exchange=True,
                                  prior_bytes=12288, data_bytes=20480), reply


def verify_renamed(work, data, marker):
    """Check the twelve entries after Form commits the boundary renames."""
    if type(marker) is not bytes or not re.fullmatch(rb"[a-f0-9]{32}\n", marker):
        raise ValueError("expected a fresh marker")
    cow_media.inspect(data)
    guard = b'    test "$2" -le 3\n'
    if _LIST.count(guard) != 1:
        raise ValueError("unexpected inventory depth guard")
    listing = _LIST.replace(guard, b'    test "$2" -le 8\n')
    archive = cow_linux._control(cow_linux._START + listing, ("/usr/bin/readlink",))
    if marker in archive:
        raise ValueError("unexpected marker in Linux archive")

    expected = []
    prefix = b"/mnt/"
    for _ in range(7):
        directory = prefix + b"a" * 255
        expected.append(directory + b" 41c0 0 0 1")
        prefix = directory + b"/"
    for parent, body in ((prefix + b"dst", b"T"), (prefix + b"fff", b"F")):
        leaf = parent + b"/" + b"r" * 251
        expected.append(parent + b" 41c0 0 0 1")
        expected.append(leaf + b" 8180 0 0 1 1")
        expected.append(sha256(body).hexdigest().encode("ascii") + b"  " + leaf)
    expected.append(b"/mnt/marker 81a4 0 0 1 33")
    expected.append(sha256(marker).hexdigest().encode("ascii") + b"  /mnt/marker")
    cow_linux._check_image(work, data, archive, expected)
