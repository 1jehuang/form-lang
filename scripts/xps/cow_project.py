"""An offline Git worktree in a guest home, saved across two direct system boots."""
from hashlib import sha256
from pathlib import Path
import re
import secrets
import tempfile

if __package__:
    from . import arch_userspace, compare, cow_linux, cow_media, cow_project_linux, root_media
    from . import persist_service, test_persist_media as vm
else:
    import arch_userspace, compare, cow_linux, cow_media, cow_project_linux, root_media
    import persist_service, test_persist_media as vm


# The home alias is created *inside each guest*. Neither it nor the Git
# worktree is staged by the host, and the read-only root needs no symlinks
# beyond its usual fixed set. A fresh, private /home is supplied at boot.
_ENV = br'''#!/bin/sh
set -eu
umask 022
export PATH=/usr/bin LC_ALL=C HOME=/home/guest
export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_OPTIONAL_LOCKS=0
export GIT_TERMINAL_PROMPT=0 GIT_NO_REPLACE_OBJECTS=1 GIT_ALLOW_PROTOCOL=''
export GIT_AUTHOR_NAME=Builder GIT_AUTHOR_EMAIL=offline@example.invalid
export GIT_COMMITTER_NAME=Builder GIT_COMMITTER_EMAIL=offline@example.invalid
g() {
    /usr/bin/git --no-pager -c core.hooksPath=/dev/null -c core.fsmonitor=false \
        -c credential.helper= -c maintenance.auto=false -c gc.auto=0 "$@"
}
test -d /persist
test ! -e "$HOME"
test ! -L "$HOME"
ln -s /persist/project "$HOME"
'''
_WRITE = br'''test ! -e /persist/project
test ! -L /persist/project
mkdir /persist/project
cd "$HOME"
g init -q --template= --initial-branch=main
cat /etc/form-note > note
# Keep a compressible Git object alongside its actual, uncompressed 3 MiB
# worktree file. Use a fresh challenge in the final 33 bytes, not a hole.
head -c 3145695 /dev/zero > dataset
cat note >> dataset
g add note dataset
g commit -q -m checkpoint
sync note
'''
_READ = br'''test ! -e /etc/form-note
test ! -L /etc/form-note
cd "$HOME"
'''
_REPORT = br'''test -f note
test ! -L note
test -f dataset
test ! -L dataset
branch=$(g symbolic-ref HEAD)
test "$branch" = refs/heads/main
status=$(g status --porcelain=v1 --untracked-files=all)
test -z "$status"
head=$(g rev-parse --verify HEAD)
subject=$(g log -1 --format=%s HEAD)
test "$subject" = checkpoint
payload=$(g cat-file blob HEAD:note)
checksum=$(sha256sum note)
worktree=$(sha256sum dataset)
committed=$(g cat-file blob HEAD:dataset | sha256sum)
printf '\nFORM PROJECT %s %s %s %s %s %s\n' "$1" "$head" "$payload" "$checksum" "$worktree" "$committed"
'''


def _root(files, challenge, value):
    tree = compare.system_tree(files, challenge)
    if any(p == prefix or p.startswith(prefix + '/') for p in tree
           for prefix in ('/home', '/persist', '/etc/form-project.sh', '/etc/form-note')):
        raise ValueError('project fixture path collision')
    entry = '/etc/form-control.sh'
    stamp = persist_service._STAMP
    script = tree.get(entry)
    if (type(script) is not bytes or script.count(stamp) != 1 or b'\n' + stamp not in script
            or b'FORM PROJECT' in script):
        raise ValueError('unexpected project service')
    tree['/home'] = None
    writing = value is not None
    if writing:
        if type(value) is not bytes or not re.fullmatch(rb'[0-9a-f]{32}\n', value):
            raise ValueError('invalid project token')
        tree['/etc/form-note'] = value
    tree['/etc/form-project.sh'] = _ENV + (_WRITE if writing else _READ) + _REPORT
    phase = b'SAVED' if writing else b'REOPENED'
    # The normal service must also complete. A failed command has a distinct
    # receipt, never a missing console line which could be mistaken for success.
    run = (b'/bin/sh /etc/form-project.sh ' + phase + b' > /dev/console 2>&1 || '
           b"printf '\\nFORM PROJECT FAILED\\n' > /dev/console\n")
    tree[entry] = script.replace(stamp, run + stamp)
    return tree


def _receipt(output, value, prior):
    if (type(output) is not bytes or type(value) is not bytes or
            not re.fullmatch(rb'[0-9a-f]{32}\n', value) or
            prior is not None and (type(prior) is not bytes or not re.fullmatch(rb'[0-9a-f]{40}', prior))):
        raise ValueError('invalid project receipt input')
    clean = re.sub(rb'\x1b\[[0-?]*[ -/]*[@-~]', b'', output).replace(b'\r', b'')
    phase = b'SAVED' if prior is None else b'REOPENED'
    dataset = sha256(cow_project_linux.dataset(value)).hexdigest().encode('ascii')
    match = re.search(rb'(?m)^FORM PROJECT ' + phase + rb' ([0-9a-f]{40}) ' + value[:-1]
                      + b' ' + sha256(value).hexdigest().encode('ascii') + b'  note '
                      + dataset + b'  dataset ' + dataset + rb'  -\r?$', output)
    if (not match or match[1] == b'0' * 40 or prior is not None and prior != match[1]
            or clean.count(b'FORM PROJECT') != 1
            or not 0 <= clean.find(b'Reached target Form control target.') < clean.find(b'FORM PROJECT')
            < clean.find(b'FORM LIVE') < clean.find(b'FORM CONTROL DONE')):
        raise ValueError('missing, wrong or out-of-order project result')
    return match[1]


def _session(work, loader, flat, files, image, value, prior=None):
    challenge = secrets.token_hex(16)
    tree = _root(files, challenge, value if prior is None else None)
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        d = Path(tmp)
        root = root_media.prepare_system(d, tree).by_uuid()
        digest = sha256(cow_project_linux.dataset(value)).hexdigest().encode('ascii')
        if ((value[:-1] in root.archive) != (prior is None) or digest in root.archive or
                prior is not None and prior in root.archive):
            raise ValueError('unexpected project answer on the system disk')
        result, after = vm._boot(d, loader, flat, None, image, tree=root)
        out, err, log = result
        if log != vm._BANNER:
            raise ValueError('unexpected project kernel log')
        compare.live_service(out + err, challenge, fsid=root.selector)
        head = _receipt(out + err, value, prior)
        if prior is not None and image != after:
            raise ValueError('cold Git inspection changed the test volume')
        return after, head


def exercise(work, loader, flat):
    tools = arch_userspace._files(('/usr/bin/git', '/usr/bin/mkdir', '/usr/bin/ln',
                                  '/usr/bin/head', '/usr/bin/sha256sum'))
    files = compare.init_files({**arch_userspace.files(), **tools})
    marker, value = (secrets.token_hex(16).encode('ascii') + b'\n' for _ in range(2))
    initial = cow_linux.initial(work, marker)
    if value[:-1] in initial:
        raise ValueError('prefilled project volume')
    saved, head = _session(work, loader, flat, files, initial, value)
    state = cow_media.inspect(saved)
    start = cow_media.inspect(initial)
    if state.fsid != start.fsid or state.generation <= start.generation:
        raise ValueError('missing project publication')
    cow_project_linux.verify(work, saved, marker, value, head)
    _session(work, loader, flat, files, saved, value, head)
    print('Offline Git with 3 MiB worktree and committed blob, Linux fsck and cold Form:', state.generation,
          sha256(saved).hexdigest(), flush=True)
