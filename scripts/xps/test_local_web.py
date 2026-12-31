"""Offline unit tests. As a script, exercise a checked Form KVM publication only."""
from hashlib import sha256
import os
from pathlib import Path
import secrets
import subprocess
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import arch_userspace, linux_control, local_web
else:
    import arch_userspace, linux_control, local_web


class Packaging(unittest.TestCase):
    def test_fixed_roots(self):
        elf = {'/usr/lib/libtcl8.6.so': b'tcl'}
        with patch.object(arch_userspace, '_files', return_value=elf.copy()) as closure:
            files = local_web.files()
        closure.assert_called_once_with(('/usr/bin/tclsh', '/usr/bin/curl', '/usr/bin/dd'))
        self.assertEqual(files.keys() - elf.keys(), {'/usr/bin/preview', '/usr/lib/tcl8.6/init.tcl'})
        self.assertTrue(files['/usr/bin/preview'].startswith(b'#!/usr/bin/tclsh\n'))

    def test_reject_different_runtime_or_invalid_closure(self):
        with patch.object(arch_userspace, '_files', return_value={'/usr/lib/libtcl9.so': b'new'}):
            with self.assertRaisesRegex(ValueError, 'Tcl 8.6'):
                local_web.files()
        with patch.object(arch_userspace, '_files', side_effect=ValueError('over budget')):
            with self.assertRaisesRegex(ValueError, 'over budget'):
                local_web.files()


# Static guest-only script. Neither a listener nor an HTTP client runs on the host.
_INIT = br'''#!/usr/bin/bash
set -eu
export PATH=/usr/bin:/bin LC_ALL=C HOME=/tmp
mkdir /tmp/project
cd /tmp/project
printf '%s\n' "$1" >note.txt
printf 'registers x result\nresult = x + x\n' >scratch.form
: >hidden.bin
: >.hidden.txt
: >../parent.txt
printf -v too_long '%049d.txt' 0
: >"$too_long"
mkdir directory.txt
ln -s note.txt link.txt
refuse() {
    local rc=0
    preview "$@" 2>/dev/null || rc=$?
    [[ $rc == 2 ]]
}
for name in hidden.bin .hidden.txt ../parent.txt ./note.txt directory.txt link.txt "$too_long"; do
    refuse "$name"
done
refuse note.txt scratch.form
base=http://127.0.0.1:8080
start() {
    preview "$@" >ready &
    pid=$!
    for ((i=0; i<100; i++)); do
        kill -0 "$pid"
        if [[ -s ready ]] && read -r line <ready; then
            [[ $line == "Serving $base/${1-note.txt} (Ctrl+C stops)" ]]
            return
        fi
        sleep .02
    done
    exit 8
}
stop() {
    kill "$pid"
    wait "$pid" || :
    : >ready
}
get() {
    local rc=0
    curl -q -sf --noproxy '*' --max-time 3 --path-as-is \
        -w '%{response_code} %{remote_ip}:%{remote_port}\n' "$base/$2" "${@:3}" || rc=$?
    [[ $rc == "$1" ]]
}
start
get 0 note.txt
get 22 phantom.txt
get 22 scratch.form
get 22 ../parent.txt
get 22 note.txt -X POST
stop
start scratch.form
get 0 scratch.form
printf '# %s\n' "$1" >edited
mv edited scratch.form
get 0 scratch.form
printf 'a\0b\r\n\377' >scratch.form
get 0 scratch.form
printf '%65536s' '' >scratch.form
get 0 scratch.form -o received
sha256sum received
printf x >>scratch.form
get 22 scratch.form
mv link.txt scratch.form
get 22 scratch.form
stop
rc=0
curl -q -sf --noproxy '*' --max-time 3 -w '%{response_code}\n' "$base/scratch.form" || rc=$?
[[ $rc == 7 ]]
'''


_PKG = Path(__file__).resolve().parents[2] / '.lake/serverless'


def exercise():
    """Require exact response bytes, peer, HTTP status, curl exits and stopped refusal."""
    files = local_web.files()
    tools = ('bash', 'sleep', 'ln', 'mkdir', 'mv', 'sha256sum')
    for name, data in arch_userspace._files(tuple('/usr/bin/' + tool for tool in tools)).items():
        if files.setdefault(name, data) != data:
            raise ValueError('inconsistent Arch dependencies')
    files['/init'] = _INIT
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        image = Path(tmp).resolve() / 'preview.cpio'
        image.write_bytes(linux_control._member(files, console=False, direct=True)[0])
        env = dict(PATH='/usr/bin:/bin', LC_ALL='C', TMPDIR=tmp)
        options = dict(cwd=tmp, env=env, input=b'', capture_output=True)
        check = subprocess.run([_PKG / 'form-os', 'check'], **options, timeout=90, check=True)
        if check.stderr or not check.stdout.endswith(b' (checkout matched)\n'):
            raise ValueError('expected a checked Form publication')
        token = secrets.token_hex(8).encode()
        result = subprocess.run([_PKG / 'form-kernel', '--kvm', '--cpus', '1', '--memory', '1024',
                                 '--wall-ms', '16000', '--output-bytes', '8192', '--initramfs', image,
                                 '--', '/init', token], **options, timeout=24)
    ok = b'200 127.0.0.1:8080\n'
    missing = b'404 127.0.0.1:8080\n'
    expected = (token + b'\n' + ok + missing * 4 + b'registers x result\nresult = x + x\n' + ok +
                b'# ' + token + b'\n' + ok + b'a\x00b\r\n\xff' + ok + ok +
                sha256(b' ' * 65536).hexdigest().encode() +
                b'  received\n413 127.0.0.1:8080\n' + missing + b'000\n')
    if result.returncode or result.stderr or result.stdout != expected:
        raise ValueError('unexpected local HTTP run', result.returncode, result.stdout, result.stderr)
    return result.stdout


if __name__ == '__main__':
    print(exercise())
