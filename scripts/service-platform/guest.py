"""Exercise one fixed staged pair through real ingress, checker, guardian and VMs."""
import fcntl
import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'scripts/serverless'))
import ingress
import kvm_accept
import paired

WIRE = (b'0000000000201000 0000000000000001 000000000000002a \n'
        b'0000000000202000 0000000000000001 00000000000000ff \n'
        b'FORM BOOT DONE\n')
SEALS = fcntl.F_SEAL_WRITE | fcntl.F_SEAL_GROW | fcntl.F_SEAL_SHRINK | fcntl.F_SEAL_SEAL


def exercise(account, staged, accelerator, launch):
    # Observe both consumers of the memfd. Forward every call to the unmodified
    # bounded launcher including its live pre-cont QMP and timeout checks.
    bounded = paired.bounded
    stages = []

    def observe(argv, timeout, directory, *, vm=False, image_fd=-1):
        image = f'/proc/self/fd/{image_fd}'
        info = os.fstat(image_fd)
        identity = (info.st_dev, info.st_ino)
        if (fcntl.fcntl(image_fd, fcntl.F_GET_SEALS) & SEALS != SEALS or
                hashlib.sha256(Path(image).read_bytes()).hexdigest() != staged):
            raise RuntimeError('unsealed or unexpected staged image')
        if vm:
            if (stages != [('checker', identity)] or argv[argv.index('-kernel') + 1] != image
                    or argv[argv.index('-accel') + 1] != accelerator):
                raise RuntimeError('wrong image, accelerator or launch order')
        elif stages or argv != [sys.executable, 'scripts/kpages/check.py', '--service-wire', image]:
            raise RuntimeError('expected a single SERVICE checker admission')
        status, wire = bounded(argv, timeout, directory, vm=vm, image_fd=image_fd)
        if status != (33 if vm else 0) or wire != WIRE:
            raise RuntimeError('unexpected checker or guest receipt')
        stages.append(('guest' if vm else 'checker', identity))
        return status, wire

    ingress.init(account, 2)
    job = {'epoch': 0, 'input': 41, 'program': '01'}
    with patch.object(paired, 'command', launch), patch.object(paired, 'bounded', observe):
        reply = ingress.invoke(account, job)
        replay = ingress.invoke(account, job)
    if (reply != {'status': 'result', 'value': 42} or replay != {'status': 'rejected'} or
            [name for name, _ in stages] != ['checker', 'guest']):
        raise RuntimeError('wrong ingress result, replay or missing launch')
    return {'accelerator': accelerator, 'staged_sha256': staged, 'status': 33,
            'wire_sha256': hashlib.sha256(WIRE).hexdigest(), 'bytes': len(WIRE),
            'reply': reply['value'], 'sentinel': 255, 'replay': replay['status']}


def main():
    if len(sys.argv) != 1:
        raise SystemExit('expected no arguments')
    staged = json.loads((ROOT / 'config/service-platform-v1.json').read_bytes())['staged_sha256']
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        root = Path(tmp).resolve()
        anchors = root / 'anchors'
        anchors.mkdir(mode=0o700)
        with patch.dict(os.environ, FORM_ANCHOR_ROOT=str(anchors)):
            results = [exercise(root / 'tcg', staged, 'tcg', paired.command),
                       exercise(root / 'kvm', staged, 'kvm,kernel-irqchip=off', kvm_accept.command)]
    print(json.dumps(results))


if __name__ == '__main__':
    main()
