"""Local hardware-assisted test only. No network, disks, passthrough or TCG fallback."""
import json
import os
import subprocess
import sys
from unittest.mock import patch

import isolation
import paired
import soak
from test_isolation import Isolation


def command(image):
    cmd = isolation.command(image)
    # Keep PIC/PIT and interrupt routing in userspace as for the TCG profile.
    cmd[cmd.index('-accel') + 1] = 'kvm,kernel-irqchip=off'
    i = cmd.index('-icount')
    del cmd[i:i+2]  # icount is software emulation only
    return cmd


def verify_acceleration(image):
    cmd = command(image)
    cmd[cmd.index('-serial') + 1] = 'null'
    requests = ['qmp_capabilities', 'query-kvm', 'quit']
    out = subprocess.run(cmd + ['-S', '-qmp', 'stdio'], text=True, capture_output=True,
                         input=''.join(json.dumps({'execute': q, 'id': q})+'\n' for q in requests),
                         check=True, timeout=10)
    data = [json.loads(row) for row in out.stdout.splitlines()]
    answers = [m['return'] for m in data if m.get('id') == 'query-kvm']
    if answers != [{'enabled': True, 'present': True}]:
        raise RuntimeError(f'KVM not enabled: {answers}')
    test = Isolation()
    try:
        test.setUp()
        test.check_inventory(command(image), kvm=True)
    finally:
        test.doCleanups()
    print('QMP: KVM enabled, single vCPU, checked microvm inventory including kvmclock', flush=True)


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == '--fixture':
        # Only the local, certificate-checked formboot fixture runner uses this.
        args = command(sys.argv[2])
        os.execvp(args[0], args)
    if len(sys.argv) != 1:
        raise SystemExit('usage: kvm_accept.py')
    image = paired.ROOT / '.lake/serverless/paired.elf'
    verify_acceleration(image)
    # Change the accelerator only for this process. Preserve the snapshot,
    # verifier, guardian, fixed response oracle and host admission controls.
    with patch.object(paired, 'command', command):
        soak.main()
