"""Capture only the READY-to-second-echo window using QEMU's local GDB stub."""
import hashlib
from pathlib import Path
import resource
import socket
import subprocess
import sys
import tempfile
import time

if not __debug__:
    raise SystemExit("Run without Python optimization: RSP checks are mandatory")

cache, guest, output = map(lambda s: Path(s).resolve(), sys.argv[1:])
qemu = cache / 'usr/bin/qemu-system-riscv64'
bios = cache / 'usr/share/qemu/opensbi-riscv64-generic-fw_dynamic.bin'
image = cache / 'Image'
initrd = guest / 'initramfs'
for path, digest in [(qemu, 'a1328e0210c3e6f7b04bf38277281f619e5be202851b0c10468c533086563dcf'), (bios, '894e2aef99590fc07ec6c60ab00282b8bc5d5d5bb2a1d0c6ada0c52df24274c0'), (image, '08f6dbe2dd3b1b411e26b65c27b89f780e8af5d3d0ef4cde84a9f3291e2440f2'), (initrd, 'fb9db1900eb9ae1164ed672592f886ae82b5554045c761a02808ef1ff9bbc370')]:
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError(path)
output.mkdir()
with tempfile.TemporaryDirectory() as tmp, (output/'serial').open('wb') as serial:
    sock = tmp + '/gdb'
    p = subprocess.Popen([qemu, '-machine','virt','-cpu','rv64','-accel','tcg,thread=single','-smp','1','-m','256M','-icount','shift=6,align=off,sleep=off','-bios',bios,'-kernel',image,'-initrd',initrd,'-append','console=ttyS0 rdinit=/init nokaslr panic=-1','-nographic','-monitor','none','-nic','none','-no-reboot','-S','-gdb',f'unix:{sock},server=on,wait=off','-D',output/'trace'],stdin=subprocess.DEVNULL, stdout=serial, stderr=serial, preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_FSIZE,(64<<20,64<<20)))
    try:
        s = socket.socket(socket.AF_UNIX); s.settimeout(180)
        for attempt in range(500):
            try: s.connect(sock); break
            except FileNotFoundError: time.sleep(.01)
        f = s.makefile('rb')
        def cmd(text):
            data=text.encode(); s.sendall(b'$'+data+b'#'+f'{sum(data)%256:02x}'.encode()); assert f.read(1)==b'+'
            while True:
                assert f.read(1)==b'$'; payload=bytearray()
                while (b:=f.read(1))!=b'#':
                    if not b: raise EOFError
                    payload.extend(b)
                assert int(f.read(2),16)==sum(payload)%256; reply=payload.decode()
                if reply.startswith('W'): return reply
                s.sendall(b'+')
                if reply=='OK' or not reply.startswith('O'): return reply
                raise RuntimeError(bytes.fromhex(reply[1:]).decode())
        def until(pc):
            arg=f'0,{pc:x},2'
            assert cmd('Z'+arg)=='OK'
            assert cmd('c').startswith('T05')
            assert int.from_bytes(bytes.fromhex(cmd('g'))[32*8:33*8], 'little') == pc
            assert cmd('z'+arg)=='OK'
        def monitor(line): assert cmd('qRcmd,'+line.encode().hex())=='OK'
        cmd('?'); until(0x100264a)  # responder after sending READY
        monitor('one-insn-per-tb on'); monitor('log exec,nochain,int'); until(0x10024cc); until(0x10024ae)
        monitor('log none'); monitor('one-insn-per-tb off'); cmd('c'); p.wait(timeout=15)
    finally:
        p.kill(); p.wait()
serial=(output/'serial').read_bytes().replace(b'\r',b'')
assert b'isolation: peer write faulted and owner byte unchanged\n' in serial and b'IPC_RESULT rounds=256 status=0\n' in serial
