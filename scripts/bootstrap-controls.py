"""Black-box controls for the development rebuild, using only throwaway files."""
from pathlib import Path
from struct import pack
from subprocess import run
import sys
from tempfile import TemporaryDirectory


with TemporaryDirectory() as tmp:
    root = Path(tmp)
    image, text = root / 'compiler.bin', root / 'probe.txt'
    serialized, output = root / 'probe.ser', root / 'probe.bin'
    cmd = [sys.executable, Path(__file__).with_name('bootstrap-rebuild.py'),
           image, text, serialized, output]
    if sys.argv[1] == '--text':
        cmd = cmd[:2] + ['--text', image, text, output]
    code = Path(sys.argv[-1]).read_bytes()
    image.write_bytes(code)
    # A copied compiler or a baked-in self image cannot compile both probes.
    for n in (41, 42):
        text.write_text(f'L 7 {n}\n', encoding='ascii')
        run(cmd, check=True, capture_output=True)
        if output.read_bytes() != pack('<4Q', 0, 7, n, 0):
            sys.exit(f'wrong non-self compilation for L 7 {n}')
        output.unlink()
    # Corrupt the fetched first opcode, not the seed, source or expected bytes.
    image.write_bytes(pack('<Q', 255) + code[8:])
    result = run(cmd, capture_output=True)
    if not result.returncode or b'unsupported opcode 255 at 0' not in result.stderr or output.exists():
        sys.exit('corrupt compiler was not rejected at fetch')
    print('Controls: distinct non-self outputs and corrupt compiler rejection OK')
