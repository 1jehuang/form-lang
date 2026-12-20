"""Write DIR/proc_<op>.bin reference images evaluated in Form.

Replaces the KProcess half of the legacy scripts/kprocess/Emit.lean. Each
image is the normal form of `kpImgB o` (or `kpImgE` for proc_ready) from
FormLang/KProcessEmit.form, which kpEmit_sound / kpEmit_ready prove equal
to `kaAsm (compile (process 1 o))` / `kaAsm (compile (eligible 1))`, the
Form ports of Encode.assemble (KProcess.code 1 o). Python only converts the
evaluated binary numerals to little-endian bytes.
"""
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'kadmission'))
from reference import lists, parse  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
IMAGES = (('proc_stage', 'kpImgB kpStage'), ('proc_finish', 'kpImgB kpFinish'),
          ('proc_exit', 'kpImgB kpExit'), ('proc_reap', 'kpImgB kpReap'), ('proc_ready', 'kpImgE'))


def main() -> None:
    if len(sys.argv) != 2:
        sys.exit('expected output directory')
    out = Path(sys.argv[1])
    body = 'bllnil'
    for _, term in reversed(IMAGES):
        body = f'(bllcons ({term}) {body})'
    with tempfile.TemporaryDirectory() as tmp:
        for src in (ROOT / 'FormLang').glob('*.form'):
            shutil.copy(src, tmp)
        module = Path(tmp) / 'KProcessReference.form'
        module.write_text('import KProcessEmit\n'
                          'def BLL : Type := %type\n'
                          'def bllnil : BLL := %ctor\n'
                          'def bllcons : BL -> BLL -> BLL := %ctor\n'
                          f'def kpReference : BLL := {body}\n', encoding='ascii')
        res = subprocess.run([str(ROOT / 'form'), '--eval', str(module), 'kpReference'],
                             capture_output=True, text=True)
    if res.returncode != 0 or not res.stdout.startswith('('):
        sys.exit(res.stdout + res.stderr)
    images = lists(parse(res.stdout))
    if len(images) != len(IMAGES):
        sys.exit('wrong number of images')
    for (name, _), image in zip(IMAGES, images):
        if not image or any(w >= 1 << 64 for w in image):
            sys.exit(f'{name}: bad ISA image')
        (out / f'{name}.bin').write_bytes(b''.join(w.to_bytes(8, 'little') for w in image))


if __name__ == '__main__':
    main()
