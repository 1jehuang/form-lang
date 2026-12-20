"""Write DIR/<symbol>.o reference relocatables evaluated in Form.

Replaces the .o half of the legacy scripts/kprocess/Emit.lean. Each object
is the normal form of `kpoObj sym img base` (FormLang/KProcessObj.form), i.e.
ImgObject.objOfImg on the proved ISA image with prologue X64.pro base. Python
only converts the evaluated byte numerals to bytes.

usage: python3 -B scripts/kprocess/objects_form.py DIR
"""
import sys
import tempfile
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'kadmission'))
from reference import byte_list, bytes_term, copy_sources, numeral_lsb, parse  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
OBJECTS = [
    ('clone_arena', 'KCloneEmit', numeral_lsb(0), 'kceBin_clonearena'),
    ('store_parent', 'KStoreEmit', numeral_lsb(0x180000), 'kseBin_storeparent'),
    ('store_child', 'KStoreEmit', numeral_lsb(0x180000), 'kseBin_storechild'),
    ('send_child', 'KPacketEmit', numeral_lsb(0), 'kpeBin_sendchild'),
    ('proc_stage', 'KProcessEmit', numeral_lsb(0x1b0000), '(kpImgB kpStage)'),
    ('proc_finish', 'KProcessEmit', numeral_lsb(0x1b0000), '(kpImgB kpFinish)'),
    ('proc_exit', 'KProcessEmit', numeral_lsb(0x1b0000), '(kpImgB kpExit)'),
    ('proc_reap', 'KProcessEmit', numeral_lsb(0x1b0000), '(kpImgB kpReap)'),
    ('proc_ready', 'KProcessEmit', numeral_lsb(0x1b0000), 'kpImgE'),
    ('frame_parent', 'KOwnedMapEmit', numeral_lsb(0x1c0000), 'kmeBin_frameparent'),
    ('frame_child', 'KOwnedMapEmit', numeral_lsb(0x1c0000), 'kmeBin_framechild'),
    ('frame_drop', 'KOwnedMapEmit', numeral_lsb(0x1c0000), 'kmeBin_framedrop'),
]


def obj(name: str, module: str, gp: str, img: str) -> tuple[str, bytes]:
    with tempfile.TemporaryDirectory() as tmp:
        copy_sources(tmp)
        src = Path(tmp) / 'KProcessObject.form'
        src.write_text(f'import KProcessObj\nimport {module}\n'
                       f'def kxObject : BR := kpoObj {bytes_term(name.encode())} {img} {gp}\n',
                       encoding='ascii')
        res = subprocess.run([str(ROOT / 'form'), '--eval', str(src), 'kxObject'],
                             capture_output=True, text=True)
    if res.returncode != 0 or not res.stdout.startswith('('):
        sys.exit(f'{name}: {res.stdout}{res.stderr}')
    head, body = parse(res.stdout)
    if head != 'brok':
        sys.exit(f'{name}: object writer failed')
    return name, byte_list(body)


def main() -> None:
    if len(sys.argv) != 2:
        sys.exit('expected output directory')
    out = Path(sys.argv[1])
    with ThreadPoolExecutor(max_workers=6) as pool:
        for name, data in pool.map(lambda o: obj(*o), OBJECTS):
            (out / f'{name}.o').write_bytes(data)


if __name__ == '__main__':
    main()
