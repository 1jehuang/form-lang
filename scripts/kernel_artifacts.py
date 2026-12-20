"""Check concrete Form ISA images, not reconstructed Lean programs or x86 bytes.

Form replacement for the legacy Lean `Leaf.Checked` obligation: each emitted
image is decoded into words and Form checks `ak_check`
(FormLang/ArchKernelArtifact.form) at exactly those words. No Lean, no lake.
"""
from pathlib import Path
import subprocess
import re
import sys
import tempfile

from form_objects import ROOT

sys.path.insert(0, str(Path(__file__).resolve().parent))
from kernel_leaf_form import LEAVES, prove as prove_form  # noqa: E402

ADMISSION = re.compile(r'kadmission_([0-9]{1,5})_([01])_(reserve|dispatch|finish)')
ROWS = {name: spec[0] for name, spec in LEAVES.items()}


def prove(directory: Path, images: dict[str, bytes]) -> None:
    """Check each image's Form contract. directory is kept for callers."""
    prove_form(images)


def check_artifacts(directory: Path, sources: dict[str, Path]) -> None:
    with tempfile.TemporaryDirectory(dir=directory.resolve()) as tmp:
        work = Path(tmp)
        images = {}
        for i, (name, source) in enumerate(sources.items()):
            if ADMISSION.fullmatch(name):
                # Covered in Form: fixture_image binds the object to kaImgB and
                # kaEmit_sound equates kaImgB with kaAsm (compile transition).
                continue
            if name not in LEAVES:
                raise ValueError(f'unknown kernel leaf {name!r}')
            out = work / f'{i}.bin'
            subprocess.run(['./form', '--kind', 'form', Path(source).absolute(), out], cwd=ROOT,
                           check=True, stdout=subprocess.DEVNULL)
            images[name] = out.read_bytes()
        prove(work, images)
