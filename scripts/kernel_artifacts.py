"""Check concrete Form ISA images, not reconstructed Lean programs or x86 bytes."""
from pathlib import Path
import re
import struct
import subprocess
import tempfile

from form_objects import ROOT

MODULE = 'FormLang.Architecture.KernelArtifact'
ROWS = {'reset': 9, 'dispatch': 6, 'invoke': 36, 'ready': 18, 'carve': 14}
ADMISSION = re.compile(r'kadmission_([0-9]{1,5})_([01])_(reserve|dispatch|finish)')


def obligation(name: str, image: bytes) -> str:
    """Only numeric literals and closed, whitelisted leaf names enter the proof."""
    count = ROWS.get(name)
    leaf = name
    params = ''
    if count is None:
        match = ADMISSION.fullmatch(name)
        if not match or int(match[1]) >= 65536:
            raise ValueError(f'unknown kernel leaf {name!r}')
        leaf = f'(account ⟨{int(match[1])}, by decide⟩ {("false", "true")[int(match[2])]} .{match[3]})'
        count = 78
    elif name == 'ready':
        # N and the initial ring position are not specialized in the executable.
        leaf = '(ready N i)'
        params = ' (N i : Nat)'
    if len(image) != count * 32:
        raise ValueError(f'{name}: expected exactly {count} Form ISA rows')
    words = [w for w, in struct.iter_unpack('<Q', image)]
    return f'''
def {name}Words : List Nat := {words}
theorem checked_{name}{params} : {leaf}.Checked {name}Words :=
  {leaf}.check {name}Words rfl
#print axioms checked_{name}
'''


def prove(directory: Path, images: dict[str, bytes]) -> None:
    if not images:
        raise ValueError('empty kernel image inventory')
    text = f'''import Lean
import {MODULE}
open FormLang.Architecture.KernelLeaf
set_option maxRecDepth 8192
open Lean in
run_meta do
  let env ← getEnv
  if env.header.moduleNames.contains `FormLang.Sys.Core then
    throwError "kernel leaf contracts imported the retired builder"
'''
    text += ''.join(obligation(name, image) for name, image in images.items())
    proof = directory / 'CheckImages.lean'
    proof.write_text(text)
    result = subprocess.run(['lake', 'env', 'lean', proof], cwd=ROOT, text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise RuntimeError('kernel image contract failed:\n' + result.stdout[:2000])
    for name in images:
        row = re.search(rf"^'checked_{name}' depends on axioms: \[([^\]]+)\]$", result.stdout, re.M)
        if not row or set(row[1].split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'}:
            raise ValueError(f'{name}: missing proof or unexpected axiom')
    rows = sum(len(image) for image in images.values()) // 32
    print(f'PASS: {len(images)} decoded image contracts, {rows} emitted ISA rows')


def check_artifacts(directory: Path, sources: dict[str, Path]) -> None:
    subprocess.run(['lake', 'build', MODULE], cwd=ROOT, check=True, stdout=subprocess.DEVNULL)
    with tempfile.TemporaryDirectory(dir=directory.resolve()) as tmp:
        work = Path(tmp)
        images = {}
        for i, (name, source) in enumerate(sources.items()):
            out = work / f'{i}.bin'
            subprocess.run(['./form', '--kind', 'form', source.absolute(), out], cwd=ROOT,
                           check=True, stdout=subprocess.DEVNULL)
            images[name] = out.read_bytes()
        prove(work, images)
