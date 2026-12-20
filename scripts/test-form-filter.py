#!/usr/bin/env python3
"""Exercise --filter via the shipped Form host, including a corrupted proposal."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
# Deliberately not the library's global offsets. In particular, prove the
# literal even without a module-defined Eq, and even for a vacuous contract.
DATA = '''def Pad : Prop := forall (P : Prop), P -> P
def Nat : Type := %type
def zero : Nat := %ctor
def succ : Nat -> Nat := %ctor
def List : Type -> Type := %type
def nilL : forall (A : Type), List A := %ctor
def consL : forall (A : Type), A -> List A -> List A := %ctor
def Option : Type -> Type := %type
def none : forall (A : Type), Option A := %ctor
def some : forall (A : Type), A -> Option A := %ctor
'''
MAIN = 'def filterMain (xs : List Nat) : Option (List Nat) := some (List Nat) xs\n'
TRIVIAL = '''def FilterSpec (xs : List Nat) (ys : Option (List Nat)) : Prop := Pad
theorem filter_sound (xs : List Nat) : FilterSpec xs (filterMain xs) := fun (P : Prop) (p : P) => p
'''
IDENTITY = DATA + MAIN + TRIVIAL
AXIOM = '''def propEq : forall (a b : Prop), (a -> b) -> (b -> a) ->
  forall (P : Prop -> Prop), P a -> P b := %propext
theorem useAx : Pad := propEq Pad Pad (fun (p : Pad) => p) (fun (p : Pad) => p)
  (fun (q : Prop) => q) (fun (P : Prop) (p : P) => p)
'''
# The binding agrees with filterMain only on the empty input. The module
# checks, but the host must check the universal type before specializing.
WRONG = DATA + MAIN + '''def FilterSpec (xs : List Nat) (ys : Option (List Nat)) : Prop :=
  forall (P : Option (List Nat) -> Prop), P (some (List Nat) (nilL Nat)) -> P ys
theorem filter_sound (xs : List Nat) : FilterSpec xs (some (List Nat) (nilL Nat)) :=
  fun (P : Option (List Nat) -> Prop) (h : P (some (List Nat) (nilL Nat))) => h
'''


def invoke(binary, *args, cwd=None):
    return subprocess.run([binary, *args], cwd=cwd, env={'PATH': ''},
                          capture_output=True, timeout=600)


def reject(proc, error=b''):
    assert proc.returncode == 1 and not proc.stdout and proc.stderr and error in proc.stderr, (
        proc.args, proc.returncode, proc.stderr, proc.stdout[:100])


def main(binary):
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        d = Path(tmp)
        mod, raw = d/'Filter.form', d/'raw bytes'

        def run(src, data=b'', host=binary):
            mod.write_text(src)
            raw.write_bytes(data)
            return invoke(host, '--filter', mod, raw)

        def refused(src, data=b'', error=b''):
            # The module itself must check, else this is not an ABI control.
            mod.write_text(src)
            r = invoke(binary, '--check', mod)
            assert r.returncode == 0, (src[-300:], r.stderr)
            reject(run(src, data), error)

        for data in (b'', b'\0\n \xff\t\r\n', bytes(range(256)), bytes(range(256))*64):
            r = run(IDENTITY, data)
            assert r.returncode == 0 and r.stdout == data and not r.stderr, (r.stderr, len(r.stdout))
        reject(run(IDENTITY, bytes(16385)), b'exceeds 16384 bytes')
        reject(invoke(binary, '--filter', mod, d/'missing'), b'could not read')
        reject(invoke(binary, '--filter', mod, d), b'could not read')
        for args in [(mod,), (mod, raw, raw), ('--unverified', mod, raw), ('--eval', mod, raw)]:
            reject(invoke(binary, '--filter', *args))
        print('PASS: empty and binary identity through 16384 bytes, file and mode bounds')

        for name in ('filterMain', 'FilterSpec', 'filter_sound'):
            refused(IDENTITY.replace(name, name+'Extra'))
        refused(IDENTITY.replace('theorem filter_sound', 'def filter_sound'))
        refused(WRONG, error=b'filter_sound failed type checking')
        refused(IDENTITY.replace('A -> List A -> List A', 'Nat -> List A -> List A'))
        refused(IDENTITY.replace('), Option A := %ctor', '), Nat -> Option A := %ctor'))
        refused(IDENTITY.replace('def zero : Nat := %ctor', 'def z : Nat := %ctor')
                .replace('def List :', 'def zero : Nat := z\ndef List :'))
        refused(IDENTITY.replace('def List :', 'def extra : Nat := %ctor\ndef List :'))
        reject(run(IDENTITY + 'theorem later : Pad := zero\n'), b'later failed type checking')
        reject(run(IDENTITY + 'def broken : Nat := notDeclared\n'), b'unknown term name')
        (d/'Aux.form').write_text(DATA + AXIOM)
        imported = 'import Aux\n' + MAIN + TRIVIAL
        r = run(imported, b'x')
        assert r.returncode == 0 and r.stdout == b'x', r
        refused(imported.replace(':= fun (P : Prop) (p : P) => p', ':= useAx'), b'x')
        print('PASS: universal theorem, constructor identities and signatures, transitive axiom refusal')

        refused(IDENTITY.replace('some (List Nat) xs', 'none (List Nat)'), b'x', b'filter rejected input')
        # A legal byte followed by 256 is not a legal byte sequence.
        double = 'def twice (n : Nat) : Nat := add n n\n'
        add = '''def recN : forall (C : Nat -> Type), C zero ->
  (forall (n : Nat), C n -> C (succ n)) -> forall (n : Nat), C n := %rec
def add (m n : Nat) : Nat := recN (fun (i : Nat) => Nat) m (fun (i r : Nat) => succ r) n
'''
        bad = 'twice ('*8 + 'succ zero' + ')'*8
        # recN must be declared while Nat is the active family.
        pre = DATA.replace('def List :', add + double + 'def List :')
        refused(pre + MAIN.replace(') xs', f') (consL Nat zero (consL Nat ({bad}) xs))') + TRIVIAL)
        print('PASS: None and a late non-octet both fail before stdout')

        # Unroll 64 constructors before doubling. This reaches the byte
        # cap without first running out of ordinary rewrite stack.
        block = ('def block0 (xs : List Nat) : List Nat := ' + 'consL Nat zero ('*64 +
                 'xs' + ')'*64 + '\n' + ''.join(
                     f'def block{i+1} (xs : List Nat) : List Nat := block{i} (block{i} xs)\n'
                     for i in range(10)))
        repeat = DATA + block + MAIN.replace(') xs', ') (block10 xs)') + TRIVIAL
        r = run(repeat)
        assert r.returncode == 0 and r.stdout == bytes(65536) and not r.stderr, (r.stderr, len(r.stdout))
        refused(repeat, b'x', b'invalid native proof frame')
        print('PASS: 65536 output bytes accepted, one more refused without a prefix')

        # Change only the last proposed byte. Even a correctly proved but
        # uninformative FilterSpec cannot discharge the built-in equality.
        shutil.copytree(ROOT/'bootstrap', d/'bootstrap')
        driver = d/'bootstrap'/'proofs.form'
        text = driver.read_text()
        old = '[6000000 + n] = ch\n'
        assert text.count(old) == 1
        driver.write_text(text.replace(old, '''if n != 3 goto original_byte
ch = 90
original_byte:
''' + old))
        mutant = d/'mutant'
        r = invoke(binary, '--rebuild', mutant, cwd=d)
        assert r.returncode == 0 and mutant.is_file(), r
        r = run(IDENTITY, b'abcZ', mutant)
        assert r.returncode == 0 and r.stdout == b'abcZ', r
        reject(run(IDENTITY, b'abcD', mutant), b'failed type checking')
        print('PASS: changing one proposed byte fails literal replay with no partial stdout')


if __name__ == '__main__':
    main(Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else ROOT/'form')
