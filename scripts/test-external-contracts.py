#!/usr/bin/env python3
"""Architecture 2 external contracts across the normal CLI publication paths."""
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / 'examples/levenshtein'
BODY = (FIXTURE / 'Vertical.form').read_text().split('\n', 1)[1]
NAKED = 'trust vertical 1'
SPEC = NAKED + ' assume ArchReady ArchNone ArchAll ArchAny ArchAny'
LAW = (FIXTURE / 'VerticalBounds.form').read_text().split('\n', 3)[3]
ID = ('proc identity x\nreturn x\nend\n', 'proc identity 1 -----/-----\nflow identity : ret x1\n')
CALL = ('proc caller x\nx = call identity x\nreturn x\nend\n',
        'proc caller 1 -----/----- identity\nflow caller : c1 x1 (fun (y : V) => ret y)\n')
REPORTS = ('--model', '--cost')
OUTPUTS = ('--assembly', '--proof-frame')


def raw(spec=SPEC, body=BODY):
    return body, spec + '\n' + LAW


class Contracts(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)

    def seal(self, *, profiles=None, **modules):
        # Refresh source and profile seals so errors cannot be stale digests.
        model = 'architecture 2\n'
        for name, (body, declarations) in modules.items():
            profile = (profiles or {}).get(name, 'VerticalBounds')
            source = f'system implements {profile}\n' + body
            (self.work / f'{name}.form').write_text(source)
            digest = sha256(f'{name}\0{source}\0'.encode()).hexdigest()
            model += f'module {name} {digest}\n{declarations}'
        (self.work / 'VerticalBounds.form').write_text(model)
        self.pin = '2:' + sha256(model.encode()).hexdigest() + ' ' + ' '.join(modules)
        self.source = self.work / (next(iter(modules)) + '.form')
        self.assembly = {name + '.s' for name in modules}

    def exercise(self, accepted, spec=None):
        logs = {}
        notices = ['assume vertical 1 ' + spec.split(' assume ')[1]] if accepted and spec else []
        for mode in ('--check', *REPORTS, *OUTPUTS, '--assembly-set'):
            # Assembly-set always requires a pin.
            for pinned in ((True,) if mode == '--assembly-set' else (False, True)):
                args = [compiler, mode]
                if pinned:
                    args += ['--architecture', self.pin]
                args.append(self.source)
                with TemporaryDirectory(dir=self.work) as folder:
                    out = Path(folder) / 'artifact'
                    if mode == '--assembly-set':
                        args.append(folder)
                    elif mode in OUTPUTS:
                        args.append(out)
                    log = self.invoke(args, accepted, notices)
                    if not accepted:
                        self.assertEqual(list(Path(folder).iterdir()), [])
                        if mode in OUTPUTS:
                            out.write_bytes(b'previous')
                            self.invoke(args, False, [])
                            self.assertEqual(out.read_bytes(), b'previous')
                    elif mode == '--assembly-set':
                        self.assertEqual({p.name for p in Path(folder).iterdir()}, self.assembly)
                    elif mode in OUTPUTS:
                        self.assertTrue(out.read_bytes())
                    elif mode in REPORTS:
                        self.assertIn('target=', log)
                        if pinned:
                            self.assertEqual(logs[mode], log)
                    logs[mode] = log
        return logs

    def invoke(self, args, accepted, notices):
        run = subprocess.run(args, cwd=self.work, env={}, capture_output=True, text=True, timeout=30)
        log = run.stdout + run.stderr
        self.assertEqual(run.returncode, 0 if accepted else 1, (args, log))
        if not accepted:
            self.assertNotIn('target=', log)
        mode = args[1]
        for stream, expected in ((run.stdout, mode not in REPORTS), (run.stderr, mode == '--model')):
            lines = [line for line in stream.splitlines() if line.startswith('assume ')]
            self.assertEqual(lines, notices if expected else [], args)
        if notices and mode == '--assembly-set':
            self.assertLess(run.stdout.index(notices[0]), run.stdout.index('target='))
        return log

    def test_bad_contract(self):
        for spec in ('', NAKED, SPEC.replace(' assume', ''), SPEC.rsplit(' ', 1)[0],
                     SPEC + ' ArchNever', SPEC.replace(' 1 ', ' 2 '),
                     SPEC.replace('ArchReady', '@'), SPEC.replace('ArchNone', 'Arg.Bad'),
                     SPEC.replace('ArchReady', 'x' * 129), SPEC.replace('ArchReady', '_'),
                     SPEC.replace('ArchReady', 'Unknown'), SPEC.replace('ArchReady', 'outputSize'),
                     SPEC.replace('ArchNone', 'ArchAny'), SPEC.replace('ArchAll', '@ArchAll'),
                     SPEC.replace('ArchAny', 'ArchReady')):
            with self.subTest(spec=spec):
                self.seal(Vertical=raw(spec))
                logs = self.exercise(False)
                if spec == NAKED:
                    self.assertIn('architecture 2 requires an external contract', logs['--check'])

    def test_contract_key(self):
        # Even if the profile hash is updated, changing an assumption must
        # invalidate a separately reviewed key. The machine bytes are identical.
        self.seal(Vertical=raw())
        profile = self.work / 'VerticalBounds.form'
        base = profile.read_text()

        def sign(body, key):
            text = body + f'contract {key}\n'
            profile.write_text(text)
            self.pin = f'2:{sha256(text.encode()).hexdigest()}:{key} Vertical'

        sign(base, '0' * 64)
        mismatch = r'architecture contract differs; computed SHA256: ([0-9a-f]{64})'
        log = self.invoke([compiler, '--check', self.source], False, [])
        self.assertRegex(log, mismatch)
        key = re.search(mismatch, log)[1]
        sign(base, key)
        self.exercise(True, SPEC)
        sign(base.replace('ArchNone', 'ArchAll'), key)
        self.assertRegex(self.exercise(False)['--assembly-set'], mismatch)

    def test_arguments_and_outcomes(self):
        # Policy names deliberately overlap generated binders. All fields
        # consume the actual argument. The two postconditions are distinct.
        spec = NAKED + ' assume @a @r @w @p @q'
        body = BODY + '''def a (u : ArchWord) : ArchPre := ArchReady
def r (u : ArchWord) : ArchRegion := ArchNone
def w (u : ArchWord) : ArchRegion := ArchAll
def p (u : ArchWord) (s t : ArchMemory) (v : ArchWord) : Prop := forall (P : ArchWord -> Prop), P u -> P v
def q (u : ArchWord) : ArchPost := ArchNever
def Same (m n : ArchOutcome) : Prop := forall (P : ArchOutcome -> Prop), P m -> P n
def Expected (u : ArchWord) : ArchOutcome := ArchAllows (a u) (r u) (w u) (p u)
theorem exactReturn (u : ArchWord) : Same (Expected u) (Expected u) :=
  fun (P : ArchOutcome -> Prop) (h : P (Expected u)) => h
'''
        for outcome in ('Return', 'Fail'):
            law = f'law exactReturn : forall (u : ArchWord), Same (Expected u) (Arch{outcome}_vertical u)\n'
            self.seal(Vertical=(body, spec + '\n' + LAW + law))
            self.exercise(outcome == 'Return', spec)

    def test_catalog(self):
        self.seal(Vertical=raw(body=BODY.replace('(%rdi)', '(%rsi)')))
        self.exercise(False)

    def test_form_dependency(self):
        self.seal(Caller=CALL)
        self.exercise(False)
        self.seal(Caller=CALL, Peer=ID)
        self.exercise(True)

    def test_external_call(self):
        # The call and the callee must both check. A policy on data is
        # not a proof that the caller can erase any machine effects.
        caller = tuple(s.replace('identity', 'vertical') for s in CALL)
        full = (caller[0], caller[1].replace('-----/-----', '-----/rwadm'))
        self.seal(Caller=full, Vertical=raw(NAKED))
        self.exercise(False)
        log = self.invoke([compiler, '--check', self.source, '--unverified'], False, [])
        self.assertIn('architecture 2 requires an external contract', log)
        self.seal(Caller=full, Vertical=raw())
        self.exercise(True, SPEC)
        self.seal(Caller=caller, Vertical=raw())
        self.assertIn('ArchProc_caller failed type checking', self.exercise(False)['--check'])

    def test_uncalled_peer(self):
        self.seal(Peer=ID, Vertical=raw())
        self.exercise(True, SPEC)
        self.seal(Peer=ID, Vertical=raw(SPEC.replace('ArchReady', 'Unknown')))
        self.exercise(False)

    def test_peer_profile_bytes(self):
        # Seal both distinct implements lines into the same ordered plan.
        body = BODY + 'def AnyPost : ArchPost := ArchAny\n'
        self.seal(Peer=ID, Vertical=raw(body=body), profiles={'Vertical': 'OtherBounds'})
        root = self.work / 'VerticalBounds.form'
        peer = self.work / 'OtherBounds.form'
        base = root.read_text()
        peer.write_text(base)
        self.exercise(True, SPEC)
        for post in ('AnyPost', 'ArchNever'):
            with self.subTest(post=post):
                spec = SPEC.rsplit(' ', 1)[0] + ' ' + post
                variant = base.replace(SPEC, spec)
                self.assertEqual(len(variant) == len(base), post == 'AnyPost')
                peer.write_text(variant)
                self.exercise(False)
                # The variant itself is valid when both roots agree.
                root.write_text(variant)
                self.invoke([compiler, '--check', self.work / 'Vertical.form'], True,
                            ['assume vertical 1 ' + spec.split(' assume ')[1]])
                root.write_text(base)

    def test_profile_tail(self):
        # Fill a whole 640 KiB profile without exceeding a single law's
        # line budget. A late whitespace edit is still a different profile.
        body, declarations = ID
        for i in range(96):
            body += f'theorem ident{i} (P : Prop) (h : P) : P := h\n'
            declarations += f'law ident{i} : forall (P : Prop), P -> (P )\n'
        self.seal(Vertical=raw(), Peer=(body, declarations), profiles={'Peer': 'OtherBounds'})
        root = self.work / 'VerticalBounds.form'
        peer = self.work / 'OtherBounds.form'
        template = root.read_text()
        args = [compiler, '--cost', self.source]
        limit = 640 * 1024
        for size in (limit - 1, limit, limit + 1):
            with self.subTest(size=size):
                pad, extra = divmod(size - len(template), 96)
                text = template.replace('(P )', ' ' * pad + '(P )')
                text = text.replace('(P )', ' ' * extra + '(P )', 1)
                self.assertEqual(len(text), size)
                root.write_text(text)
                peer.write_text(text)
                self.invoke(args, size <= limit, [])
                if size <= limit:
                    alternate = text[:-4] + ' P)\n'
                    peer.write_text(alternate)
                    self.invoke(args, False, [])
                    root.write_text(alternate)
                    self.invoke(args, True, [])

    def test_audit_system_profile_preserves_following_root(self):
        # A large sibling profile spans the old audit inventory. The next
        # failure must still name the exact second path. Stop before the
        # ordinary proof library or the profile itself is reached as a root.
        profile = self.work / 'VerticalBounds.form'
        body, plan = ID
        body += 'theorem identityLaw (P : Prop) (h : P) : P := h\n'
        plan += 'law identityLaw : forall (P : Prop),' + ' ' * 400000 + 'P -> P\n'
        self.seal(A=(body, plan))
        self.invoke([compiler, '--check', self.source], True, [])
        lib = self.work / 'FormLang'
        lib.mkdir()
        for path in (ROOT / 'FormLang').glob('*.form'):
            shutil.copyfile(path, lib / path.name)
        self.source.rename(lib / 'A.form')
        profile.rename(lib / profile.name)
        bad = 'AA' + 'B' * 248 + '.form'
        (lib / bad).write_text('theorem wrong : forall (P : Prop), P := P\n')
        result = subprocess.run([compiler, '--audit'], cwd=self.work, capture_output=True,
                                timeout=45, text=True)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertEqual(result.stdout.splitlines(), ['checking FormLang/A.form',
                                                      'checking FormLang/' + bad])

    def test_raw(self):
        self.seal(Vertical=raw())
        logs = self.exercise(True, SPEC)
        for name in ('ArchFrame', 'ArchReturn_vertical', 'ArchFail_vertical'):
            self.assertIn(f'checked {name} by term', logs['--proof-frame'])

    def test_conditional_frame(self):
        # This deliberately assumes no writes. It proves only an implication
        # from the assumed outcome, not that Vertical's store satisfies it.
        body = BODY + '''def Requires (u : ArchWord) (m : ArchMemory) : Prop := ArchSameAt m m u
def Unchanged (o : ArchOutcome) : Prop := forall (a b : ArchMemory) (i j : ArchWord -> Prop) (v x : ArchWord), o a b i j v -> ArchSameAt a b x
theorem preserves (u : ArchWord) : Unchanged (ArchAllows (Requires u) ArchNone ArchNone ArchAny) :=
  fun (a b : ArchMemory) (i j : ArchWord -> Prop) (v x : ArchWord) (h : ArchAllows (Requires u) ArchNone ArchNone ArchAny a b i j v) => ArchFrame (Requires u) ArchNone ArchNone ArchAny a b i j v x h (fun (e : ArchOff) => e)
'''
        spec = SPEC.replace('ArchReady', '@Requires').replace('ArchAll', 'ArchNone')
        for outcome in ('Return', 'Fail'):
            law = f'law preserves : forall (u : ArchWord), Unchanged (Arch{outcome}_vertical u)\n'
            for writes in ('ArchNone', 'ArchAll'):
                decl = spec.replace('ArchNone ArchNone', 'ArchNone ' + writes)
                self.seal(Vertical=(body, decl + '\n' + LAW + law))
                logs = self.exercise(writes == 'ArchNone', decl)
                self.assertIn('ArchLaw_preserves', logs['--check'])


if __name__ == '__main__':
    compiler = Path(sys.argv.pop(1)).resolve() if len(sys.argv) > 1 else ROOT / 'form'
    unittest.main()
