#!/usr/bin/env python3
"""Check closed and open v2 call composition on the actual production paths."""
from hashlib import sha256
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
FORM = Path(sys.argv.pop(1)).resolve() if len(sys.argv) > 1 and not sys.argv[1].startswith('-') else ROOT / 'form'
EXAMPLE = ROOT / 'examples/flow/linked'


def digest(body):
    return sha256(body.encode()).hexdigest()


class Composition(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name).resolve()
        for path in EXAMPLE.glob('*.form'):
            shutil.copyfile(path, self.work / path.name)
        self.profile = (self.work / 'Model.form').read_text()

    def module(self, stem, body):
        (self.work / f'{stem}.form').write_text(body)
        closure = f'{stem}\0{body}\0'
        if body.startswith('import Memory\n'):
            closure += 'Memory\0' + (self.work / 'Memory.form').read_text() + '\0'
        return f'module {stem} {digest(closure)}\n'

    def change(self, stem, before, after):
        path = self.work / f'{stem}.form'
        body = path.read_text()
        self.assertEqual(body.count(before), 1)
        row = self.module(stem, body)
        self.assertIn(row, self.profile)
        return self.profile.replace(row, self.module(stem, body.replace(before, after)))

    def check(self, profile, reject=None, mode='--check', root=None, unverified=False):
        (self.work / 'Model.form').write_text(profile)
        names = [l.split()[1] for l in profile.splitlines() if l.startswith('module ')]
        pin = f'2:{digest(profile)} ' + ' '.join(names)
        args = [FORM, mode, *(['--unverified'] if unverified else ['--architecture', pin]),
                self.work / ((root or names[0]) + '.form')]
        with tempfile.TemporaryDirectory(dir=self.work) as d:
            output = Path(d)
            expected = []
            if mode == '--assembly-set':
                args.append(output)
                expected = [f'{stem}.s' for stem in names]
            if mode in ('--assembly', '--proof-frame'):
                args.append(output / 'out')
                expected = ['out']
            if reject and expected == ['out']:
                (output / 'out').write_bytes(b'previous')
            read = lambda: {p.name: p.read_bytes() for p in output.iterdir()}
            before = read()
            result = subprocess.run(args, capture_output=True, text=True, cwd=self.work, env={}, timeout=20)
            self.assertEqual(result.returncode, 1 if reject else 0, result.stderr[-500:])
            if reject:
                self.assertIn(reject, result.stderr)
                self.assertEqual(read(), before)
                if mode in ('--model', '--cost'):
                    self.assertFalse(result.stdout)
            else:
                files = read()
                self.assertEqual(set(files), set(expected))
                self.assertTrue(all(files.values()))
            return result.stdout + result.stderr

    def test_total_in_build_paths(self):
        for stem, proc in [('Pixel', 'pixel'), ('Stripe', 'stripe')]:
            self.assertIn(f'checked ArchTotalProof_{proc} by term', self.check(self.profile, root=stem))
        for mode in ('--assembly', '--assembly-set', '--proof-frame', '--model', '--cost'):
            self.check(self.profile, mode=mode)
        # A changed writer and matching new flow cannot satisfy Stripe's
        # independent obligation. The caller is checked first here.
        wrong = self.change('Pixel', 'store32 p color', 'store32 p p').replace(
            'write32 x1 (n 0x0) x2', 'write32 x1 (n 0x0) x1')
        for mode in ('--check', '--assembly', '--assembly-set', '--proof-frame', '--model', '--cost'):
            self.check(wrong, 'stripeCorrect failed type checking', mode)
        self.check(wrong, 'pixelCorrect failed type checking', root='Pixel')

    def test_shared_obligation_frame(self):
        # A large proof closure can have many more text bytes than name
        # bytes. Its complete job, not a fixed split, must fit in 1 MiB.
        pixel = (self.work / 'Pixel.form').read_text()
        memory = (self.work / 'Memory.form').read_text()
        row = self.module('Pixel', pixel)
        var = 'v' * 215
        pads = {}
        for i in range(8):
            name = f'Pad{i}'
            pads[name] = ''.join(f'def extraProofAlias{i}_{j} : Prop -> Prop := fun ({var} : Prop) => {var}\n'
                                 for j in range(259))
            (self.work / f'{name}.form').write_text(pads[name])

        def proposal(count, suffix=''):
            imports = list(pads)[:count]
            body = pixel.replace('import Memory\n', 'import Memory\n' +
                                 ''.join(f'import {name}\n' for name in imports)) + suffix
            (self.work / 'Pixel.form').write_text(body)
            closure = f'Pixel\0{body}\0Memory\0{memory}\0' + ''.join(f'{name}\0{pads[name]}\0' for name in imports)
            return self.profile.replace(row, f'module Pixel {digest(closure)}\n')

        self.assertIn('checked ArchTotalProof_pixel by term', self.check(proposal(7), root='Pixel'))
        self.check(proposal(7, 'theorem late : forall (P : Prop), P := fun (P : Prop) => P\n'),
                   'late failed type checking', root='Pixel', mode='--assembly')
        # Input sources fit. Copying all names into the frame a second time
        # crosses the combined bound and must not replace the old assembly.
        self.check(proposal(8), 'invalid or excessive architecture proof obligations',
                   root='Pixel', mode='--assembly')

    def test_actual_forward_peer_required(self):
        # Caller still sees the approved plan. Peer must actually realize it.
        stale = self.change('Pixel', 'p = p + 4', 'p = p + 8')
        self.check(stale, 'ArchFlow_pixel failed type checking', '--assembly-set')
        self.check(stale.replace('n 0x4', 'n 0x8'), 'stripeCorrect failed type checking')

    def test_backedge_must_progress(self):
        stalled = self.change('Stripe', 'count = count - 1', 'count = count - 0')
        self.check(stalled.replace('sat x2 (n 0x1)', 'sat x2 (n 0x0)'),
                   'stripeCorrect failed type checking', '--assembly-set')

    def test_actual_arguments(self):
        swapped = self.change('Stripe', 'call pixel p color', 'call pixel color p')
        self.check(swapped.replace('c1 x1 x3', 'c1 x3 x1'), 'stripeCorrect failed type checking')

    def test_roles_and_proof_are_mandatory(self):
        a = 'compose stripe Stripe stripeCorrect pixel\n'
        b = 'compose pixel OnePixel pixelCorrect\n'
        for bad in (self.profile.replace(b, ''), self.profile.replace(a, a * 2),
                    self.profile.replace(a, a.rstrip() + ' pixel\n'),
                    self.profile.replace('stripeCorrect pixel', 'stripeCorrect'),
                    self.profile.replace('stripeCorrect pixel', 'stripeCorrect stripe'),
                    self.profile.replace('stripeCorrect pixel', 'stripeCorrect @pixel'),
                    self.profile.replace('OnePixel pixelCorrect', 'OnePixel ArchTotal_pixel'),
                    self.profile.replace('flow pixel : write32', 'flow pixel : ArchBody_pixel'),
                    self.profile.replace('flow stripe : j1 x1 x2 x3', 'flow stripe namedPlan'),
                    self.profile.replace(b, b + 'cut pixel again : ret (n 0x0)\n')):
            with self.subTest(profile=bad):
                self.check(bad, 'invalid architecture composition')
        self.check(self.profile.replace('OnePixel pixelCorrect', 'OnePixel missing'),
                   'ArchTotalProof_pixel unknown term name')
        self.check(self.profile.replace('OnePixel pixelCorrect', 'OnePixel Test'),
                   'ArchTotalProof_pixel failed type checking')
        self.check(self.profile, 'invalid architecture composition', unverified=True)

    def test_circular_call_is_not_a_proof(self):
        source = 'system implements Model\nproc {} x\nx = call {} x\nreturn x\nend\n'
        profile = 'architecture 2\n'
        for name, peer in [('A', 'B'), ('B', 'A')]:
            profile += self.module(name, source.format(name, peer))
            profile += f'proc {name} 1 -----/----- {peer}\nflow {name} : c1 x1 ret\ncompose {name} Goal proof {peer}\n'
        self.check(profile, 'invalid architecture composition')

    def test_weak_peer_cannot_justify_strong_caller(self):
        # Both versions satisfy the same peer theorem: 1 maps to 1. Only
        # identity satisfies the consumer. Nothing is stale in either version.
        params = ('(V M : Type1) (n : Literal -> V) (add sub : V -> V -> V)\n'
                  '    (put : V -> V -> V -> M -> M) (x : V) (k : V -> M -> Prop) (m : M)')

        def witness(proc, arg):
            return f'''def Spec (f : ArchTotalSig_{proc}) : Prop :=
  forall {params}, k {arg} m ->
    run V M n add sub put (V -> (V -> M -> Prop) -> M -> Prop) (f V M) {arg} k m
theorem correct{proc} : Spec ArchTotal_{proc} :=
  fun {params} (h : k {arg} m) => h
'''
        header = 'import Memory\nsystem implements Model\n'
        a = self.module('A', header + 'proc relay x\nx = call peer x\nreturn x\nend\n' + witness('relay', 'x'))
        a += 'proc relay 1 -----/----- peer\nflow relay : c1 x1 (fun (y : V) => ret y)\ncompose relay Spec correctrelay peer\n'
        for value, term in [('x', 'x1'), ('1', '(n 0x1)')]:
            b = self.module('B', header + f'proc peer x\nreturn {value}\nend\n' + witness('peer', '(n 0x1)'))
            b += f'proc peer 1 -----/-----\nflow peer : ret {term}\ncompose peer Spec correctpeer\n'
            self.check('architecture 2\n' + b)
            for root in ('A', 'B'):
                self.check('architecture 2\n' + a + b,
                           'correctrelay failed type checking' if value == '1' else None, root=root)

    def test_shared_open_dependencies(self):
        # Both branches of the diamond inherit the exact same callback and
        # global. The parent theorem takes each only once, and uses both calls.
        profile = 'architecture 2\n'
        for proc, callees, body, plan, roles, result in [
            ('top', 'left right', 'x = call left x\nx = call right x',
             ' : c1 x1 (fun (v : V) => c2 v (fun (y : V) => ret y))', '@left @right',
             'cb x g (fun (y : V) => cb y g (fun (z : V) => k z))'),
            ('left', 'op', 'local a\na = addr name\nx = call op x a',
             ' name : c1 x1 g1 (fun (y : V) => ret y)', '-', 'cb x g (fun (y : V) => k y)'),
            ('right', 'op', 'local a\na = addr name\nx = call op x a',
             ' name : c1 x1 g1 (fun (y : V) => ret y)', '-', 'cb x g (fun (y : V) => k y)')]:
            params = '''(V M : Type1) (n : Literal -> V) (add sub : V -> V -> V) (put : V -> V -> V -> M -> M)
    (cb : V -> V -> (V -> M -> Prop) -> M -> Prop) (g x : V) (k : V -> M -> Prop) (m : M)'''
            text = f'''import Memory
system implements Model
proc {proc} x
{body}
return x
end
def Correct (f : ArchTotalSig_{proc}) : Prop :=
  forall {params}, {result} m ->
    run V M n add sub put ((V -> V -> (V -> M -> Prop) -> M -> Prop) -> V -> V -> (V -> M -> Prop) -> M -> Prop) (f V M) cb g x k m
theorem witness : Correct ArchTotal_{proc} := fun {params} (h : {result} m) => h
'''
            profile += self.module(proc, text)
            mask = '-----/--a--' if proc == 'top' else '--a--/--a--'
            profile += f'proc {proc} 1 {mask} {callees}\nflow {proc}{plan}\ncompose {proc} Correct witness {roles}\n'
        profile += self.module('Op', 'system implements Model\nstring name "a"\nproc op a b\nreturn b\nend\n')
        profile += 'proc op 2 -----/-----\nflow op : ret x2\n'
        self.check(profile)
        self.check(profile.replace('@left @right', 'left @right'), 'invalid architecture composition')
        self.check(profile.replace('@left @right', '@right @left'), 'invalid architecture composition')


if __name__ == '__main__':
    unittest.main(verbosity=2)
