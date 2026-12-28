#!/usr/bin/env python3
"""Native checked work reports across system modules."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / 'examples/flow/composed'
TWICE = ('proc twice x\nx = call bump x\nx = call bump x\nreturn x\nend',
         'proc twice 1 -----/----- bump\n'
         'flow twice : c1 x1 (fun (y : V) => c1 y (fun (z : V) => ret z))')
BUMP = ('proc bump x\nx = x + 1\nreturn x\nend',
        'proc bump 1 -----/-----\nflow bump : ret (plus x1 (n 0x1))')


class Work(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)

    def seal(self, **modules):
        # Import-free fixtures. Refresh both seals to reach proof checking.
        model = 'architecture 2\n'
        for name, (body, contract) in modules.items():
            source = f'system implements Model\n{body}\n'
            (self.work / f'{name}.form').write_text(source)
            digest = sha256(f'{name}\0{source}\0'.encode()).hexdigest()
            model += f'module {name} {digest}\n{contract}\n'
        (self.work / 'Model.form').write_text(model)
        return '2:' + sha256(model.encode()).hexdigest() + ' ' + ' '.join(modules)

    def cost(self, pin=None, reject=None, root='A', mode='--cost'):
        args = ['--architecture', pin] if pin else []
        run = subprocess.run([compiler, mode, *args, self.work / f'{root}.form'],
                             cwd=self.work, env={}, capture_output=True, text=True, timeout=30)
        log = run.stdout + run.stderr
        self.assertEqual(run.returncode, 0 if reject is None else 1, log)
        if reject is not None:
            self.assertIn(reject, log)
            self.assertNotIn('instructions=', log)
        return run.stdout.splitlines()

    def test_composed(self):
        source = (EXAMPLE / 'Composed.form').read_text().split('\n', 1)[1].rstrip('\n')
        model = (EXAMPLE / 'Model.form').read_text().split('\n', 2)[2].rstrip('\n')
        pin = self.seal(Composed=(source, model))
        self.assertEqual((self.work / 'Model.form').read_bytes(), (EXAMPLE / 'Model.form').read_bytes())
        self.assertIn('checked composedPrice by term', self.cost(pin, root='Composed', mode='--check'))
        lines = self.cost(pin, root='Composed')
        # bill4 + bill7 on exit, bill19 per repeat including bump.
        self.assertIn('work count instructions=11+19*k local_frame_bytes=16 stack_bytes=64 repeat=2:next', lines)
        self.assertIn('row 2 instructions=4 next=3 branch=5 ops=kcDI effects=riiq', lines)
        self.assertIn('row 3 instructions=3 call=bump next=4 ops=SCm effects=rcw', lines)
        self.assertIn('row 4 instructions=1 branch=1 ops=H effects=j', lines)
        self.assertIn('row 1 instructions=0 next=2 ops=- effects=-', lines)
        changed = source.replace('x = x + 1', 'x = x\nx = x + 1')
        self.cost(self.seal(Composed=(changed, model)), 'composedPrice failed type checking', root='Composed')

    def test_operator_and_slot(self):
        pick = ('proc pick x y\nreturn x\nend',
                'proc pick 2 -----/-----\nflow pick : ret x1')
        for name, (body, contract), old, new, row in [
                ('bump', BUMP, '+ 1', '- 1', 'row 1 instructions=4 next=2 ops=kcAm effects=riiw'),
                ('bump', BUMP, ' + 1', '', 'row 1 instructions=4 next=2 ops=kcAm effects=riiw'),
                ('pick', pick, 'return x', 'return y', 'row 0 instructions=5 next=1 ops=xQzUX effects=pisww')]:
            with self.subTest(name=name, new=new):
                pin = self.seal(A=(body, contract))
                original = self.cost(pin)
                self.assertIn(row, original)
                # Re-seal the changed source, but keep its stale flow equation.
                altered = self.seal(A=(body.replace(old, new), contract))
                self.cost(pin, '')
                self.cost(altered, f'ArchFlow_{name} failed type checking')
                self.assertEqual(original, self.cost(self.seal(A=(body, contract))))

    def test_peer(self):
        pin = self.seal(A=TWICE, B=BUMP)
        full = self.cost(pin)
        self.assertEqual(self.cost(), full)
        self.assertFalse(any(line.startswith('external ') for line in full))
        self.assertIn('work bump instructions=11 local_frame_bytes=16 stack_bytes=32', full)
        self.assertIn('work twice instructions=35 local_frame_bytes=16 stack_bytes=64', full)
        self.cost(pin.replace(' A B', ' B A'), '')
        peer = self.work / 'B.form'
        peer.unlink()
        self.cost(reject='')
        self.cost(pin, '')
        # Same flow, extra copy. Count both visits but only one nested frame.
        extra = BUMP[0].replace('return x', 'x = x\nreturn x')
        pin = self.seal(A=TWICE, B=(extra, BUMP[1]))
        updated = self.cost(pin)
        self.assertEqual(self.cost(), updated)
        self.assertIn('work bump instructions=13 local_frame_bytes=16 stack_bytes=32', updated)
        self.assertIn('work twice instructions=39 local_frame_bytes=16 stack_bytes=64', updated)
        peer.write_text(peer.read_text().replace('+ 1', '+ 2'))
        self.cost(pin, '')
        self.cost(reject='')
        stale = (BUMP[0].replace('+ 1', '+ 2'), BUMP[1])
        self.cost(self.seal(A=TWICE, B=stale), 'ArchFlow_bump failed type checking')
        wrong = (TWICE[0].replace('call bump x', 'call bump x x'), TWICE[1])
        self.cost(self.seal(A=wrong, B=BUMP), '')

    def test_unused_peer(self):
        unused = tuple(part.replace('bump', 'unused') for part in BUMP)
        pin = self.seal(A=TWICE, B=BUMP, C=unused)
        lines = self.cost(pin)
        self.assertEqual(self.cost(), lines)
        self.assertIn('work unused instructions=11 local_frame_bytes=16 stack_bytes=32', lines)
        self.cost('2:' + '0' * 64 + ' A B C', '')
        peer = self.work / 'C.form'
        original = peer.read_text()
        peer.write_text(original.replace('return x', 'x = x\nreturn x'))
        self.cost(reject='')
        self.cost(pin, '')
        peer.write_text(original)
        self.assertEqual(self.cost(), lines)

    def test_profile_closure(self):
        # C is neither imported nor called. Its extra proof distinguishes its
        # binary action frame even from B, whose procedure has the same shape.
        unused = (BUMP[0].replace('bump', 'unused') +
                  '\ntheorem identity (P : Prop) (h : P) : P := h',
                  BUMP[1].replace('bump', 'unused') +
                  '\nlaw identity : forall (P : Prop), P -> P')
        modules = dict(A=TWICE, B=BUMP, C=unused)
        batch = self.work / 'batch'
        batch.mkdir()

        def invoke(mode, pin, root='A', reject=None, flags=()):
            output = {'--assembly-set': batch, '--assembly': self.work / 'direct.s',
                      '--proof-frame': self.work / 'frame'}.get(mode)
            args = [compiler, mode]
            if pin:
                args.extend(['--architecture', pin])
            args.extend(flags)
            args.append(self.work / f'{root}.form')
            if output:
                args.append(output)
            run = subprocess.run(args, cwd=self.work, env={}, capture_output=True, timeout=30)
            self.assertEqual(run.returncode, int(reject is not None), (mode, run.stderr))
            if reject is not None:
                self.assertIn(reject, run.stderr)
                # Proof receipts may precede failure, never a report or artifact.
                self.assertNotIn(b'target=', run.stdout)
                if output == batch:
                    self.assertEqual(list(batch.iterdir()), [])
                elif output:
                    self.assertFalse(output.exists())
            elif output and output != batch:
                data = output.read_bytes()
                output.unlink()
                self.assertTrue(data)
                return data
            return run.stdout

        def reject_profile(pin, diagnostic=b''):
            for mode in ('--assembly-set', '--assembly', '--check', '--cost', '--proof-frame'):
                with self.subTest(mode=mode, diagnostic=diagnostic):
                    invoke(mode, pin, reject=diagnostic)

        # Reference frames assume deterministic encoding independent of
        # unrelated modules. A needs B, whereas B and C stand alone.
        frames = {name: invoke('--proof-frame', self.seal(**profile), name)
                  for name, profile in [('A', dict(A=TWICE, B=BUMP)),
                                        ('B', dict(B=BUMP)), ('C', dict(C=unused))]}
        self.assertEqual(len(set(frames.values())), 3)
        # Unlike the multi-module report, a singleton includes source spans.
        single = self.seal(B=BUMP)
        single_log = invoke('--assembly-set', single, 'B')
        self.assertEqual((batch / 'B.s').read_bytes(), invoke('--assembly', single, 'B'))
        (batch / 'B.s').unlink()
        single_cost = invoke('--cost', single, 'B')
        self.assertIn(b'x = x + 1', single_cost)
        self.assertTrue(single_log.endswith(single_cost))
        pin = self.seal(**modules)

        def accept():
            log = invoke('--assembly-set', pin)
            self.assertEqual({p.name for p in batch.iterdir()}, {'A.s', 'B.s', 'C.s'})
            for name in modules:
                path = batch / f'{name}.s'
                self.assertEqual(path.read_bytes(), invoke('--assembly', pin, name))
                path.unlink()
                self.assertEqual(frames[name], invoke('--proof-frame', pin, name))
            invoke('--check', pin)
            return log, invoke('--cost', pin)

        original = accept()
        invoke('--assembly-set', None, reject=b'usage:')
        invoke('--assembly-set', pin, flags=('--unverified',), reject=b'usage:')
        reject_profile(pin.removesuffix(' C'))
        peer = self.work / 'C.form'
        peer.write_text(peer.read_text().replace('return x', 'x = x\nreturn x'))
        reject_profile(pin)
        peer.unlink()
        reject_profile(pin, b'could not read regular source file')
        for old, new, error in [('+ 1', '+ 2', b'ArchFlow_unused'), (':= h', ':= P', b'identity')]:
            body = unused[0].replace(old, new)
            altered = self.seal(A=TWICE, B=BUMP, C=(body, unused[1]))
            reject_profile(altered, error + b' failed type checking')
        self.assertEqual(pin, self.seal(**modules))
        self.assertEqual(original, accept())
        log, report = original
        self.assertTrue(report.startswith(b'target=x86-64-system'))
        receipts, marker, tail = log.partition(b'target=')
        self.assertEqual(marker + tail, report)
        for proc in (b'twice', b'bump', b'unused'):
            self.assertIn(b'checked ArchFlow_' + proc + b' by term', receipts.splitlines())

    def test_branch(self):
        body = 'proc choose x\nif x == 0 goto done\nx = call bump x\ndone:\nreturn x\nend'
        model = ('proc choose 1 -----/----- bump\n'
                 'flow choose : eq x1 (n 0x0) (ret x1) (c1 x1 (fun (z : V) => ret z))')
        lines = self.cost(self.seal(A=(body, model), B=BUMP))
        self.assertIn('work choose instructions=11..25 local_frame_bytes=16 stack_bytes=64', lines)
        self.assertIn('row 1 instructions=4 next=2 branch=3 ops=kcDI effects=riiq', lines)
        # Same cost and effects, but jb must not inherit je's operation tape.
        changed = body.replace('==', '<')
        self.cost(self.seal(A=(changed, model), B=BUMP), 'ArchFlow_choose failed type checking')
        updated = self.cost(self.seal(A=(changed, model.replace(': eq ', ': lt ')), B=BUMP))
        self.assertEqual(updated, [line.replace('ops=kcDI', 'ops=kcDK') for line in lines])
        self.assertEqual(lines, self.cost(self.seal(A=(body, model), B=BUMP)))

    def test_cycles(self):
        body = 'proc rec x\nloop:\nif x == 0 goto done\nx = call rec x\ngoto loop\ndone:\nreturn x\nend'
        model = ('proc rec 1 -----/----- rec\nflow rec : j1 x1\n'
                 'cut rec loop x : eq x1 (n 0x0) (ret x1) (c1 x1 (fun (z : V) => j1 z))')
        lines = self.cost(self.seal(A=(body, model)))
        self.assertIn('work rec instructions=symbolic local_frame_bytes=16 stack_bytes=symbolic', lines)
        # A second way around the loop with a different price.
        body = body.replace('x = call rec x', 'if x == 1 goto loop\nx = x + 1')
        model = model.replace('/----- rec', '/-----').replace(
            '(c1 x1 (fun (z : V) => j1 z))', '(eq x1 (n 0x1) (j1 x1) (j1 (plus x1 (n 0x1))))')
        lines = self.cost(self.seal(A=(body, model)))
        self.assertIn('work rec instructions=symbolic local_frame_bytes=16 stack_bytes=32', lines)

    def test_raw(self):
        raw = ('machine .text\nmachine .globl fk_1_bump\nmachine fk_1_bump:\nmachine ret\n'
               'theorem identity (P : Prop) (h : P) : P := h',
               'trust bump 1 assume ArchReady ArchNone ArchAll ArchAny ArchAny\n'
               'law identity : forall (P : Prop), P -> P')
        caller = (TWICE[0], TWICE[1].replace('/-----', '/rwadm'))
        error = 'invalid, cyclic or excessive architecture flow'
        self.cost(self.seal(A=caller, B=raw), error)
        self.cost(reject=error)

        example = ROOT / 'examples/levenshtein'
        body = (example / 'Vertical.form').read_text().split('\n', 1)[1].rstrip('\n')
        model = (example / 'VerticalBounds.form').read_text().split('\n', 2)[2].rstrip('\n')
        assembly = ''.join(line[8:] for line in body.splitlines(True) if line.startswith('machine '))
        digest = sha256(assembly.encode()).hexdigest()
        pin = self.seal(Vertical=(body, model))
        lines = self.cost(pin, root='Vertical')
        self.assertIn(f'machine module=1 sha256={digest} effects=iiiYt', lines)
        self.assertIn('raw vertical module=1 pc=0', lines)
        self.assertEqual(self.cost(root='Vertical'), lines)
        changed = body.replace('(%rdi)', '(%rsi)')
        self.cost(self.seal(Vertical=(changed, model)), error, root='Vertical')
        self.cost(root='Vertical', reject=error)
        self.assertEqual(self.cost(self.seal(Vertical=(body, model)), root='Vertical'), lines)


if __name__ == '__main__':
    compiler = Path(sys.argv.pop(1)).resolve() if len(sys.argv) > 1 else ROOT / 'form'
    unittest.main()
