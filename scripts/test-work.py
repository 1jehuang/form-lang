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
        self.assertIn('row 2 instructions=4 next=3 branch=5', lines)
        self.assertIn('row 3 instructions=3 call=bump next=4', lines)
        self.assertIn('row 4 instructions=1 branch=1', lines)
        changed = source.replace('x = x + 1', 'x = x\nx = x + 1')
        self.cost(self.seal(Composed=(changed, model)), 'composedPrice failed type checking', root='Composed')

    def test_peer(self):
        pin = self.seal(A=TWICE, B=BUMP)
        partial = self.cost()
        self.assertIn('external bump unpriced', partial)
        self.assertIn('work twice instructions=symbolic local_frame_bytes=16 stack_bytes=symbolic', partial)
        full = self.cost(pin)
        self.assertIn('work bump instructions=11 local_frame_bytes=16 stack_bytes=32', full)
        self.assertIn('work twice instructions=35 local_frame_bytes=16 stack_bytes=64', full)
        self.cost(pin.replace(' A B', ' B A'), '')
        peer = self.work / 'B.form'
        peer.unlink()
        self.cost(pin, '')
        # Same flow, extra copy. Count both visits but only one nested frame.
        extra = BUMP[0].replace('return x', 'x = x\nreturn x')
        pin = self.seal(A=TWICE, B=(extra, BUMP[1]))
        updated = self.cost(pin)
        self.assertIn('work bump instructions=13 local_frame_bytes=16 stack_bytes=32', updated)
        self.assertIn('work twice instructions=39 local_frame_bytes=16 stack_bytes=64', updated)
        peer.write_text(peer.read_text().replace('+ 1', '+ 2'))
        self.cost(pin, '')
        stale = (BUMP[0].replace('+ 1', '+ 2'), BUMP[1])
        self.cost(self.seal(A=TWICE, B=stale), 'ArchFlow_bump failed type checking')
        wrong = (TWICE[0].replace('call bump x', 'call bump x x'), TWICE[1])
        self.cost(self.seal(A=wrong, B=BUMP), '')

    def test_branch(self):
        body = 'proc choose x\nif x == 0 goto done\nx = call bump x\ndone:\nreturn x\nend'
        model = ('proc choose 1 -----/----- bump\n'
                 'flow choose : eq x1 (n 0x0) (ret x1) (c1 x1 (fun (z : V) => ret z))')
        lines = self.cost(self.seal(A=(body, model), B=BUMP))
        self.assertIn('work choose instructions=11..25 local_frame_bytes=16 stack_bytes=64', lines)
        self.assertIn('row 1 instructions=4 next=2 branch=3', lines)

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
               'trust bump 1\nlaw identity : forall (P : Prop), P -> P')
        caller = (TWICE[0], TWICE[1].replace('/-----', '/rwadm'))
        lines = self.cost(self.seal(A=caller, B=raw))
        self.assertIn('raw bump unpriced', lines)
        self.assertIn('work twice instructions=symbolic local_frame_bytes=16 stack_bytes=symbolic', lines)


if __name__ == '__main__':
    compiler = Path(sys.argv.pop(1)).resolve() if len(sys.argv) > 1 else ROOT / 'form'
    unittest.main()
