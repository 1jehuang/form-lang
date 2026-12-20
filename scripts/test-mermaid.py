#!/usr/bin/env python3
"""Exercise the actual Form generator, its proof obligations and the JSON boundary."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import mermaid as md

EXAMPLE = md.ROOT / 'examples/mermaid/retry.json'
CLI = [sys.executable, md.ROOT / 'scripts/mermaid.py']


class Mermaid(unittest.TestCase):
    def test_retry(self):
        expected = EXAMPLE.with_suffix('.mmd').read_bytes()
        direct = subprocess.check_output([md.FORM, '--eval', md.ROOT / 'FormLang/MermaidExample.form',
                                          'mdExample'], text=True)
        self.assertEqual(md.readback(direct).encode('ascii'), expected)
        self.assertEqual(subprocess.check_output([*CLI, EXAMPLE]), expected)
        self.assertEqual(subprocess.check_output(CLI, input=EXAMPLE.read_bytes()), expected)
        self.assertEqual(subprocess.check_output([*CLI, '-'], input=EXAMPLE.read_bytes()), expected)

    def test_defaults_and_alphabet(self):
        label = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ abcdefghijklmnopqrstuvwxyz 0123456789 !()+,-./=?'
        graph = {'nodes': [{'label': label}]}
        expected = f'flowchart TB\n  n0["{label}"]\n'
        self.assertEqual(md.generate(graph), expected)
        self.assertEqual(md.generate(dict(graph, direction='TD')), expected)
        self.assertEqual(md.generate(dict(graph, direction='BT')), expected.replace(' TB\n', ' BT\n'))

    def test_decimal_carry_and_order(self):
        # Long enough to cross several blocks of the checked byte literal.
        edge = {'from': 100, 'to': 10, 'label': 'Repeat'}
        graph = {'direction': 'RL', 'nodes': [{'label': 'Repeated label'}] * 101,
                 'edges': [edge, edge, {'from': 9, 'to': 9}, {'from': 0, 'to': 99}]}
        lines = md.generate(graph).splitlines()
        self.assertEqual(lines[0], 'flowchart RL')
        self.assertEqual(lines[1:102], [f'  n{i}["Repeated label"]' for i in range(101)])
        self.assertEqual(lines[102:], ['  n100 -->|"Repeat"| n10'] * 2 + ['  n9 --> n9', '  n0 --> n99'])

    def reject(self, data, reason):
        proc = subprocess.run(CLI, input=data, capture_output=True)
        self.assertNotEqual(proc.returncode, 0)
        self.assertEqual(proc.stdout, b'')
        self.assertIn(reason, proc.stderr)

    def test_form_rejects_entire_graph(self):
        self.reject(b'{"nodes":[]}', b'Form rejected')
        for src, dst in [(1, 0), (0, 1), (4095, 0)]:
            graph = {'nodes': [{'label': 'end'}], 'edges': [{'from': 0, 'to': 0}, {'from': src, 'to': dst}]}
            self.reject(json.dumps(graph).encode(), b'Form rejected')

    def test_input_boundary(self):
        self.reject(b'{"nodes":[],"nodes":[]}', b'duplicate JSON key')
        self.reject(b' ' * (md.SOURCE_LIMIT + 1), b'input exceeds')
        self.reject(b'{"nodes":[{"label":"' + b'A' * 5000 + b'"}]}', b'source budget')
        for label in ['', ' ', ' trailing', 'trailing ', 'two  spaces', 'x\ny', '"', '|', '%%', '<br>', 'é']:
            with self.subTest(label=label), self.assertRaises(ValueError):
                md.module({'nodes': [{'label': label}]})
        invalid = [{'direction': 'XX'}, {'unknown': 1}, {'nodes': [{'label': 'X', 'shape': 'xx'}]},
                   {'edges': [{'from': 0, 'to': 0, 'label': ''}]}]
        invalid.extend({'edges': [{'from': 0, 'to': x}]} for x in (False, 1.0, -1, '0', 4096))
        for extra in invalid:
            with self.subTest(fields=extra), self.assertRaises(ValueError):
                md.module({'nodes': [{'label': 'X'}], **extra})

    def test_pin_mismatch(self):
        with patch.object(md, 'FORM', EXAMPLE), self.assertRaisesRegex(ValueError, 'form.sha256'):
            md.generate(json.loads(EXAMPLE.read_bytes()))

    def test_readback_and_witness(self):
        for raw in ['', '(none (List MDByte))\nextra', 'c65',
                    '(some (List MDByte) (consL MDByte c65 (nilL MDByte)))\n']:
            with self.subTest(raw=raw), self.assertRaises(ValueError):
                md.readback(raw)
        # A valid diagram with one endpoint changed is not evidence for this input.
        wrong = EXAMPLE.with_suffix('.mmd').read_text().replace('n2 --> n1', 'n2 --> n0')
        graph = json.loads(EXAMPLE.read_bytes())
        with patch.object(md, 'readback', return_value=wrong):
            with self.assertRaisesRegex(ValueError, 'emitted failed'):
                md.generate(graph)
        with patch.object(md, 'witness', return_value='import Diagram\n'):
            with self.assertRaisesRegex(ValueError, 'missing proof'):
                md.generate(graph)

    def test_form_mutations(self):
        # A changed carry, relaxed bound or wrong destination must break the
        # corresponding general theorem, not just disagree with an example.
        cases = [('MermaidId', 'mdCons c48 carry', 'mdCons c49 carry', 'md_next'),
                 ('MermaidGraph', 'leb (succ (mdTo e)) size)\n', 'leb (mdTo e) size)\n', 'md_check_iff'),
                 ('Mermaid', 'mdWriteId (mdTo e)', 'mdWriteId (mdFrom e)', 'md_edge_line')]
        with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
            for name in md.MODULES:
                shutil.copy(md.ROOT / 'FormLang' / f'{name}.form', tmp)
            for name, old, new, theorem in cases:
                with self.subTest(theorem=theorem):
                    path = Path(tmp) / f'{name}.form'
                    source = path.read_text()
                    self.assertEqual(source.count(old), 1)
                    path.write_text(source.replace(old, new))
                    proc = subprocess.run([md.FORM, '--check', 'MermaidProof.form'], cwd=tmp,
                                          capture_output=True, text=True)
                    path.write_text(source)
                    self.assertNotEqual(proc.returncode, 0)
                    self.assertIn(f'declaration {theorem} failed type checking', proc.stderr)


if __name__ == '__main__':
    unittest.main()
