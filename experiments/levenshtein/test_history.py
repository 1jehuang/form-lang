import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import lev_history as history


class HistoryTest(unittest.TestCase):
    def test_append_and_regression(self):
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / 'runs.jsonl'
            with patch.object(history, 'LOG', log):
                h = history.History('native')
                self.assertFalse(h.native('3 words, 3 pairs, sum 7'))
                for ms in [10, 8, 12]:
                    self.assertTrue(h.native(f'Form median {ms} ms, min 7 ms (n=31)'))
                rows = list(map(json.loads, log.read_text().splitlines()))
        self.assertEqual([r['median_ms'] for r in rows], [10, 8, 12])
        report = list(history.report(rows))
        self.assertIn('+20.00%\t+20.00%', report[1])
        self.assertIn('-50.00%\t-20.00%', report[2])

    def test_comparability(self):
        base = dict(utc='', commit=None, dirty=False, description='', name='Form',
                    protocol='native', affinity='1', input_sha256='abc', median_ms=10)
        for key in ('cpu', 'affinity', 'input_sha256', 'protocol', 'n', 'variant', 'phase', 'name'):
            with self.subTest(key=key):
                changed = dict(base, **{key: 'other'})
                self.assertIn('\t-\t-\t', list(history.report([base, changed]))[-1])


if __name__ == '__main__':
    unittest.main()
