"""Video eligibility must compare complete leaderboard sessions, not trials."""
import json
from pathlib import Path
import unittest
from unittest.mock import patch
from tempfile import TemporaryDirectory

from archive_race import archive, paired_gain, record_run


class RecordRaceTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with (Path(__file__).resolve().parents[1]/'history.jsonl').open() as f:
            cls.base = [r for r in map(json.loads, f) if r['run'] == 'bd8a5b7d689949a58a3f683391ef1c6b']

    def session(self, name, scale=1, cpu='3'):
        rows = [dict(r, run=name, utc=name, affinity=cpu) for r in self.base]
        for r in rows:
            if r['protocol'] == 'native' and r['name'].endswith('AVX2 Myers') and not r['name'].startswith('C++'):
                r['median_ms'] *= scale
        return rows

    def test_only_improvements_on_same_core(self):
        first = self.session('a')
        self.assertIsNone(record_run(first+self.session('b'), 'b'))
        self.assertIsNone(record_run(first+self.session('b', 1.1), 'b'))
        self.assertIsNotNone(record_run(first+self.session('b', 0.9), 'b'))
        self.assertIsNotNone(record_run(first+self.session('b', 1.1, '1'), 'b'))
        with self.assertRaises(ValueError):
            record_run(first+self.session('b', 0.9)[:-1], 'b')

    def test_paired_gain_requires_three_wins(self):
        main = self.session('a')
        control = [dict(main[0], run='b', protocol='--quads', n=51, validation='pairwise DP',
                        name='hybrid '+kind, median_ms=ms)
                   for kind, ms in [('triple', 1), ('quad', .9), ('quad', .9), ('triple', 1)] * 3]
        self.assertAlmostEqual(paired_gain(main+control, 'a', 'b')[0], 10)
        control[1]['median_ms'] = 1.2
        self.assertIsNone(paired_gain(main+control, 'a', 'b'))
        control[1]['affinity'] = '1'
        with self.assertRaises(ValueError):
            paired_gain(main+control, 'a', 'b')

    def test_alphabet_requires_four_wins(self):
        main = self.session('a')
        control = [dict(main[0], run='b', protocol='--alphabet', n=51, validation='pairwise DP',
                        name=name, median_ms=ms)
                   for name, ms in [('myers',1),('alphabet',.9),('alphabet',.9),('myers',1)]*4]
        self.assertAlmostEqual(paired_gain(main+control,'a','b')[0],10)
        control[-2]['median_ms'] = 1.2
        self.assertIsNone(paired_gain(main+control,'a','b'))

    def test_stagger_requires_four_wins(self):
        main = self.session('a')
        control = [dict(main[0], run='b', protocol='--stagger', n=51, validation='pairwise DP',
                        name=name, median_ms=ms)
                   for name, ms in [('equal-only',1),('stagger',.9),('stagger',.9),('equal-only',1)]*4]
        self.assertAlmostEqual(paired_gain(main+control,'a','b')[0],10)
        control[-2]['median_ms'] = 1.2
        self.assertIsNone(paired_gain(main+control,'a','b'))

    def test_slide_requires_four_wins(self):
        main = self.session('a')
        control = [dict(main[0], run='b', protocol='--slide', n=51, validation='pairwise DP',
                        name=name, median_ms=ms)
                   for name, ms in [('right-only',1),('slide',.9),('slide',.9),('right-only',1)]*4]
        self.assertAlmostEqual(paired_gain(main+control,'a','b')[0],10)
        control[-2]['median_ms'] = 1.2
        self.assertIsNone(paired_gain(main+control,'a','b'))

    def test_fusion_requires_four_wins(self):
        main = self.session('a')
        control = [dict(main[0], run='b', protocol='--fusion', n=51, validation='pairwise DP',
                        name=name, median_ms=ms)
                   for name, ms in [('unfused',1),('fused',.9),('fused',.9),('unfused',1)]*4]
        self.assertAlmostEqual(paired_gain(main+control,'a','b')[0],10)
        control[-2]['median_ms'] = 1.2
        self.assertIsNone(paired_gain(main+control,'a','b'))

    def test_windows_requires_four_wins(self):
        main = self.session('a')
        control = [dict(main[0], run='b', protocol='--windows', n=51, validation='pairwise DP',
                        name=name, median_ms=ms)
                   for name, ms in [('triangular',1),('windows',.9),('windows',.9),('triangular',1)]*4]
        self.assertAlmostEqual(paired_gain(main+control,'a','b')[0],10)
        control[-2]['median_ms'] = 1.2
        self.assertIsNone(paired_gain(main+control,'a','b'))

    def test_corridor_requires_four_wins(self):
        main = self.session('a')
        control = [dict(main[0], run='b', protocol='--corridor', n=51, validation='pairwise DP',
                        name=name, median_ms=ms)
                   for name, ms in [('full',1),('corridor',.9),('corridor',.9),('full',1)]*4]
        self.assertAlmostEqual(paired_gain(main+control,'a','b')[0],10)
        control[-2]['median_ms'] = 1.2
        self.assertIsNone(paired_gain(main+control,'a','b'))

    def test_retry_does_not_overwrite(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            log = root/'test.jsonl'
            log.write_text(''.join(json.dumps(r)+'\n' for r in self.session('a')))
            def render(movie, *_):
                movie.write_bytes(b'first')
            with patch('archive_race.LOG', log), patch('bounce.render', side_effect=render) as renderer, \
                 patch('archive_race.subprocess.check_output', return_value='960'):
                archive('a', root)
                archive('a', root)
                renderer.assert_called_once()
                self.assertEqual(next(root.glob('*.mp4')).read_bytes(), b'first')


if __name__ == '__main__':
    unittest.main()
