"""Repin matching socketpair producers and plans, leaving the layout laws fixed."""
import unittest

from test_pairstamp import check_repinned


class PairLease(unittest.TestCase):
    def test_repinned(self):
        cases = [
            ('PairStorage', 'kAlloc 266432', 'kAlloc 266416',
             'alloc (lit 0x410c0)', 'alloc (lit 0x410b0)'),
            ('PairReset', 'r = r + 131096', 'r = r + 131088',
             'plus ring (lit 0x20018)', 'plus ring (lit 0x20010)'),
            ('PairStorage', 'kAlloc 266432', 'kAlloc 266400',
             'alloc (lit 0x410c0)', 'alloc (lit 0x410a0)'),
            ('PairReset', 'r = r + 131096', 'r = r + 131080',
             'plus ring (lit 0x20018)', 'plus ring (lit 0x20008)'),
        ]
        for endpoint, ring in [('p', 'ring'), ('q', 'peerRing')]:
            prefix = f'store64 {endpoint} r 56\nstore64 r 0 65536\nstore64 r '
            plan = f'write64 {ring} (lit 0x20008) z'
            for value, offset, word in [('1', '131080', '(lit 0x1)'), ('0', '131072', 'z')]:
                cases.append(('PairReset', prefix + '0 131080', prefix + value + ' ' + offset,
                              plan, f'write64 {ring} (lit {int(offset):#x}) {word}'))
            prefix += '0 131080\nstore64 r '
            plan = f'write64 {ring} (lit 0x20010) z'
            for value, offset, word in [('1', '131088', '(lit 0x1)'), ('0', '131080', 'z')]:
                cases.append(('PairReset', prefix + '0 131088', prefix + value + ' ' + offset,
                              plan, f'write64 {ring} (lit {int(offset):#x}) {word}'))
        check_repinned(self, cases, [('Local', 'ChannelFlow')])


if __name__ == '__main__':
    unittest.main()
