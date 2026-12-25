"""RLIMIT_NOFILE source, flow and independent law rejection frames."""
import unittest

from test_corelimit import LimitFrames


class NoFileLimit(LimitFrames, unittest.TestCase):
    def test_repinned(self):
        self.check_repinned('Files', (
            ('Files', 'Owner', ('leader = load64 task 16', 'leader = load64 task 8'),
             ('let pair := lit PlatformHex10;', 'let pair := lit 0x8;')),
            ('Files', 'Owner', ('oldHard = 256', 'oldHard = 255'),
             ('(lit 0x100) (lit 0x100)', '(lit 0x100) (lit 0xff)')),
            ('Files_input', 'Pair', ('userOk src 16 0', 'userOk src 8 0'),
             ('probe src pair z', 'probe src (lit 0x8) z')),
            ('Files_input', 'Pair', ('if soft > hard', 'if soft > soft'),
             ('lt hard soft', 'lt soft soft')),
            ('Files_input', 'Pair', ('if hard > 256', 'if hard > 257'),
             ('lt (lit 0x100) hard', 'lt (lit 0x101) hard')),
            ('Files_input', 'Pair', ('if hard > oldHard', 'if soft > oldHard'),
             ('lt cap hard', 'lt cap soft')),
            ('Files_input', 'Pair', ('if uid == 0 goto commit', 'if uid == 1 goto commit'),
             ('eq uid z commit', 'eq uid one commit')),
            ('Files_input', 'Pair', ('store32 leader 1 FilesBank_valid', 'store32 leader 0 FilesBank_valid'),
             ('write32 g (lit 0x430) one', 'write32 g (lit 0x430) z')),
            ('Files_input', 'Pair', ('userOk dst 16 1', 'userOk dst 16 0'),
             ('probe dst pair one', 'probe dst pair z')),
            ('Files_input', 'Pair', ('store64 dst oldHard 8', 'store64 dst oldSoft 8'),
             ('write64 dst (lit PlatformHex8) cap', 'write64 dst (lit PlatformHex8) lo')),
        ))


if __name__ == '__main__':
    unittest.main()
