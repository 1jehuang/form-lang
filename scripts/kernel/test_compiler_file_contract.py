"""Reject stale compiler-file bounds without booting or assembling a kernel.

As in test_scratch_contract, the normal build checks the positive profile.
Only the changed closure is repinned. No law or contract footer is edited.
"""
import os
from pathlib import Path
import re
import shutil
import tempfile
import unittest

from test_scratch_contract import check

HERE = Path(__file__).resolve().parent

# Module, cut, implementation mutation and optional matching plan mutation.
# Keep the query but ignore its result: even an unchanged call graph must fail.
CASES = (
    ('Fd', 'fdResize', 'if size > limit goto large', 'if size > FD_LIMIT goto large',
     ('SlotFlow', 'lt limit size (ret', 'lt (lit 0x4000000) size (ret', 'FdResizeDenied')),
    ('Fd', 'fdResize_grow', 'if cap <= limit goto grow', 'if cap <= FD_LIMIT goto grow', None),
    ('Fd', 'fdResize_grow', 'cap = limit\nalloc:', 'cap = FD_LIMIT\nalloc:',
     ('SlotFlow', '(reserve limit)', '(reserve (lit 0x4000000))', 'FdGrowthCharge')),
    ('Storage', 'storageCopy_bounded', 'limit = limit - y', 'limit = 67108864 - y',
     ('StorageFlow', 'let room := sat bound y', 'let room := sat (lit 0x4000000) y',
      'StorageCopyLimitChecked')),
    ('Storage', 'storageExtend', 'room = room - off', 'room = 67108864 - off',
     ('StorageFlow', 'lt (sat bound off) len (reject', 'lt (sat (lit 0x4000000) off) len (reject',
      'StoragePreservesExtent')),
    ('Device', 'fdTransfer_checksize', 'if off >= tmp goto large', 'if off >= 67108864 goto large', None),
    ('Device', 'fdTransfer_checksize', 'tmp = tmp - off', 'tmp = 67108864 - off', None),
    ('Pipe', 'pipeMove_sealedTarget', 'room = room - y', 'room = 67108864 - y',
     ('PipeFlow', 'let room48 := sat bound y', 'let room48 := sat (lit 0x4000000) y', 'PipeSealed')),
)


class CompilerFileContract(unittest.TestCase):
    def test_bounds(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            work = Path(tmp)
            for path in HERE.glob('*.form'):
                shutil.copyfile(path, work / path.name)
            profile = work / 'Architecture.form'
            pinned = profile.read_bytes()
            for module, segment, before, after, pair in CASES:
                for paired in ([False, True] if pair else [False]):
                    with self.subTest(segment=segment, change=after, paired=paired):
                        target = 'ArchFlow_' + segment
                        source = work / (module + '.form')
                        edits = [(source, before, after)]
                        root = module
                        if paired:
                            plan, old, new, target = pair
                            edits.append((work / (plan + '.form'), old, new))
                            # Device imports the independent grow law over SlotFlow.
                            if target == 'FdGrowthCharge':
                                root = 'Device'
                        try:
                            for path, old, new in edits:
                                text = (HERE / path.name).read_text()
                                self.assertEqual(text.count(old), 1, old)
                                path.write_text(text.replace(old, new))
                            source = work / (root + '.form')
                            stale = check(work, source)
                            digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                                  rb'([0-9a-f]{64})\n', stale)
                            self.assertIsNotNone(digest, stale)
                            prefix = b'module ' + root.encode() + b' '
                            changed, n = re.subn(rb'(?m)^' + prefix + rb'[0-9a-f]{64}$',
                                                 prefix + digest[1], pinned)
                            self.assertEqual(n, 1)
                            self.assertNotEqual(changed, pinned)
                            profile.write_bytes(changed)
                            self.assertEqual(check(work, source),
                                             f'declaration {target} failed type checking\n'.encode())
                        finally:
                            profile.write_bytes(pinned)
                            for path, _, _ in edits:
                                shutil.copyfile(HERE / path.name, path)


if __name__ == '__main__':
    unittest.main()
