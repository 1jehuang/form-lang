"""Positive and negative controls for the Form M55 pilot. All changes are private."""

import asyncio
import os
from pathlib import Path
import tempfile
import unittest

import image
from run import boot, check_result, MAIL, RAM, seed, STACK


def flip(data, index):
    changed = bytearray(data)
    changed[index] ^= 1
    return bytes(changed)


class BootTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(directory.cleanup)
        cls.work = Path(directory.name)
        cls.data = image.build(cls.work)
        cls.rows = list(image.ROW.iter_unpack((cls.work / 'Start.rows').read_bytes()))

    def test_actual_leaves_and_link(self):
        for stem, first, end in [('KernelReset', 2, 11), ('KernelDispatch', 17, 23)]:
            raw = (self.work / f'{stem}.rows').read_bytes()
            self.assertEqual(list(image.ROW.iter_unpack(raw)), self.rows[first:end])
        with tempfile.TemporaryDirectory(dir=self.work) as directory:
            fresh = Path(directory)
            self.assertEqual(image.build(fresh), self.data)
            for stem in ['KernelReset', 'KernelDispatch', 'Thumb', 'Start', 'Linked']:
                log = image.command(fresh / 'form', '--check', fresh / f'{stem}.form')
                if stem == 'Linked':
                    self.assertIn('checked linked_m55 by term', log)
            with self.assertRaisesRegex(FileExistsError, 'empty private'):
                image.build(fresh)

    def test_erased_and_weakened_claims(self):
        reset = (self.work / 'KernelReset.form').read_text()
        for stale in [reset.replace('P @image', 'P resetRaw'),
                      reset.replace('P (imageWords @image)', 'P resetRows'),
                      reset.replace('ResetContract (imageWords @image)', 'ResetContract resetTable'),
                      reset.split('theorem reset_contract')[0]]:
            with self.assertRaisesRegex(ValueError, 'claims|reset_contract'):
                image.leaf_evidence('reset', stale)

    def test_changed_kernel_and_changed_join(self):
        for stem, src, dst, claim in [('KernelDispatch', 'S T 0 2', 'S T 0 3', 'dispatch_raw_image'),
                                      ('Start', 'S L 1 4', 'S L 1 3', 'start_raw_image')]:
            original = (self.work / f'{stem}.form').read_text()
            self.assertEqual(original.count(src), 1)
            (self.work / 'Wrong.form').write_text(original.replace(src, dst))
            with self.assertRaisesRegex(ValueError, f'{claim} failed type checking'):
                image.emit(self.work, 'Wrong', [claim])
            self.assertFalse((self.work / 'Wrong.rows').exists())

    def test_link_rejects_bad_bytes(self):
        # SP, reset vector, call, loop branch, saved token, selected peer, return.
        for index in [1, 4, 70, 120, 150, 163, 176]:
            with self.subTest(index=index), self.assertRaisesRegex(ValueError, 'linked_m55 failed'):
                image.check_image(self.work, self.rows, flip(self.data, index))
        for stale in [self.data[:-1], self.data + b'\0']:
            with self.assertRaisesRegex(ValueError, '180|80 bytes'):
                image.check_image(self.work, self.rows, stale)

    def test_rejects_unsupported_lowering(self):
        for row in [(0, 5, 0, 0), (5, 0, 0, 0), (7, 1, 4, 0), (6, 2, 0, 25), (2, 0, 1, 2)]:
            with self.subTest(row=row), self.assertRaises(ValueError):
                image.slot(0, row)

    def test_mailbox_and_return_are_both_required(self):
        before = seed(91, 92)
        result = MAIL.pack(91, 92, 91, 92, 0, 0, 0xabababab, 0xcdcdcdcd)
        regs = (RAM, STACK, 0x49, 0x4a)
        check_result(before, result, regs)
        for index in range(8):
            with self.assertRaisesRegex(ValueError, 'wrong request'):
                check_result(before, flip(result, 4 * index), regs)
        for index in range(4):
            wrong = list(regs)
            wrong[index] ^= 1
            with self.assertRaisesRegex(ValueError, 'waiting caller'):
                check_result(before, result, tuple(wrong))

    def test_qemu_cold_starts(self):
        for request, peer in [(0, 0), (0, 0xffffffff), (1, 0), (0xffffffff, 1), (1, 0xffffffff)]:
            with self.subTest(request=request, peer=peer):
                asyncio.run(boot(self.work, self.data, seed(request, peer)))

    def test_qemu_cannot_pass_by_writing_then_hanging(self):
        # Deliberately damaged virtual fixture never enters the normal builder.
        # B . instead of BX LR, after both result stores. A timeout is not a pass.
        stalled = self.data[:-4] + bytes.fromhex('fee700bf')
        with self.assertRaises(TimeoutError):
            asyncio.run(boot(self.work, stalled, seed(33, 44), timeout=1))
        asyncio.run(boot(self.work, self.data, seed(44, 33)))


if __name__ == '__main__':
    unittest.main()
