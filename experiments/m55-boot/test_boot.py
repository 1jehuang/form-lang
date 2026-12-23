"""Positive and negative controls for the Form M55 pilot. All changes are private."""

import asyncio
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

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
            for stem in ['KernelReset', 'KernelDispatch', 'Thumb', 'Execute', 'Start', 'Linked']:
                log = image.command(fresh / 'form', '--check', fresh / f'{stem}.form')
                if stem == 'Linked':
                    for claim in ['linked_m55', 'executed_m55', 'certified_m55']:
                        self.assertEqual(log.count(f'checked {claim} by term'), 1)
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

    def test_execution_independent_of_byte_equality(self):
        # Ask only for the execution proof. A link failure must not be the
        # reason the checker rejects any of these altered *instructions*.
        root = self.work / 'Body.form'

        def check(data):
            root.write_text('import Execute\n' + image.quote_image(data) + image.EXECUTION)
            return image.command(self.work / 'form', '--check', root)

        self.assertIn('checked executed_m55 by term', check(self.data))
        changes = [
            (0x54, '03'),        # leave the fourth private word stale
            (0x6a, '08'),        # invalid loop exit
            (0x7c, '01'),        # store into the peer input
            (0x80, '02'),        # read outside the two inputs
            (0x84, '01'),        # use the peer as the request
            (0x8c, '06'),        # overwrite a guard
            (0xa0, '4cf82320'),  # select local despite a ready peer
            (0xa8, '4cf82340'),  # select zero instead of local
            (0xa4, '704700bf'),  # return early after the right result
            (0xac, '002500bf'),  # same fallthrough and RAM, one extra instruction
            (0xac, '5cf82140'),  # extra peer read, same count, return and RAM
            (0xac, '4cf82020'),  # repeat the request store, same count, return and RAM
        ]
        for pc, replacement in changes:
            changed = bytearray(self.data)
            edit = bytes.fromhex(replacement)
            changed[pc:pc + len(edit)] = edit
            with self.subTest(pc=hex(pc), edit=replacement), self.assertRaisesRegex(
                    ValueError, 'executed_m55 failed type checking'):
                check(changed)

    def test_matching_bad_encoder_still_cannot_pass(self):
        # BX LR -> B . in *both* the reference encoder and the bytes.
        # The byte theorem now holds, but the same build must not certify it.
        with tempfile.TemporaryDirectory(dir=self.work) as directory:
            work = Path(directory)
            image.stage(work)
            rows = image.start(work)
            encoder = work / 'Thumb.form'
            encoder.write_text(encoder.read_text().replace('mQuote 112 71', 'mQuote 254 231'))
            stalled = self.data[:-4] + bytes.fromhex('fee700bf')
            with self.assertRaisesRegex(ValueError, 'executed_m55 failed type checking'):
                image.check_image(work, rows, stalled)
            self.assertFalse((work / 'Linked.rows').exists())

    def test_erased_execution_evidence(self):
        trivial = 'theorem executed_m55 : Eq NList loaded loaded := refl NList loaded\n'
        with patch.object(image, 'EXECUTION', trivial), self.assertRaisesRegex(
                ValueError, 'certified_m55 failed type checking'):
            image.check_image(self.work, self.rows, self.data)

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
