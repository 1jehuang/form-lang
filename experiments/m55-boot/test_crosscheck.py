"""Synthetic observations only. No build, emulator or executable input."""

import unittest

from crosscheck import check_trace, FRAME
from run import MAIL, RAM, seed, STACK


IMAGE = bytes(range(180))
EMPTY, LOCAL, PEER = (0, 17), (37, 0), (41, 0xffffffff)


def observations(case=PEER):
    # Hex PCs (not instructions). Generate register changes by step number.
    request, peer = case
    pcs = bytes.fromhex('50 52 54 56 58 5a 5c 5e 60 62 64 66')
    pcs += bytes.fromhex('68 6a 6c 70 72 74 76 78') * 4
    pcs += bytes.fromhex('68 6a 7c 7e 80 82 84 86 88 8c 8e 90 92')
    pcs += bytes.fromhex({EMPTY: '', LOCAL: '94 98 9c 9e a8 ac', PEER: '94 98 9c 9e a0 a4 ac'}[case])
    words = list(MAIL.unpack(seed(*case)))
    regs = [*range(101, 113), RAM, STACK, 0x49]
    writes = {0: (0, 2), 2: (1, 4), 4: (4, 1), 6: (5, 0), 8: (6, 4), 10: (7, 2),
              46: (0, 2), 48: (1, 1), 50: (2, 0), 52: (2, request), 53: (3, 3)}
    frames = []
    for i, pc in enumerate(pcs + bytes.fromhex('b0 48')):
        frames.append([*regs, pc, i + 2, IMAGE, MAIL.pack(*words)])
        if i in writes:
            reg, value = writes[i]
            regs[reg] = value
        elif i in (14, 22, 30, 38):
            words[regs[7]] = 0
        elif i in (15, 23, 31, 39):
            regs[7] += 1
        elif i in (17, 25, 33, 41):
            regs[6] -= 1
        elif i == 57 and request:
            words[2] = request
        elif i == 58 and request:
            regs[4] = peer
        elif i == 61:
            words[3] = peer or request
    return frames


def encode(frames):
    return b''.join(FRAME.pack(*frame) for frame in frames)


class TraceTests(unittest.TestCase):
    def test_first_return(self):
        for case, count in [(EMPTY, 58), (LOCAL, 64), (PEER, 65)]:
            with self.subTest(case=case):
                self.assertEqual(check_trace(IMAGE, seed(*case), encode(observations(case))), count)

    def test_missing_extra_and_stale(self):
        frames = observations()
        raw = encode(frames)
        for wrong in [b'', raw[:-1], encode(frames[:14] + frames[15:]), raw + raw[-FRAME.size:]]:
            with self.subTest(size=len(wrong)), self.assertRaisesRegex(ValueError, 'frame'):
                check_trace(IMAGE, seed(*PEER), wrong)
        with self.assertRaisesRegex(ValueError, 'RAM'):
            check_trace(IMAGE, seed(42, PEER[1]), raw)
        frames[22][-2] = bytes(180)
        with self.assertRaisesRegex(ValueError, 'image'):
            check_trace(IMAGE, seed(*PEER), encode(frames))

    def test_path_counter_and_calling_convention(self):
        for i, field, value in [(20, 15, 0x7a), (56, 15, 0x48), (61, 15, 0xa8), (65, 15, 0xb0),
                                (22, 16, 16), (14, 12, RAM + 4), (46, 13, STACK - 4), (0, 14, 0x48)]:
            frames = observations()
            frames[i][field] = value
            with self.subTest(step=i, field=field), self.assertRaisesRegex(ValueError, 'counter|pc'):
                check_trace(IMAGE, seed(*PEER), encode(frames))

    def test_access_operands_and_loaded_values(self):
        for case in (LOCAL, PEER):
            for i, reg in [(14, 5), (22, 7), (52, 2), (53, 2), (57, 0), (57, 2),
                           (58, 1), (59, 4), (61, 3), (61, 4 if case == PEER else 2)]:
                frames = observations(case)
                frames[i][reg] ^= 1
                with self.subTest(case=case, step=i, reg=reg), self.assertRaisesRegex(ValueError, 'load|store'):
                    check_trace(IMAGE, seed(*case), encode(frames))

    def test_arithmetic_and_branch_inputs_cannot_change_silently(self):
        # Step 44 compares r6 with zero. A changed counter would contradict
        # the taken branch even if all the stores and final result look right.
        for i, reg in [(1, 0), (9, 6), (16, 7), (44, 6), (55, 2), (59, 4), (65, 11)]:
            frames = observations()
            frames[i][reg] ^= 1
            with self.subTest(step=i, reg=reg), self.assertRaisesRegex(ValueError, 'register|load'):
                check_trace(IMAGE, seed(*PEER), encode(frames))

    def test_transient_changes_even_if_final_answer_is_correct(self):
        # Miss each write for one step, or reintroduce the pre-clear state at 0x7c.
        for i in (15, 23, 31, 39, 46, 58, 62):
            frames = observations()
            frames[i][-1] = seed(*PEER) if i == 46 else frames[i - 1][-1]
            with self.subTest(step=i), self.assertRaisesRegex(ValueError, 'RAM|KernelReset'):
                check_trace(IMAGE, seed(*PEER), encode(frames))
        frames = observations()
        frames[64][-1] = frames[64][-1][:-4] + bytes(4)  # Clobber the last guard only at BX LR.
        with self.assertRaisesRegex(ValueError, 'RAM'):
            check_trace(IMAGE, seed(*PEER), encode(frames))


if __name__ == '__main__':
    unittest.main()
