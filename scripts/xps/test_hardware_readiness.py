"""CPU refusal proofs and sealed diagnostic harness. No host sampling or native loading."""
from hashlib import sha256
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import hardware as h
else:
    import hardware as h


class LoaderGate(unittest.TestCase):
    def test_xps_layout(self):
        ids = dict(enumerate([0, 8, 16, 24, 32, 34, 36, 38, 40, 42, 44, 46, 64, 66, 68, 70]))
        row = (7, 1 << 20, 1632*256+51, 0)
        layout = h.guest_layout(ids, [row])
        self.assertTrue(layout['low_span_matches_fixture'])
        self.assertFalse(layout['efi_allocations_observed'])
        self.assertEqual(layout['linux_low_span_mib'], 1632)
        short = h.guest_layout(ids, [(7, 0, 1632*256-1, 0)])
        self.assertFalse(short['low_span_matches_fixture'])
        self.assertEqual(short['linux_low_span_mib'], 1630)
        for rows in ([row, row], [], [(0, 1 << 20, 8192, 0)], [(7, 0, 256, 0)]):
            with self.assertRaises(ValueError):
                h.guest_layout(ids, rows)
        with self.assertRaises(ValueError):
            h.guest_layout({**ids, 15: 6}, [row])

    def test_entry_selectors(self):
        # A zero-subleaf vendor query would report the opposite answer.
        for top in (0x80000001, 0x80000007, 0x80000008, 0x80000021):
            seen = []

            def leaf(index, sub=0):
                seen.append((index, sub))
                if index == 0x40000000:
                    return (0, *h.TCG) if sub == 0 else (0, 1, 2, 3)
                if index == 0x80000000:
                    return top, 0, 0x55, 0
                if index == 0x80000008:
                    return 46, 0, 0x66, 0
                return 0, 0, 0, 0x100800

            result = h.efi_inputs(leaf, 0x47801234)
            self.assertEqual(result, (0x47801234, (1, 2, 3), top, 0x100800))
            calls = [(0x40000000, 0x47801234), (0x80000000, 2)]
            if top >= 0x80000008:
                calls.append((0x80000008, 0x55))
            calls.append((0x80000001, 0x66 if top >= 0x80000008 else 0x55))
            self.assertEqual(seen, calls)
        with self.assertRaises(ValueError):
            h.efi_inputs(lambda index, sub: (0x80000000, 1, 2, 3), 1 << 30)

    def test_controls(self):
        seen = []

        def gate(*args):
            seen.append(args)
            return h.efi_reference(*args)

        self.assertEqual(h.check_efi_keys(gate), 193)
        self.assertEqual(len(set(seen)), 193)
        good = (0x40000000, 0x54474354, 0x43544743, 0x47435447, 0x80000001, 0x100800)
        self.assertEqual(seen[0], good)
        for key in seen:
            self.assertEqual(h.efi_reference(*key), int(
                key[0] & good[0] != 0 and key[1:4] == good[1:4] and
                key[4] >= good[4] and key[5] & good[5] == good[5]))
        for result in (0, 1):
            with self.assertRaises(ValueError):
                h.check_efi_keys(lambda *args: result)

    def test_embedded_cpu(self):
        # None of these synthetic inputs is used to dispatch an instruction.
        bits = (1 << 30, 0x80000001, 1 << 20, 1 << 11)
        for mask in range(16):
            rng, top, nx, syscall = (b if mask & (1 << i) else 0 for i, b in enumerate(bits))
            self.assertEqual(h.embedded_cpu(rng, top, nx | syscall), int(mask == 15))
            self.assertEqual(h.efi_reference(rng, 0, 0, 0, top, nx | syscall), 0)

    def test_refuse_non_witnesses(self):
        for bad in (h.TCG, list(h.TCG), (), (0, 0), (0, 0, 0, 0), (0, 0, 1 << 32),
                    (0, -1, 0), (False, 0, 0), (0, '0', 0)):
            with self.subTest(vendor=bad), self.assertRaises(ValueError):
                h.efi_veto(0, bad)
        for cpu in (True, -1, '7'):
            with self.assertRaises(ValueError):
                h.efi_veto(cpu, (0, 0, 0))

    def test_form_conflict_projections(self):
        # For each word and bit the other 95 bits agree. Verify the actual
        # proof in both directions, not a string match on generated terms.
        with tempfile.TemporaryDirectory() as directory:
            d = Path(directory).resolve()
            for name in ('Words.form', 'XpsQueryPlan.form', 'XpsVeto.form'):
                shutil.copyfile(h.KERNEL / name, d / name)
            for i in range(3):
                lines = ['import XpsVeto']
                for bit in range(32):
                    sample = list(h.TCG)
                    sample[i] ^= 1 << bit
                    lines.append(h.efi_veto(bit, tuple(sample)))
                src = d / f'Changed{i}.form'
                src.write_text('\n'.join(lines))
                h.run(d, h.FORM, '--check', src)


class Admission(unittest.TestCase):
    # Keep both stages inert. Check which bytes may be handed to the
    # loader, including a change after all four sources were accepted.
    def exercise(self, damage):
        with tempfile.TemporaryDirectory() as directory:
            d = Path(directory).resolve()
            assembly = {name: sha256(name.encode()).hexdigest() for name in h.ASSEMBLY}
            commands = []

            def simulate(cwd, tool, *args):
                self.assertEqual(cwd, d)
                commands.append(tool)
                if tool == h.FORM:
                    profile, src, out = args[2:]
                    self.assertEqual(args[:2], ('--assembly-set', '--architecture'))
                    self.assertEqual((profile, src), {
                        'chip': (h.HARDWARE, h.KERNEL / 'XpsRaw.form'),
                        'group': (h.DEVICES, h.HERE / 'Device.form'),
                    }[out.name])
                    for name in assembly:
                        p = d / name
                        if p.parent == out:
                            p.write_bytes(name.encode())
                    if out.name == 'chip':
                        p = out / 'XpsRaw.s'
                        if damage == 'unproved':
                            raise RuntimeError('assembly refused')
                        if damage == 'missing':
                            p.unlink()
                        if damage == 'extra':
                            (out / 'Extra.s').write_bytes(b'')
                        if damage == 'assembly':
                            p.write_bytes(b'wrong')
                        if damage == 'link':
                            p.rename(d / 'real.s')
                            p.symlink_to(d / 'real.s')
                elif tool == 'as':
                    self.assertEqual(tuple(assembly), args[-len(assembly):])
                else:
                    self.assertEqual(tool, 'ld')
                    (d / 'boundary.so').write_bytes(b'wrong' if damage == 'object' else b'correct')

            with patch.object(h, 'run', simulate), patch.object(h, 'ASSEMBLY', assembly), \
                    patch.object(h, 'NATIVE', sha256(b'correct').hexdigest()), patch.object(h.c, 'CDLL') as load:
                if not damage:
                    h.shared(d)
                    self.assertEqual(commands, [h.FORM, h.FORM, 'as', 'ld'])
                    load.assert_called_once_with(str(d / 'boundary.so'))
                else:
                    with self.assertRaises(RuntimeError if damage == 'unproved' else ValueError):
                        h.shared(d)
                    load.assert_not_called()
                    self.assertEqual('as' in commands, damage == 'object')

    def test_reviewed_inputs(self):
        self.exercise(None)

    def test_no_load_on_failure(self):
        for damage in ('unproved', 'missing', 'extra', 'assembly', 'link', 'object'):
            with self.subTest(damage=damage):
                self.exercise(damage)


if __name__ == '__main__':
    unittest.main()
