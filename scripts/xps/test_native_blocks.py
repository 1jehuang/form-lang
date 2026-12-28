"""Offline accounting vectors. No monitor connection or guest required."""
import unittest
from unittest.mock import Mock

if __package__:
    from .native_boot import block_stats, check_delta
else:
    from native_boot import block_stats, check_delta


ZERO = (
    'wr_bytes', 'wr_operations', 'invalid_wr_operations',
    'unmap_bytes', 'unmap_operations', 'invalid_unmap_operations',
    'failed_unmap_operations', 'zone_append_bytes', 'zone_append_operations',
    'invalid_zone_append_operations', 'failed_zone_append_operations',
    'failed_rd_operations', 'invalid_rd_operations',
)


def drive(name, failed=0):
    stats = dict.fromkeys(ZERO, 0)
    stats.update(rd_operations=3, rd_bytes=8192, failed_wr_operations=failed)
    return {'device': name, 'stats': stats}


def snapshot(rows, units=('unit',), fault='none', **options):
    monitor = Mock()
    monitor.cmd.return_value = rows
    result = block_stats(monitor, list(units), fault, **options)
    monitor.cmd.assert_called_once_with('query-blockstats')
    return result


class NativeBlocks(unittest.TestCase):
    def test_counters(self):
        self.assertEqual(snapshot([], ()), {})
        self.assertEqual(snapshot([drive('unit')]), {'unit': (3, 8192)})
        idle = drive('unit')
        idle['stats'].update(rd_operations=0, rd_bytes=0)
        self.assertEqual(snapshot([idle]), {'unit': (0, 0)})
        for key, valid in drive('unit')['stats'].items():
            with self.subTest(missing=key), self.assertRaises(ValueError):
                row = drive('unit')
                del row['stats'][key]
                snapshot([row])
            bad = [False, -1, float(valid), str(valid), None]
            if key not in ('rd_operations', 'rd_bytes'):
                bad.append(1)
            for value in bad:
                with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                    row = drive('unit')
                    row['stats'][key] = value
                    snapshot([row])

    def test_repair_only_on_corrupt_unit(self):
        names = ('probe', 'unit', 'spare')
        for fault in ('header', 'entries'):
            rows = [drive('probe'), drive('unit', 1), drive('spare')]
            self.assertEqual(snapshot(rows, names, fault), dict.fromkeys(names, (3, 8192)))
            for name, count in [('probe', 1), ('spare', 1), ('unit', 0),
                                ('unit', 2), ('unit', True), ('unit', 1.0)]:
                with self.subTest(fault=fault, name=name, count=count), self.assertRaises(ValueError):
                    altered = [drive(name, count) if r['device'] == name else r for r in rows]
                    snapshot(altered, names, fault)

    def test_inventory(self):
        for names in [(), ('probe',), ('unit', 'unit'), ('unit', 'spare')]:
            with self.subTest(names=names), self.assertRaises(ValueError):
                snapshot([drive(n) for n in names])
        base = {'probe': (2, 1024)}
        for other in [{}, dict(base, spare=(0, 0)), {'unit': (2, 1024)}]:
            with self.subTest(other=other), self.assertRaises(ValueError):
                check_delta(base, other, 13, 0)

    def test_read_error(self):
        names = ('probe', 'unit')
        for probe, unit in [(0, 0), (1, 0), (1, 1), (0, 2), (0, True)]:
            rows = [drive(k) for k in names]
            rows[0]['stats']['failed_rd_operations'] = probe
            rows[1]['stats']['failed_rd_operations'] = unit
            with self.subTest(probe=probe, unit=unit), self.assertRaises(ValueError):
                snapshot(rows, names, failed_read=True)
        rows = [drive(k) for k in names]
        rows[1]['stats']['failed_rd_operations'] = 1
        counts = snapshot(rows, names, failed_read=True)
        self.assertEqual(check_delta(counts, counts, 4, 512), 0)
        for stage in (4, 6):
            with self.assertRaises(ValueError):
                check_delta(counts, dict(counts, unit=(4, 8704)), stage, 512)

    def test_direct_reads(self):
        before = {'probe': (2, 1024), 'unit': (3, 8192)}
        for block, stage, ops, size, transferred in [
            (512, 5, 4, 8704, 512), (4096, 5, 4, 12288, 4096),
            (512, 6, 6, 16896, 8704), (4096, 6, 6, 20480, 12288),
            (512, 7, 8, 25088, 16896), (4096, 7, 8, 28672, 20480),
            (512, 8, 8, 25088, 16896), (4096, 8, 8, 28672, 20480),
        ]:
            with self.subTest(block=block, stage=stage):
                after = dict(before, unit=(ops, size))
                self.assertEqual(check_delta(before, after, stage, block), transferred)
                for bad in [before, dict(after, unit=(ops - 1, size)),
                            dict(after, unit=(ops, size - block)),
                            dict(after, probe=(3, 1536))]:
                    with self.assertRaises(ValueError):
                        check_delta(before, bad, stage, block)

    def test_no_reads(self):
        probe = {'probe': (2, 1024)}
        boot = dict(probe, unit=(3, 8192))
        for stage, block, before in [(0, 0, {}), (0, 512, boot), (11, 512, boot), (13, 0, probe),
                                     (13, 512, dict(boot, spare=(1, 512))), (15, 4096, boot)]:
            with self.subTest(stage=stage, block=block):
                self.assertEqual(check_delta(before, before.copy(), stage, block), 0)
                for name, (ops, size) in before.items():
                    with self.subTest(name=name), self.assertRaises(ValueError):
                        after = {**before, name: (ops + 1, size + 512)}
                        check_delta(before, after, stage, block)


if __name__ == '__main__':
    unittest.main()
