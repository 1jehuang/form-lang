"""Corrupt private copies in memory. Never run a mutated executable."""
from pathlib import Path
import os
import shutil
import struct
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import build, native
    from .test_browser import BROWSER
else:
    import build
    from test_browser import BROWSER
    native = build.native


class NativeTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = BROWSER.read_bytes()
        cls.elf = native.Image(cls.data)
        cls.core = native.check(cls.data)

    def offset(self, addr):
        return self.elf.code.offset + addr - self.elf.code.addr

    def changed(self, pos, value=None):
        result = bytearray(self.data)
        if value is None:
            result[pos] ^= 1
        else:
            result[pos:pos + len(value)] = value
        return bytes(result)

    def reject(self, data, reason):
        with self.assertRaisesRegex(ValueError, reason):
            native.check(data)

    def test_every_body_and_entry(self):
        procs, _, _ = native.source_inventory(build.HERE, (build.HERE / 'profile.pin').read_text())
        self.assertEqual(list(procs), list(self.core.starts))
        self.assertEqual(self.core.pc, len(self.core.text))
        self.assertEqual(self.core.pc + self.core.base, self.elf.code.addr + self.elf.code.size)
        self.assertEqual(set(self.core.sites), {(p.name, i) for p in procs.values() for i in range(len(p.body))})
        self.assertEqual(len(self.core.calls), sum('call' in s.split() for p in procs.values() for s in p.body))

    def test_instruction_branch_call_and_host_edge(self):
        start = self.offset(self.core.base)
        self.reject(self.changed(start + self.core.starts['rfRaster']), 'wanted')
        procs, _, _ = native.source_inventory(build.HERE, (build.HERE / 'profile.pin').read_text())
        step = next(i for i, line in enumerate(procs['brLayoutPass'].body) if line.startswith('if '))
        next_pc = self.core.sites['brLayoutPass', step + 1]
        self.reject(self.changed(start + next_pc - 1), 'bad branch')
        site = next(pc for pc, callee, _ in self.core.calls if callee == 'brPaint')
        self.reject(self.changed(start + site + 1), 'wrong call to brPaint')
        outer = next(addr for addr, name in self.core.hosts.items() if name == 'brDispatch')
        self.reject(self.changed(self.offset(outer)), 'wrong relocated address')

    def test_alias_literal_and_relocation(self):
        table = self.elf['.symtab']
        index = next(i for i, (name, _) in enumerate(self.elf.symbols) if name == 'fk_1_brPaint')
        self.reject(self.changed(table.offset + index * 24 + 8), 'wrong entry')
        literal = self.elf.globals['htmlDocument'].addr
        self.reject(self.changed(self.elf.ro.offset + literal - self.elf.ro.addr), 'literal bytes')
        rel = self.elf['.rela.text']
        site = next(i for i, (at, _, _) in enumerate(struct.iter_unpack('<QQq', self.elf.raw(rel)))
                    if at >= self.core.base)
        self.reject(self.changed(rel.offset + site * 24 + 16), 'bad relocation symbol')
        self.reject(self.changed(rel.offset + site * 24), 'unexpected relocation')

    def test_loaded_ranges_not_just_sections(self):
        self.reject(self.changed(24), 'wrong entry _start')
        ph = struct.unpack_from('<Q', self.data, 32)[0]
        load = next(s for s in self.elf.loads if s.flags == 5)
        index = self.data.index(struct.pack('<II6Q', *load), ph)
        self.reject(self.changed(index + 4, struct.pack('<I', 7)), 'invalid load segment')
        self.reject(self.changed(index + 8, struct.pack('<Q', load.offset + 4096)), 'section does not match')
        writes = self.elf['.rela.dyn'].offset
        self.reject(self.changed(writes, struct.pack('<Q', self.core.base)), 'invalid mapping')
        self.reject(self.changed(writes, struct.pack('<Q', self.elf.globals['rfState'].addr)), 'Form storage')

    def test_failed_readback_cannot_publish(self):
        bad = self.changed(self.offset(self.core.base))

        def faulty_link(work, exe):
            (work / 'form').mkdir()
            for path in build.HERE.glob('*.form'):
                shutil.copyfile(path, work / 'form' / path.name)
            exe.write_bytes(bad)

        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            binary = root / BROWSER.name
            binary.write_bytes(b'previous')
            with patch.object(build, 'link', faulty_link), self.assertRaisesRegex(ValueError, 'wanted'):
                build.build(root)
            self.assertEqual(binary.read_bytes(), b'previous')
            self.assertEqual(list(root.iterdir()), [binary])


if __name__ == '__main__':
    unittest.main()
