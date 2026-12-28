"""Source, plan and linked-byte refusals for the normal device library."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

if __package__:
    from . import platform_io as io
else:
    import platform_io as io

ROOT = io.HERE.parents[1]
# Keep arity, effects and call graph intact: matching a checksum cannot
# replace the plan, and mere resource exhaustion is not a negative test.
BAD = {
    'CoreMap': ('v = flags & 1', 'v = flags & 2', 'cmMap_scan'),
    'NvmIo': ('second = dma + 4096', 'second = dma + 8192', 'nioBuild'),
    'IntelBlt': ('store32 out 0x5110000e 0', 'store32 out 0x5110000d 0', 'xbClear'),
    'PadHid': ('v = flags & 3', 'v = flags & 2', 'ihInput_scan'),
    'HdaPcm': ('store32 cursor 1 12', 'store32 cursor 0 12', 'hdBuild_fill'),
    'WlanData': ('bits = qos & 136', 'bits = qos & 8', 'wdRx'),
    'NvmIdentify': ('if last < fmt', 'if fmt < last', 'niqSize'),
    'HdaRoute': ('if reply != 17', 'if reply != 16', 'hcrNext'),
    'CorePark': ('if v != n goto bad\nstore64 s 2', 'if v == n goto bad\nstore64 s 2', 'pmSleep'),
    'PadBus': ('cmd = cmd | 1024', 'cmd = cmd | 512', 'pbiPump_request'),
    'PadReport': ('if n < 93 goto bad', 'if n < 92 goto bad', 'prLayout'),
    'HdaStream': ('store64 s 16384 32', 'store64 s 8192 32', 'hsStep'),
    'HdaRings': ('flag = ext & 16', 'flag = ext & 32', 'huNext_classify'),
    'WlanBuffer': ('if held != returned goto keep', 'if held == returned goto keep', 'wqRecycle'),
    'NvmAdmin': ('eleven = 1\n', 'eleven = 3\n', 'naBuild_create'),
    'NvmDoor': ('if v != phase goto wait', 'if v != phase goto fatal', 'ndPoll'),
    'PadRequest': ('store32 p 1 24', 'store32 p 0 24', 'hipPacket_combined'),
    'PadMotion': ('clear:\nstore64 s btn 16', 'clear:\nstore64 s 1 16', 'ihMove_clear'),
    'CoreWake': ('v = load64 p 12', 'v = load64 p 16', 'cwAdmit'),
    'IntelCopy': ('store32 out dst 16', 'store32 out src 16', 'xbcCopy'),
    'IntelQueue': ('store64 out 4294967296 112', 'store64 out 0 112', 'xqeBuild'),
    'WlanRx': ('v = v & 4198147', 'v = v & 4198145', 'iwrRx'),
    'PadSession': ('v = call tpIssue s 7 reg 0 n', 'v = call tpIssue s 7 reg 1 n', 'tpResetAck'),
    'IntelBand': ('invalid:\nstore64 cert 0 24', 'invalid:\nstore64 cert used 24', 'xqBand_publish'),
    'CoreSuspend': ('store64 facs wake 24', 'store64 facs wake 16', 'pcArm_commit'),
    'WlanDeliver': ('if v != ap goto bad', 'if v == ap goto bad', 'iwrDeliver_bound'),
}


class Devices(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        private = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(private.cleanup)
        cls.work = Path(private.name).resolve()
        cls.library, cls.text = io.build(ROOT, cls.work)

    def test_repinned_flows(self):
        self.assertEqual(tuple(BAD), io.MODULES)
        for name, (before, after, target) in BAD.items():
            with self.subTest(module=name):
                tmp = self.work / name
                tmp.mkdir()
                original = (io.HERE / 'XpsIo.form').read_text()
                for unit in (*io.MODULES, *(n + 'Plan' for n in io.MODULES), 'XpsWords'):
                    source = unit + '.form'
                    data = (io.HERE / source).read_text()
                    if name == unit:
                        self.assertEqual(data.count(before), 1)
                        data = data.replace(before, after)
                    (tmp / source).write_text(data)
                # The only imports here are unit -> unitPlan -> XpsWords.
                h = sha256()
                for unit in (name, name + 'Plan', 'XpsWords'):
                    h.update(unit.encode() + b'\0' + (tmp / (unit + '.form')).read_bytes() + b'\0')
                old, = [line for line in original.splitlines() if line.startswith(f'module {name} ')]
                profile = original.replace(old, f'module {name} {h.hexdigest()}').encode()
                self.assertNotEqual(io.digest(profile), io.PROFILE)
                (tmp / 'XpsIo.form').write_bytes(profile)
                key = '2:' + io.digest(profile) + ':' + io.APPROVAL + ' ' + ' '.join(io.MODULES)
                out = tmp / 'units'
                out.mkdir()
                result = subprocess.run([ROOT / 'form', '--assembly-set', '--architecture', key,
                                         tmp / (io.MODULES[0] + '.form'), out], cwd=tmp,
                                        env={'LC_ALL': 'C', 'PATH': '/usr/bin:/bin', 'TMPDIR': str(tmp)},
                                        capture_output=True, timeout=60)
                log = result.stdout + result.stderr
                self.assertEqual(result.returncode, 1, log[-512:])
                self.assertIn(f'ArchFlow_{target} failed type checking'.encode(), log, log[-512:])
                self.assertFalse(list(out.iterdir()))

    def test_linked_instruction(self):
        q = self.work / 'quote'
        twin = self.work / 'drivers.elf'
        body = bytearray(twin.read_bytes())
        self.assertEqual(body[4096:4096+len(self.text)], self.text)
        # Keep the ELF map and its entry intact; alter the first procedure.
        body[4096] ^= 1
        bad = self.work / 'changed.elf'
        bad.write_bytes(body)
        result = subprocess.run(['bash', q / 'machine/check.sh', ROOT / 'form', 'linux', bad,
                                 ','.join(io.MODULES)], cwd=self.work, capture_output=True,
                                env={'LC_ALL': 'C', 'PATH': '/usr/bin:/bin', 'TMPDIR': str(self.work)},
                                timeout=120)
        self.assertEqual(result.returncode, 1)
        self.assertIn(b'Bound1 failed type checking', result.stdout + result.stderr)


if __name__ == '__main__':
    unittest.main()
