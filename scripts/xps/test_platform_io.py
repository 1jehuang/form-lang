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
    'Dmar': ('if id <= last goto bad', 'if id < last goto bad', 'dmRoute_scope'),
    'Vtd': ('v = v | 2\nstore64 pt v 16', 'v = v | 3\nstore64 pt v 16', 'vtPrepare_leaves'),
    'PadContacts': ('v = seen & bit', 'v = seen | bit', 'psSample_scan'),
    'PadConfirm': ('if v != 0x03040004 goto bad', 'if v != 0x00040004 goto bad', 'psConfirm_verify'),
    'PadSynaptics': ('store16 wr 0x0304 8', 'store16 wr 0x0204 8', 'psMode_program'),
    'WlanCard': ('v = radio & 0x10ffff00', 'v = radio & 0xffff00', 'scSilicon'),
    'WlanContext': ('store16 a 13 70', 'store16 a 12 70', 'scContext_build'),
    'WlanUcode': ('off = off + 4', 'off = off + 8', 'scSection_emit'),
    'WlanRfh': ('v = rp << 2', 'v = rp << 5', 'wrTake'),
    'WlanMld': ('if trailer != 0x20 goto bad', 'if trailer != 0x40 goto bad', 'wmRx_size'),
    'WlanBoot': ('if bell != 0x02000040', 'if bell != 0x02000048', 'scPrepare_publish'),
    'WlanPower': ('if rights != 15 goto stop', 'if rights != 14 goto stop', 'iwpStep'),
    'WlanDma': ('if page < 57 goto write', 'if page < 58 goto write', 'scDmaLeaf'),
    'WlanKick': ('if cause != 1 goto fault', 'if cause != 0 goto fault', 'scKick_credits'),
    'WlanBind': ('if tables == 0 goto bad', 'if tables != 0 goto bad', 'scBind_admit'),
    'WlanCommand': ('store32 tb 4 8', 'store32 tb 2 8', 'iwcInit_post'),
    'WlanPnvm': ('v = dma + 0x2000', 'v = dma + 0x1000', 'scPnvm_stage'),
    'WlanNotify': ('if size == 0 goto bad', 'if size != 0 goto bad', 'scAlive_config'),
    'WlanIrq': ('store64 d 0x5000028a5 304', 'store64 d 0x5000028b9 304', 'scIrqOpen_hardware'),
    'WlanPhy': ('target = dma + 0xb054', 'target = dma + 0xb050', 'scPhyStage_emit'),
    'WlanDispatch': ('v = tail + 1', 'v = tail + 2', 'scSingle'),
    'WlanNvm': ('v = load32 ptr 36', 'v = load32 ptr 40', 'scNvmInfo_slot'),
    'WlanStop': ('if rights != 127 goto stop', 'if rights != 63 goto stop', 'scStopStep'),
    'WlanProbe': ('target = dma + 0xb080', 'target = dma + 0xb040', 'scProbePost_post'),
    'WlanReset': ('if bits != 4 goto stop', 'if bits != 1 goto stop', 'scResetStep_irq'),
    'WlanDrain': ('if rights != 7 goto bad', 'if rights != 3 goto bad', 'scDrainOpen_arm'),
    'WlanClose': ('if v != 13 goto bad', 'if v != 12 goto bad', 'scCloseRun'),
    'WlanClock': ('store32 p value', 'store64 p value', 'scClock_access'),
    'WlanPrph': ('store32 bar 0x03d07824 0x448', 'store32 bar 0x03a07824 0x448', 'scPrph_command'),
    'WlanCsr': ('store32 bar 0 0x11c', 'store32 bar 0 0x118', 'scCsrLoad_publish'),
    'WlanPort': ('v = call scCsrRing s bar 3', 'v = call scCsrRing s bar 2', 'scPortIssue'),
    'WlanHeld': ('if v != serial goto bad', 'if v == serial goto bad', 'scHeld_owner'),
    'WlanAck': ('store32 bar 0 0x2800', 'store64 bar 0 0x2800', 'scAck_clear'),
    'WlanFlush': ('v = call scDrainStep a epoch 127 7 0xa07824 word', 'v = call scDrainStep a epoch 127 7 0xa07824 0', 'scFlushIssue_status'),
    'WlanOff': ('store32 bar value 0x24', 'store64 bar value 0x24', 'scOff_emit'),
    'WlanWake': ('rf = load32 bar 0x9c', 'rf = load32 bar 0x98', 'scWakeId'),
    'WlanSense': ('fh = load32 bar 0x2800', 'fh = load64 bar 0x2800', 'scSenseTake_irq'),
    'VtdPort': ('store32 bar 0x90030000 0xfc', 'store32 bar 0x90010000 0xfc', 'vpAfter'),
    'PadPort': ('store32 bar cmd 0x10', 'store64 bar cmd 0x10', 'ppEmit_send'),
    'PadLink': ('if v != 2 goto bad', 'if v != 0 goto bad', 'plStep_poll'),
    'WlanDomain': ('v = tables | 0x89', 'v = tables | 0x109', 'scDomain_seal'),
    'WlanUnit': ('store32 m 0x84000000 0x18', 'store32 m 0x44000000 0x18', 'scUnitIssue'),
    'XgGrant': ('if v != 0x00311e0f', 'if v != 0x00321e0f', 'xgPci'),
    'XgIdentify': ('v = v & 0xfcffffff', 'v = v & 0xfcfffffe', 'xgNamespace_format'),
    'XgControl': ('store64 bar iova 40', 'store64 bar iova 48', 'xgEnable'),
    'XgQueue': ('store64 r 2\n', 'store64 r 1\n', 'xgRequest'),
    'XgDrive': ('store64 s bytes 312', 'store64 s bytes 304', 'xgStep_poll'),
    'XgDomain': ('v = pa + 0x1002', 'v = pa + 0x1003', 'xgDomain_leaves'),
    'DualRoot': ('store64 out v 16', 'store64 out v 8', 'dualRootBuild_link'),
    'DualUnit': ('v = call dmSelect p len 0x100', 'v = call dmSelect p len 0xa3', 'dualUnitRoute'),
    'XgLeaseMap': ('v = call scUnitBack m 10 iqa rt', 'v = call scUnitBack m 10 iqa iqa', 'xgLeaseUnit'),
    'XgLease': ('v = call xgDrive c epoch rights op arg n', 'v = call xgDrive c epoch 255 op arg n', 'xgLeaseAction_run'),
    'XgMediation': ('store16 p want 4', 'store32 p want 4',
                    'xgMediate_vetted'),
    'WlanAntenna': ('store32 tb 0x20198', 'store32 tb 0x20199', 'scAntPost_post'),
    'WlanRuntime': ('if limit <= now goto bad', 'if limit < now goto bad', 'scRunClock_window'),
    'CoreIdle': ('if pending != 0 goto cancel', 'if pending == 0 goto cancel', 'ciEnter'),
    'SdwId': ('v = base | 0x20005000', 'v = base | 0x30005000', 'sdwIssue'),
    'XgRetire': ('store64 joint 0 16', 'store64 joint 0 8', 'xgRetireDrop'),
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
                self._reject(name, {name: (before, after)}, 'ArchFlow_' + target)

    def test_rewritten_dma_plans(self):
        # Change both the procedure and its corresponding plan. Require the
        # independent law itself to fail, not just the approval key or flow.
        cases = (
            ('VtdPort', 'vpSeal',
             ('store64 s root 120', 'store64 s epoch 120'),
             ('write64 s (lit 0x78) root (write64 s (lit 0x80) epoch fuel)',
              'write64 s (lit 0x78) epoch (write64 s (lit 0x80) epoch fuel)')),
            ('VtdPort', 'vpLegacy',
             ('v = v & 0xffffffffff80ff78', 'v = v & 0xffffffffff80ff68'),
             ('band v (lit 0xffffffffff80ff78)', 'band v (lit 0xffffffffff80ff68)')),
            ('VtdPort', 'vpLease',
             ('if rights != 127 goto fault', 'if rights != 63 goto fault'),
             ('eq rights (lit 0x7f) (eq span', 'eq rights (lit 0x3f) (eq span')),
            ('VtdPort', 'vpIssue',
             ('v = call vpMatch s bar root\nif v != 1', 'v = call vpMatch s bar root\nif v == 1'),
             ('match s bar root (require command)',
              'match s bar root (fun (v : V) => eq v (lit 0x1) fail command)')),
            ('VtdPort', 'vpIdentity',
             ('v = load64 bar 16\nif v != 0xf01', 'v = load64 bar 16\nif v != 0xf00'),
             ('eq ec (lit 0xf01) (ret one) bad', 'eq ec (lit 0xf00) (ret one) bad')),
            ('VtdPort', 'vpSample',
             ('v = load32 bar 0x34', 'v = load32 bar 0x30'),
             ('let quiet := read32 bar (lit 0x34)', 'let quiet := read32 bar (lit 0x30)')),
            ('VtdPort', 'vpSample',
             ('if r != root goto bad', 'if r == root goto bad'),
             ('eq r root (lt phase (lit 0x4) early late) bad',
              'eq r root bad (lt phase (lit 0x4) early late)')),
            ('VtdPort', 'vpInstall',
             ('store64 bar 0xa000000000000000 0x28', 'store64 bar 0xc000000000000000 0x28'),
             ('let global := write64 bar (lit 0x28) (lit 0xa000000000000000)',
              'let global := write64 bar (lit 0x28) (lit 0xc000000000000000)')),
            ('VtdPort', 'vpInvalidate', BAD['VtdPort'][:2],
             ('let flush := write32 bar (lit 0xfc) (lit 0x90030000)',
              'let flush := write32 bar (lit 0xfc) (lit 0x90010000)')),
            ('VtdPort', 'vpInvalidate',
             ('if t != 0x12030000 goto bad\nstore32 bar', 'if t != 0x10030000 goto bad\nstore32 bar'),
             ('eq t drained te bad', 'eq t (lit 0x10030000) te bad')),
            ('VtdPort', 'vpInvalidate',
             ('if g != 0xc0000000 goto bad', 'if g != 0x80000000 goto bad'),
             ('eq g (lit 0xc0000000) (ret (lit 0x7))', 'eq g (lit 0x80000000) (ret (lit 0x7))')),
            ('VtdPort', 'vpRetire',
             ('if fuel <= 1 goto fault', 'if fuel <= 0 goto fault'),
             ('lt one fuel count fail', 'lt (lit 0x0) fuel count fail')),
            ('Dmar', 'dmNoReserved',
             ('v = load16 p\nif v != 0', 'v = load16 p\nif v != 1'),
             ('eq kind (lit 0x0) fields', 'eq kind (lit 0x1) fields')),
            ('Dmar', 'dmNoRepeat',
             ('if found != 0 goto bad', 'if found == 0 goto bad'),
             ('eq found z (next base scopes) bad', 'eq found z bad (next base scopes)')),
            ('Vtd', 'vtAuthority',
             ('if out == 0 goto bad', 'if out != 0 goto bad'),
             ('eq out z bad (commit out)', 'eq out z (commit out) bad')),
            ('Vtd', 'vtNoOverlap',
             ('v = dma + 0x7000', 'v = dma + 0x6000'),
             ('lt tables (plus dma (lit 0x7000)) bad ok', 'lt tables (plus dma (lit 0x6000)) bad ok')),
            ('Vtd', 'vtConfinement', BAD['Vtd'][:2],
             ('(write (plus dma (lit 0x1000)))', '(bor (plus dma (lit 0x1000)) (lit 0x3))')),
        )
        for name, law, impl, plan in cases:
            with self.subTest(law=law):
                self._reject(name, {name: impl, name + 'Plan': plan}, law)

    def test_rewritten_xps_plans(self):
        # Also rewrite the corresponding plan, retaining the checked law.
        cases = (
            ('WlanCommand', 'iwcSlots', ('slot = wr & 127', 'slot = wr & 255'), ('let slot := band wr (lit 0x7f)', 'let slot := band wr (lit 0xff)')),
            ('WlanCommand', 'iwcRetire', ('expected = rd & 255', 'expected = rd & 127'), ('eq ack (band rd (lit 0xff)) retire bad', 'eq ack (band rd (lit 0x7f)) retire bad')),
            ('WlanDma', 'scDmaPolicy', BAD['WlanDma'][:2],
             ('lt page (lit 0x39) wr pool', 'lt page (lit 0x3a) wr pool')),
            ('WlanDma', 'scDmaNoAlias',
             ('scDmaApart tables 0x5000 pa 0x300000', 'scDmaApart tables 0x5000 pa 0x2ff000'),
             ('check tables 0x5000 pa 0x300000', 'check tables 0x5000 pa 0x2ff000')),
            ('WlanDma', 'scDmaLinks',
             ('store64 ptr entry 8200', 'store64 ptr entry 8208'),
             ('(lit 0x2008) (child 0x4000)', '(lit 0x2010) (child 0x4000)')),
            ('PadContacts', 'psNoRepeat', BAD['PadContacts'][:2],
             ('eq (band seen bit) z (record', 'eq (bor seen bit) z (record')),
            ('PadContacts', 'psFive',
             ('if 5 < left goto bad', 'if 6 < left goto bad'),
             ('lt (lit 0x5) count (ret', 'lt (lit 0x6) count (ret')),
            ('PadConfirm', 'psModePhase',
             ('if phase == 11 goto received', 'if phase == 10 goto received'),
             ('eq phase (lit 0xb) (received s)', 'eq phase (lit 0xa) (received s)')),
            ('PadConfirm', 'psGetMode',
             ('store16 wr 0x0234 2', 'store16 wr 0x0334 2'),
             ('write16 wr (lit 0x2) (lit 0x234)\n      (write16 wr (lit 0x4) reg invalidate)',
              'write16 wr (lit 0x2) (lit 0x334)\n      (write16 wr (lit 0x4) reg invalidate)')),
            ('PadConfirm', 'psGetMode',
             ('store32 rd 0xffffffff', 'store32 rd 0x03040004'),
             ('let invalidate := write32 rd (lit 0x0) (lit 0xffffffff)',
              'let invalidate := write32 rd (lit 0x0) (lit 0x3040004)')),
            ('PadConfirm', 'psCombined',
             ('v = call hipPacket packet wr 6 rd 4', 'v = call hipPacket packet wr 6 rd 3'),
             ('rd (lit 0x4) (fun (n : V) => eq n (lit 0x2) bus bad)',
              'rd (lit 0x3) (fun (n : V) => eq n (lit 0x2) bus bad)')),
            ('PadConfirm', 'psCombined',
             ('store64 s 11', 'store64 s 8'),
             ('let pending := write64 s z (lit 0xb)', 'let pending := write64 s z (lit 0x8)')),
            ('PadConfirm', 'psReadCount',
             ('v = load64 s 224', 'v = load64 s 216'),
             ('let drained := count (lit 0xe0)', 'let drained := count (lit 0xd8)')),
            ('PadConfirm', 'psReadback', BAD['PadConfirm'][:2],
             ('eq reply (lit 0x3040004) ready bad', 'eq reply (lit 0x40004) ready bad')),
            ('PadConfirm', 'psReadback',
             ('store64 s 8', 'store64 s 9'),
             ('let armed := write64 s z (lit 0x8)', 'let armed := write64 s z (lit 0x9)')),
            ('PadSynaptics', 'psFeaturePath',
             ('if phase == 11 goto confirm', 'if phase == 10 goto confirm'),
             ('eq phase (lit 0xb) owned other', 'eq phase (lit 0xa) owned other')),
            ('PadSynaptics', 'psFeaturePath',
             ('v = load64 s 192\nif v != 2 goto bad', 'v = load64 s 192\nif v != 1 goto bad'),
             ('eq status two ok bad', 'eq status one ok bad')),
            ('PadSynaptics', 'psFeaturePath',
             ('v = call psConfirm s phase', 'v = call psConfirm s 11'),
             ('let next := feature s phase', 'let next := feature s (lit 0xb)')),
            ('PadPort', 'ppQueryShape',
             ('v = load64 bus 48\nif v != 4 goto bad', 'v = load64 bus 48\nif v != 3 goto bad'),
             ('eq nr (lit 0x4) (valid bus) no', 'eq nr (lit 0x3) (valid bus) no')),
            ('PadSynaptics', 'psSetMode', BAD['PadSynaptics'][:2],
             ('let payload := write16 wr (lit 0x8) (lit 0x304)', 'let payload := write16 wr (lit 0x8) (lit 0x204)')),
            ('PadSynaptics', 'psIdentity',
             ('if v != 0xd01d06cb goto bad', 'if v != 0xd01e06cb goto bad'),
             ('eq product (lit 0xd01d06cb) (registers', 'eq product (lit 0xd01e06cb) (registers')),
            ('PadSynaptics', 'psExactOnly',
             ('if layout != 0x037707080503 goto bad\n# cut program', 'if layout == 0x037707080503 goto bad\n# cut program'),
             ('eq layout (lit 0x37707080503) (program s) bad', 'eq layout (lit 0x37707080503) bad (program s)')),
            ('PadPort', 'ppWire', BAD['PadPort'][:2],
             ('(write32 bar (lit 0x10) cmd (permit', '(write64 bar (lit 0x10) cmd (permit')),
            ('PadPort', 'ppLease',
             ('if rights != 31 goto denied', 'if rights != 30 goto denied'),
             ('eq rights (lit 0x1f) (eq epoch z no spans)', 'eq rights (lit 0x1e) (eq epoch z no spans)')),
            ('PadPort', 'ppRanges',
             ('ppApart d 128 s 4496', 'ppApart d 128 s 4304'),
             ('split s session (split bar page final)', 'split s (lit 0x10d0) (split bar page final)')),
            ('PadPort', 'ppCredit',
             ('fuel = fuel - 1', 'fuel = fuel - 0'),
             ('write64 d credit (sat fuel one) save', 'write64 d credit (sat fuel z) save')),
            ('PadPort', 'ppExpiry',
             ('if v != 1 goto quarantine', 'if v == 1 goto quarantine'),
             ('(eq v one repair halt)', '(eq v one halt repair)')),
            ('PadPort', 'ppIdentity',
             ('if v != 0x44570140 goto bad', 'if v != 0x44570141 goto bad'),
             ('eq id (lit 0x44570140) version no', 'eq id (lit 0x44570141) version no')),
            ('PadPort', 'ppTimingGate',
             ('if low < v goto bad', 'if v < low goto bad'),
             ('lt low (plus tx (lit 0x2)) no timer', 'lt (plus tx (lit 0x2)) low no timer')),
            ('PadPort', 'ppDisabled',
             ('proc ppSetup d bar\nlocal v\nv = load32 bar 0x9c', 'proc ppSetup d bar\nlocal v\nv = load32 bar 0x6c'),
             ('read32 bar (lit 0x9c) (fun (v : V) => eq v one wait', 'read32 bar (lit 0x6c) (fun (v : V) => eq v one wait')),
            ('PadPort', 'ppRate',
             ('con = 0x65', 'con = 0x45'),
             ('(choose 0x1c 0x65)', '(choose 0x1c 0x45)')),
            ('PadPort', 'ppReadback',
             ('store32 counts low 4', 'store32 counts high 4'),
             ('write32 counts four low', 'write32 counts four high')),
            ('PadPort', 'ppReceive',
             ('store8 ptr data 128', 'store8 ptr data 129'),
             ('write8 (plus bus i) (lit 0x80) v next', 'write8 (plus bus i) (lit 0x81) v next')),
            ('PadPort', 'ppIndex',
             ('cmd = load32 ptr 144', 'cmd = load32 ptr 148'),
             ('(lit 0x90) (credit i n)', '(lit 0x94) (credit i n)')),
            ('PadPort', 'ppSnapshot',
             ('tx = load32 bar 0x74', 'tx = load32 bar 0x78'),
             ('let last := fun (raw rx : V) => read32 bar (lit 0x74)', 'let last := fun (raw rx : V) => read32 bar (lit 0x78)')),
            ('PadPort', 'ppDispatch',
             ('call pbiPump bus raw tx rx', 'call pbiPump bus raw rx tx'),
             ('(pbiPump bus raw tx rx (fun (v : V) =>\n    eq v', '(pbiPump bus raw rx tx (fun (v : V) =>\n    eq v')),
            ('PadPort', 'ppStopGate',
             ('v = load32 bar 0x60', 'v = load32 bar 0x54'),
             ('\n  let ack := read32 bar (lit 0x60)', '\n  let ack := read32 bar (lit 0x54)')),
            ('PadPort', 'ppSuccess',
             ('store64 bus 2', 'store64 bus 1'),
             ('let publish := write64 bus z two', 'let publish := write64 bus z one')),
            ('PadPort', 'ppFirstCause',
             ('src = load32 bar 0x80', 'src = load32 bar 0x54'),
             ('read32 bar (lit 0x80) (record raw)', 'read32 bar (lit 0x54) (record raw)')),
            ('PadPort', 'ppCancel',
             ('store32 bar 3 0x6c', 'store32 bar 1 0x6c'),
             ('let cancel := write32 bar (lit 0x6c) (lit 0x3)', 'let cancel := write32 bar (lit 0x6c) one')),
            ('PadPort', 'ppQuiet',
             ('store64 d 8\nreturn 0', 'store64 d 8\nreturn 2'),
             ('let close := write64 d z (lit 0x8) (ret z)', 'let close := write64 d z (lit 0x8) (ret (lit 0x2))')),
            ('PadPort', 'ppBegin',
             ('store32 bar 0 0x30', 'store32 bar 1 0x30'),
             ('let disable := write32 bar (lit 0x30) z', 'let disable := write32 bar (lit 0x30) one')),
            ('PadPort', 'ppBurst',
             ('if 16 < rx goto bad', 'if 17 < rx goto bad'),
             ('lt (lit 0x10) rx (ret (lit 0x0))', 'lt (lit 0x11) rx (ret (lit 0x0))')),
            ('PadPort', 'ppActive',
             ('if phase == 5 goto emit', 'if phase == 3 goto emit'),
             ('let pump := eq phase (lit 0x5)', 'let pump := eq phase (lit 0x3)')),
            ('PadLink', 'plLease',
             ('if rights != 31 goto bad', 'if rights != 30 goto bad'),
             ('eq rights (lit 0x1f) (eq epoch', 'eq rights (lit 0x1e) (eq epoch')),
            ('PadLink', 'plOrder',
             ('if event != want goto bad', 'if event == want goto bad'),
             ('eq event want advance reject', 'eq event want reject advance')),
            ('PadLink', 'plCompletion', BAD['PadLink'][:2],
             ('eq status (lit 0x2) deliver', 'eq status (lit 0x0) deliver')),
            ('PadLink', 'plQuarantine',
             ('store64 s 4 4632', 'store64 s 0 4632'),
             ('stop s (fun (v : V) => write64 s (lit 0x1218) (lit 0x4)',
              'stop s (fun (v : V) => write64 s (lit 0x1218) (lit 0x0)')),
            ('WlanPnvm', 'scPnExact',
             ('y = load32 b 8', 'y = load32 b 4'),
             ('read32 b (lit 0x8) (fun (y : V)', 'read32 b (lit 0x4) (fun (y : V)')),
            ('WlanPnvm', 'scPnHardware',
             ('if v != 0x01130048 goto bad', 'if v != 0x01130049 goto bad'),
             ('eq id (lit 0x1130048) fragments', 'eq id (lit 0x1130049) fragments')),
            ('WlanPnvm', 'scPnDuplicate',
             ('if v != 0 goto bad\nprior = prior + step', 'if v == 0 goto bad\nprior = prior + step'),
             ('eq dup z (next s) bad', 'eq dup z bad (next s)')),
            ('WlanPnvm', 'scPnPublish', BAD['WlanPnvm'][:2],
             ('write64 dst (lit 0x8) (plus dma large)', 'write64 dst (lit 0x8) (plus dma small)')),
            ('WlanPower', 'iwpClock', ('v = sample & 0x00100000', 'v = sample & 1'), ('let status := band sample (lit 0x100000);\n  let poll := eq status', 'let status := band sample (lit 0x1);\n  let poll := eq status')),
            ('WlanPower', 'iwpCredit', ('left = left - 1', 'left = left - 0'), ('(sat left one)\n    (write64 s', '(sat left (lit 0x0))\n    (write64 s')),
            ('WlanRfh', 'wrLoan',
             ('if v == 0 goto poison', 'if v != 0 goto poison'),
             ('eq (band live mask) z poison (take live)', 'eq (band live mask) z (take live) poison')),
            ('WlanRfh', 'wrBatch',
             ('v = wp & 7', 'v = wp & 3'),
             ('eq (band wp (lit 0x7)) z ring wait', 'eq (band wp (lit 0x3)) z ring wait')),
            ('WlanRfh', 'wrBound',
             ('if 4096 < total goto bad', 'if 8192 < total goto bad'),
             ('lt (lit 0x1000) total bad', 'lt (lit 0x2000) total bad')),
            ('WlanMld', 'wmEnvelope',
             ('if n < extent goto bad', 'if extent < n goto bad'),
             ('lt n (plus len (lit 0x48)) bad (size', 'lt (plus len (lit 0x48)) n bad (size')),
            ('WlanMld', 'wmPlain',
             ('v = v & 0xff00000000408feb', 'v = v & 0xff000000004087eb'),
             ('band raw (lit 0xff00000000408feb)', 'band raw (lit 0xff000000004087eb)')),
            ('WlanUcode', 'scTruncated',
             ('v = v & 0xfffffffffffffffc', 'v = v & 0xfffffffc'),
             ('let padded := band (plus len (lit 0x3)) (lit 0xfffffffffffffffc)',
              'let padded := band (plus len (lit 0x3)) (lit 0xfffffffc)')),
            ('WlanUcode', 'scEntry', BAD['WlanUcode'][:2],
             ('write64 entry z (plus off (lit 0x4))', 'write64 entry z (plus off (lit 0x8))')),
            ('WlanUcode', 'scLoader',
             ('store64 out off 24', 'store64 out off 32'),
             ('let publish := write64 out (lit 0x18) off', 'let publish := write64 out (lit 0x20) off')),
            ('WlanUcode', 'scHit',
             ('v = v | 65536', 'v = v | 0'),
             ('fun (pair : V) => ret (bor pair (lit 0x10000))', 'fun (pair : V) => ret (bor pair (lit 0x0))')),
            ('WlanCard', 'scWrongRadio', BAD['WlanCard'][:2],
             ('(lit 0x10ffff00)) (lit 0x113100) (ret sc) no) no))',
              '(lit 0xffff00)) (lit 0x113100) (ret sc) no) no))')),
            ('WlanContext', 'scNoStaleSlot',
             ('if ok != 1 goto bad\nstore64 table', 'if ok == 1 goto bad\nstore64 table'),
             ('eq ok one publish (ret z)', 'eq ok one (ret z) publish')),
            ('WlanContext', 'scClockOnly',
             ('v = ext & 0x130', 'v = ext & 0x131'),
             ('eq (band ext (lit 0x130)) ext (tobuild', 'eq (band ext (lit 0x131)) ext (tobuild')),
            ('WlanBoot', 'scNoCredits', BAD['WlanBoot'][:2],
             ('eq bell (lit 0x2000040)\n    (put', 'eq bell (lit 0x2000048)\n    (put')),
            ('WlanKick', 'scNoAlive', BAD['WlanKick'][:2],
             ('eq cause one (read64', 'eq cause (lit 0x0) (read64')),
            ('WlanKick', 'scStaleHalt',
             ('if epoch != v goto bad\nstore64 s', 'if epoch == v goto bad\nstore64 s'),
             ('eq epoch v (write64 s z z no) no)))', 'eq epoch v no (write64 s z z no))))')),
            ('WlanBind', 'scBindWindow',
             ('v = call scDmaApart a 0x300000 bar 0x4000', 'v = call scDmaApart a 0x1000 bar 0x4000'),
             ('let split := exclude a 0x300000', 'let split := exclude a 0x1000')),
            ('WlanBind', 'scBindWindow',
             ('v = call scDmaApart grant 80 bar 0x4000', 'v = call scDmaApart grant 72 bar 0x4000'),
             ('exclude grant 0x50', 'exclude grant 0x48')),
            ('WlanBind', 'scBindWindow',
             ('v = call scDmaApart out 0x5000 bar 0x4000', 'v = call scDmaApart out 0x4000 bar 0x4000'),
             ('exclude out 0x5000 lock', 'exclude out 0x4000 lock')),
            ('WlanBind', 'scBindWindow',
             ('v = v & 4095', 'v = v & 255'),
             ('let pages := band (bor (bor a bar) out) (lit 0xfff)', 'let pages := band (bor (bor a bar) out) (lit 0xff)')),
            ('WlanBind', 'scBindWindow',
             ('v = call scCurrent s epoch 8', 'v = call scCurrent s epoch 1'),
             ('let lock := current s epoch (lit 0x8)', 'let lock := current s epoch (lit 0x1)')),
            ('WlanBind', 'scBindWake',
             ('v = load64 s 0xf08', 'v = load64 s 0xf00'),
             ('field s 0xf08 bar', 'field s 0xf00 bar')),
            ('WlanBind', 'scBindWake',
             ('power = a + 0xdd40', 'power = a + 0xdd00'),
             ('let power := plus a (lit 0xdd40)', 'let power := plus a (lit 0xdd00)')),
            ('WlanBind', 'scBindWake',
             ('if v != 0x2000 goto bad', 'if v != 0x1fff goto bad'),
             ('field power 0x30 (lit 0x2000)', 'field power 0x30 (lit 0x1fff)')),
            ('WlanBind', 'scBindWake',
             ('if v == 0 goto bad', 'if v != 0 goto bad'),
             ('eq id zero no ready', 'eq id zero ready no')),
            ('WlanBind', 'scMapFirst', BAD['WlanBind'][:2],
             ('eq tables z (ret z) (write64 s (lit 0x80) tables\n    (write64 s z (lit 0x1) (ret tables)))',
              'eq tables z (write64 s (lit 0x80) tables\n    (write64 s z (lit 0x1) (ret tables))) (ret z)')),
            ('WlanNotify', 'scNoSku', BAD['WlanNotify'][:2],
             ('eq size (lit 0x0) (ret (lit 0x0))\n    (write64 a (lit 0x1010) dma (write32 a (lit 0x1018) size ring))',
              'eq size (lit 0x0) (write64 a (lit 0x1010) dma (write32 a (lit 0x1018) size ring)) (ret (lit 0x0))')),
            ('WlanNotify', 'scRetireOnce',
             ('v = phase + 1', 'v = phase + 2'),
             ('(plus phase (lit 0x1)) (ret rc);', '(plus phase (lit 0x2)) (ret rc);')),
            ('WlanIrq', 'scIrqCold',
             ('store64 d 0xfffffffe 328', 'store64 d 0xfffffffc 328'),
             ('emit 0x140 0x148 0x10000280c 0xfffffffe', 'emit 0x140 0x148 0x10000280c 0xfffffffc')),
            ('WlanIrq', 'scIrqLive',
             ('store64 d 0x93fffe10 56', 'store64 d 0x93fffe30 56'),
             ('emit 0x30 0x38 0x10000280c 0x93fffe10', 'emit 0x30 0x38 0x10000280c 0x93fffe30')),
            ('WlanIrq', 'scIrqAck',
             ('store64 d 1 56', 'store64 d 0 56'),
             ('emit 0x30 0x38 0x100002808 0x1', 'emit 0x30 0x38 0x100002808 0x0')),
            ('WlanIrq', 'scIrqAck',
             ('if hw != 1 goto stop', 'if hw != 129 goto stop'),
             ('eq hw one ack stop', 'eq hw (lit 0x81) ack stop')),
            ('WlanIrq', 'scIrqQuiet',
             ('if hw != 0 goto stop', 'if hw != 1 goto stop'),
             ('eq hw z poll stop', 'eq hw (lit 0x1) poll stop')),
            ('WlanPhy', 'scPhySplit', BAD['WlanPhy'][:2],
             ('let suffix := write64 tfd (lit 0xe) (plus dma (lit 0xb054))',
              'let suffix := write64 tfd (lit 0xe) (plus dma (lit 0xb050))')),
            ('WlanPhy', 'scPhyMatch',
             ('if word != 0x1016a goto bad', 'if word != 0x16a goto bad'),
             ('eq word (lit 0x1016a) retire bad', 'eq word (lit 0x16a) retire bad')),
            ('WlanPhy', 'scPhyMatch',
             ('v = word & 0x8000feff', 'v = word & 0x8000fcff'),
             ('let notify := eq (band word (lit 0x8000feff))', 'let notify := eq (band word (lit 0x8000fcff))')),
            ('WlanPhy', 'scPhyNeutral',
             ('if neutral != 1 goto fault', 'if neutral == 1 goto fault'),
             ('eq neutral (lit 0x1) step fault', 'eq neutral (lit 0x1) fault step')),
            ('WlanPhy', 'scPhyWindow',
             ('if v != 0x200010001 goto bad', 'if v != 0x100010001 goto bad'),
             ('eq state (lit 0x200010001) window bad', 'eq state (lit 0x100010001) window bad')),
            ('WlanDispatch', 'scIsolated', BAD['WlanDispatch'][:2],
             ('eq (plus tail (lit 0x1)) head accept no', 'eq (plus tail (lit 0x2)) head accept no')),
            ('WlanDispatch', 'scSequenced',
             ('if ready != 0x11f1f goto fault', 'if ready != 0x1f1f goto fault'),
             ('\n    (eq ready (lit 0x11f1f) run fault)', '\n    (eq ready (lit 0x1f1f) run fault)')),
            ('WlanDispatch', 'scNoPublish',
             ('if value == 0 goto fault', 'if value != 0 goto fault'),
             ('eq value (lit 0x0) fault (write64 s (lit 0x88) (plus step (lit 0x1)) (ret value))',
              'eq value (lit 0x0) (write64 s (lit 0x88) (plus step (lit 0x1)) (ret value)) fault')),
            ('WlanNvm', 'scNvmReply',
             ('if header != 0x00020c02 goto bad', 'if header != 0x00010c02 goto bad'),
             ('eq header (lit 0x20c02) (fields p out) bad', 'eq header (lit 0x10c02) (fields p out) bad')),
            ('WlanNvm', 'scNvmPublish',
             ('if 115 < count goto bad', 'if 116 < count goto bad'),
             ('lt (lit 0x73) count bad info', 'lt (lit 0x74) count bad info')),
            ('WlanNvm', 'scNvmSlot', BAD['WlanNvm'][:2],
             ('read32 (plus p off) (lit 0x24) put', 'read32 (plus p off) (lit 0x28) put')),
            ('WlanStop', 'scStopOwner', BAD['WlanStop'][:2],
             ('eq rights (lit 0x7f) halted stop', 'eq rights (lit 0x3f) halted stop')),
            ('WlanStop', 'scStopCredit',
             ('v = value & 0x10000000', 'v = value & 0x20000000'),
             ('eq (band value (lit 0x10000000)) z miss hit', 'eq (band value (lit 0x20000000)) z miss hit')),
            ('WlanStop', 'scStopCredit',
             ('left = left - 1', 'left = left - 0'),
             ('let miss := put (lit 0x20) (sat left (lit 0x1))', 'let miss := put (lit 0x20) (sat left (lit 0x0))')),
            ('WlanStop', 'scStopWait',
             ('if value != 10000 goto stop', 'if value != 10 goto stop'),
             ('eq value (lit 0x2710) advance stop', 'eq value (lit 0xa) advance stop')),
            ('WlanStop', 'scStopRmw',
             ('if v != 0x30000040 goto stop', 'if v != 0x20000040 goto stop'),
             ('eq flags (lit 0x30000040) (issue', 'eq flags (lit 0x20000040) (issue')),
            ('WlanStop', 'scStopRmw',
             ('word = value & 0xffffffbf', 'word = value & 0xfffffffb'),
             ('issue (band value (lit 0xffffffbf))', 'issue (band value (lit 0xfffffffb))')),
            ('WlanProbe', 'scProbePair',
             ('if v != 0x10501 goto bad', 'if v != 0x10401 goto bad'),
             ('eq pair (lit 0x10501) (towipe', 'eq pair (lit 0x10401) (towipe')),
            ('WlanProbe', 'scProbeEmpty',
             ('if count == 0 goto bad', 'if count == 1 goto bad'),
             ('eq count z bad (recycle', 'eq count (lit 0x1) bad (recycle')),
            # The first retirement proof also binds the complete nonempty continuation.
            ('WlanProbe', 'scProbeEmpty',
             ('store64 s 0x200030003 56', 'store64 s 0x200030002 56'),
             ('\n  let finish := write64 s (lit 0x38) (lit 0x200030003)',
              '\n  let finish := write64 s (lit 0x38) (lit 0x200030002)')),
            ('WlanReset', 'scResetRequest',
             ('limit = now + 200000', 'limit = now + 200001'),
             ('let limit := plus now (lit 0x30d40)', 'let limit := plus now (lit 0x30d41)')),
            ('WlanReset', 'scResetRequest',
             ('store64 s 3 40', 'store64 s 1 40'),
             ('let bell := put (lit 0x20) (lit 0x100000130) (put (lit 0x28) (lit 0x3)', 'let bell := put (lit 0x20) (lit 0x100000130) (put (lit 0x28) (lit 0x1)')),
            ('WlanReset', 'scResetWindow',
             ('if now < limit goto advance', 'if limit < now goto advance'),
             ('lt now limit advance stop', 'lt limit now advance stop')),
            ('WlanReset', 'scResetAck',
             ('if bits != 4 goto stop', 'if bits != 1 goto stop'),
             ('eq bits (lit 0x4) fh stop', 'eq bits (lit 0x1) fh stop')),
            ('WlanReset', 'scResetIpc',
             ('v = y & 0x70', 'v = y & 0x10'),
             ('eq (band y (lit 0x70)) (lit 0x10)', 'eq (band y (lit 0x10)) (lit 0x10)')),
            ('WlanReset', 'scResetIpc',
             ('store64 s 0x8000 40', 'store64 s 1 40'),
             ('let rearm := put (lit 0x20) (lit 0x100002810) (put (lit 0x28) (lit 0x8000)', 'let rearm := put (lit 0x20) (lit 0x100002810) (put (lit 0x28) (lit 0x1)')),
            ('WlanReset', 'scResetFinish',
             ('if y != 0x8000 goto stop', 'if y != 1 goto stop'),
             ('let echo := eq y (lit 0x8000)', 'let echo := eq y (lit 0x1)')),
            ('WlanReset', 'scResetOwner',
             ('if rights != 31 goto stop', 'if rights != 29 goto stop'),
             ('eq rights (lit 0x1f) halted stop', 'eq rights (lit 0x1d) halted stop')),
            ('WlanReset', 'scResetOwner',
             ('v = load64 s 8\nif epoch != v goto bad', 'v = load64 s 8\nif epoch == v goto bad'),
             ('eq epoch v phase no', 'eq epoch v no phase')),
            ('WlanDrain', 'scDrainArm',
             ('if rights != 7 goto bad', 'if rights != 3 goto bad'),
             ('eq rights (lit 0x7) (eq vectors', 'eq rights (lit 0x3) (eq vectors')),
            ('WlanDrain', 'scDrainMask',
             ('store64 s 0x6c0001ef 8', 'store64 s 0x6e0001cf 8'),
             ('(lit 0x6c0001ef) (action', '(lit 0x6e0001cf) (action')),
            ('WlanDrain', 'scDrainSync',
             ('store64 s 63 8', 'store64 s 127 8'),
             ('(check (lit 0x1f) (lit 0x5) (lit 0x3f))', '(check (lit 0x1f) (lit 0x5) (lit 0x7f))')),
            ('WlanDrain', 'scDrainCredit',
             ('v = value & 0x80000000', 'v = value & 0x40000000'),
             ('eq (band value (lit 0x80000000)) z miss hit', 'eq (band value (lit 0x40000000)) z miss hit')),
            ('WlanDrain', 'scDrainBudget',
             ('store64 s 100 32', 'store64 s 101 32'),
             ('let config := put (lit 0x20) (lit 0x64)', 'let config := put (lit 0x20) (lit 0x65)')),
            ('WlanDrain', 'scDrainAccess',
             ('v = value & 0xb03000c0', 'v = value & 0x303000c0'),
             ('eq (band value (lit 0xb03000c0))', 'eq (band value (lit 0x303000c0))')),
            ('WlanUcode', 'scCapabilities',
             ('v = v & 0x02000001\nif v != 0x02000001', 'v = v & 0x00000001\nif v != 0x00000001'),
             ('let mask := lit 0x2000001;\n  let match', 'let mask := lit 0x1;\n  let match')),
            ('WlanClose', 'scCloseAck',
             ('v = load64 a 0xda00', 'v = load64 a 0xda08'),
             ('let ack := read64 a (lit 0xda00)', 'let ack := read64 a (lit 0xda08)')),
            ('WlanClose', 'scCloseIdle',
             ('if v != 9 goto bad', 'if v != 8 goto bad'),
             ('eq v (lit 0x9) idle bad', 'eq v (lit 0x8) idle bad')),
            ('WlanClose', 'scCloseDone',
             ('if rights != 127 goto bad', 'if rights != 63 goto bad'),
             ('eq rights (lit 0x7f) (read64', 'eq rights (lit 0x3f) (read64')),
            ('WlanClose', 'scCloseLatch',
             ('store64 s 5', 'store64 s 4'),
             ('let fault := write64 s z (lit 0x5)', 'let fault := write64 s z (lit 0x4)')),
            ('WlanClock', 'scClockOffsets',
             ('return 0x88', 'return 0x8c'),
             ('(at (lit 0x3) (ret (lit 0x88))', '(at (lit 0x3) (ret (lit 0x8c))')),
            ('WlanClock', 'scClockLease',
             ('if rights != 15 goto bad', 'if rights != 7 goto bad'),
             ('eq rights (lit 0xf) owner bad', 'eq rights (lit 0x7) owner bad')),
            ('WlanClock', 'scClockTransfer',
             ('store32 p value', 'store64 p value'),
             ('write32 p z value (done value)', 'write64 p z value (done value)')),
            ('WlanClock', 'scClockTransfer',
             ('value = load32 p', 'value = load64 p'),
             ('read32 p z (fun (v : V) => done v)', 'read64 p z (fun (v : V) => done v)')),
            ('WlanClock', 'scClockWindow',
             ('v = bar + 0x4000', 'v = bar + 0x3000'),
             ('(lt s (plus bar size) bad next)', '(lt s (plus bar (lit 0x3000)) bad next)')),
            ('WlanClock', 'scClockRequests',
             ('if 0xffffffff < value goto bad', 'if 0x1ffffffff < value goto bad'),
             ('lt (lit 0xffffffff) value bad (operand stage value)', 'lt (lit 0x1ffffffff) value bad (operand stage value)')),
            ('WlanClock', 'scClockWrites',
             ('v = value & 0xbb2000c0', 'v = value & 0xbb200040'),
             ('let gp := check (lit 0xbb2000c0)', 'let gp := check (lit 0xbb200040)')),
            ('WlanPrph', 'scPrphWindow',
             ('if rights != 31 goto bad', 'if rights != 15 goto bad'),
             ('eq rights (lit 0x1f) (command', 'eq rights (lit 0xf) (command')),
            ('WlanPrph', 'scPrphWindow',
             ('if 0x7fffffffc000 < bar', 'if 0x7fffffffd000 < bar'),
             ('lt (lit 0x7fffffffc000) bar no aligned', 'lt (lit 0x7fffffffd000) bar no aligned')),
            ('WlanPrph', 'scPrphDwords',
             ('store32 bar value 0x44c', 'store64 bar value 0x44c'),
             ('let data := write32 bar (lit 0x44c)', 'let data := write64 bar (lit 0x44c)')),
            ('WlanPrph', 'scPrphDwords',
             ('v = load32 bar 0x450', 'v = load64 bar 0x450'),
             ('let sample := read32 bar (lit 0x450)', 'let sample := read64 bar (lit 0x450)')),
            ('WlanPrph', 'scPrphDwords',
             ('store32 bar 0x03d07824 0x448', 'store32 bar 0x03d07824 0x444'),
             ('(lit 0x448) (lit 0x3d07824) sample', '(lit 0x444) (lit 0x3d07824) sample')),
            ('WlanPrph', 'scPrphAuthorize',
             ('if value != 0x02000000 goto bad', 'if value != 0x01000000 goto bad'),
             ('eq value (lit 0x2000000) (issue', 'eq value (lit 0x1000000) (issue')),
            ('WlanPrph', 'scPrphAuthorize',
             ('store32 bar 0x03d05c04 0x444', 'store32 bar 0x03d05c00 0x444'),
             ('issue (lit 0x3d05c04)', 'issue (lit 0x3d05c00)')),
            ('WlanPrph', 'scPrphAuthorize',
             ('store32 bar 0x03d07880 0x444', 'store32 bar 0x03a07880 0x444'),
             ('issue (lit 0x3d07880)', 'issue (lit 0x3a07880)')),
            ('WlanPrph', 'scPrphAuthorize',
             ('if value != 0 goto bad', 'if value != 1 goto bad'),
             ('eq value z (eq op (lit 0x6)', 'eq value (lit 0x1) (eq op (lit 0x6)')),
            ('WlanCsr', 'scCsrSplit',
             ('store32 bar 0 0x11c', 'store32 bar 0 0x118'),
             ('out (lit 0x11c) z loader', 'out (lit 0x118) z loader')),
            ('WlanCsr', 'scCsrSplit',
             ('store32 bar dma 0x118', 'store64 bar dma 0x118'),
             ('out (lit 0x118) dma', 'write64 bar (lit 0x118) dma')),
            ('WlanCsr', 'scCsrStart',
             ('v = gp & 0xbb1000c0', 'v = gp & 0xbb100040'),
             ('eq (band gp (lit 0xbb1000c0)) (lit 0x8100040)\n    (write32', 'eq (band gp (lit 0xbb100040)) (lit 0x8100040)\n    (write32')),
            ('WlanCsr', 'scCsrFirst',
             ('store32 bar 1 0x2810', 'store32 bar 2 0x2810'),
             ('(lit 0x1) (toring bar (lit 0x1))', '(lit 0x2) (toring bar (lit 0x1))')),
            ('WlanCsr', 'scCsrDoor',
             ('store32 bar bell 0x460', 'store32 bar bell 0x464'),
             ('write32 bar (lit 0x460) bell (ret', 'write32 bar (lit 0x464) bell (ret')),
            ('WlanCsr', 'scCsrIvars',
             ('store8 bar 0x8f 0x28a5', 'store8 bar 0x8f 0x28a4'),
             ('other 0x28a5 masks', 'other 0x28a4 masks')),
            ('WlanCsr', 'scCsrIvars',
             ('store8 bar 0x8f 0x28a5', 'store16 bar 0x8f 0x28a5'),
             ('other 0x28a5 masks', 'write16 bar (lit 0x28a5) (lit 0x8f) masks')),
            ('WlanCsr', 'scCsrRearm',
             ('store32 bar bit 0x2810', 'store32 bar bit 0x2808'),
             ('eq v bit\n    (write32 bar (lit 0x2810) bit (ret (lit 0x1))) (ret', 'eq v bit\n    (write32 bar (lit 0x2808) bit (ret (lit 0x1))) (ret')),
            ('WlanPort', 'scPortWindow',
             ('v = call scDmaApart a 0x300000 bar 0x4000', 'v = call scDmaApart a 0x1000 bar 0x4000'),
             ('let distinct := apart a (lit 0x300000)', 'let distinct := apart a (lit 0x1000)')),
            ('WlanPort', 'scPortLease',
             ('if rights != 31 goto fault', 'if rights != 15 goto fault'),
             ('let grant := eq rights (lit 0x1f)', 'let grant := eq rights (lit 0xf)')),
            ('WlanPort', 'scPortLease',
             ('if step != v goto stale', 'if step == v goto stale'),
             ('eq step v grant stale', 'eq step v stale grant')),
            ('WlanPort', 'scPortCursor',
             ('if count != 12 goto fault', 'if count != 11 goto fault'),
             ('eq count (lit 0xc) emit fail', 'eq count (lit 0xb) emit fail')),
            ('WlanPort', 'scPortRetire',
             ('store64 s next 0xf00', 'store64 s next 0xf08'),
             ('(write64 s (lit 0xf00) next (ret one))', '(write64 s (lit 0xf08) next (ret one))')),
            ('WlanPort', 'scPortPnvmOrder',
             ('store32 bar 0x93fffe10 0x280c', 'store32 bar 0x93fffe11 0x280c'),
             ('(lit 0x93fffe10) ack)', '(lit 0x93fffe11) ack)')),
            ('WlanPort', 'scPortRouteFirst',
             ('v = call scPrph bar 0x4000 31 4 0xa05c00', 'v = call scPrph bar 0x4000 31 4 0xa05c04'),
             ('(lit 0xa05c00) (lit 0x2000000)\n    (fun (ok', '(lit 0xa05c04) (lit 0x2000000)\n    (fun (ok')),
            ('WlanHeld', 'scHeldWindow',
             ('v = call scDmaApart a 0x300000 bar 0x4000', 'v = call scDmaApart a 0x2ff000 bar 0x4000'),
             ('let distinct := apart a (lit 0x300000)', 'let distinct := apart a (lit 0x2ff000)')),
            ('WlanHeld', 'scHeldOwner',
             ('if v != 14 goto bad', 'if v != 13 goto bad'),
             ('let finished := field (lit 0xf00) (lit 0xe)', 'let finished := field (lit 0xf00) (lit 0xd)')),
            ('WlanHeld', 'scHeldOwner',
             ('v = load64 s 0xf08', 'v = load64 s 0x108'),
             ('let same := field (lit 0xf08) bar', 'let same := field (lit 0x108) bar')),
            ('WlanAck', 'scAckLease',
             ('v = call scHeld a epoch bar 0x4000 1', 'v = call scHeld a epoch bar 0x4000 2'),
             ('held a epoch bar (lit 0x4000) one (fun', 'held a epoch bar (lit 0x4000) (lit 0x2) (fun')),
            ('WlanAck', 'scAckClock',
             ('if now < limit goto live', 'if limit < now goto live'),
             ('lt now previous fault (lt now limit live fault)', 'lt now previous fault (lt limit now live fault)')),
            ('WlanAck', 'scAckRearm',
             ('store32 bar 0x8000 0x2810', 'store32 bar 1 0x2810'),
             ('let arm := write32 bar (lit 0x2810) (lit 0x8000)', 'let arm := write32 bar (lit 0x2810) (lit 0x1)')),
            ('WlanAck', 'scAckRequest',
             ('bits = load32 bar 0x2808', 'bits = load64 bar 0x2808'),
             ('read32 bar (lit 0x2808) (sample a epoch rights now s one (lit 0xf) fh));', 'read64 bar (lit 0x2808) (sample a epoch rights now s one (lit 0xf) fh));')),
            ('WlanAck', 'scAckClear',
             ('if v != 0x100002808 goto fault', 'if v != 0x200002808 goto fault'),
             ('field 0x30 0x100002808', 'field 0x30 0x200002808')),
            ('WlanAck', 'scAckClear',
             ('store32 bar 4 0x2808', 'store32 bar 1 0x2808'),
             ('let hw := write32 bar (lit 0x2808) (lit 0x4)', 'let hw := write32 bar (lit 0x2808) (lit 0x1)')),
            ('WlanAck', 'scAckSample',
             ('expected = event + 1', 'expected = event + 2'),
             ('eq v (plus event (lit 0x1)) next fault', 'eq v (plus event (lit 0x2)) next fault')),
            ('WlanFlush', 'scFlushLease',
             ('v = call scHeld a epoch bar bytes 2', 'v = call scHeld a epoch bar bytes 1'),
             ('held a epoch bar bytes (lit 0x2) (fun (v : V) => eq v (lit 0x1) same bad)', 'held a epoch bar bytes (lit 0x1) (fun (v : V) => eq v (lit 0x1) same bad)')),
            ('WlanFlush', 'scFlushAuthorize',
             ('v = call scFlushSelect s rights turn', 'v = call scFlushSelect s rights rights'),
             ('select s rights turn (fun (choice : V)', 'select s rights rights (fun (choice : V)')),
            ('WlanFlush', 'scFlushStatus',
             ('word = v & 0xffffffff', 'word = v & 0x7fffffff'),
             ('(band raw (lit 0xffffffff)) (fun (v : V)', '(band raw (lit 0x7fffffff)) (fun (v : V)')),
            ('WlanFlush', 'scFlushDisable',
             ('v = call scPrph bar 0x4000 31 6 0xa07880 0', 'v = call scPrph bar 0x4000 31 6 0xa07880 1'),
             ('(lit 0x6) addr z (fun (r : V)', '(lit 0x6) addr (lit 0x1) (fun (r : V)')),
            ('WlanFlush', 'scFlushIo',
             ('store32 bar 0x6c0001ef 0x280c', 'store32 bar 0x6c0001ef 0x2804'),
             ('(out 0x280c 0x6c0001ef) sample', '(write32 bar (lit 0x2804) (lit 0x6c0001ef)\n    (resume 0x7 0x2 0x280c (lit 0x6c0001ef))) sample')),
            ('WlanFlush', 'scFlushIo',
             ('word = load32 bar 0x24', 'word = load64 bar 0x24'),
             ('let gp := read32 bar (lit 0x24)', 'let gp := read64 bar (lit 0x24)')),
            ('WlanFlush', 'scFlushMask',
             ('if value != 0x002b0001 goto bad', 'if value != 0xffd4fffe goto bad'),
             ('mask 0x2804 0x2b0001 0x1', 'mask 0x2804 0xffd4fffe 0x1')),
            ('WlanFlush', 'scFlushPoll',
             ('if 100 < left goto bad', 'if 101 < left goto bad'),
             ('lt (lit 0x64) left bad', 'lt (lit 0x65) left bad')),
            ('WlanFlush', 'scFlushPoll',
             ('v = v | 10', 'v = v | 9'),
             ('eq turn (key 0xa)', 'eq turn (key 0x9)')),
            ('WlanFlush', 'scFlushTurn',
             ('if turn != stage goto bad', 'if turn == stage goto bad'),
             ('eq turn stage first bad', 'eq turn stage bad first')),
            ('WlanFlush', 'scFlushOpen',
             ('if v != 6 goto bad\n# cut sample', 'if v != 5 goto bad\n# cut sample'),
             ('let ack := check 0xda40 (lit 0x6)', 'let ack := check 0xda40 (lit 0x5)')),
            ('WlanFlush', 'scFlushReadback',
             ('hw = load32 bar 0x280c', 'hw = load32 bar 0x2804'),
             ('read32 bar (lit 0x280c) (fun (hw', 'read32 bar (lit 0x2804) (fun (hw')),
            ('WlanOff', 'scOffLease',
             ('v = call scHeld a epoch bar bytes 3', 'v = call scHeld a epoch bar bytes 2'),
             ('(held a epoch bar bytes (lit 0x3) (fun (v', '(held a epoch bar bytes (lit 0x2) (fun (v')),
            ('WlanOff', 'scOffLease',
             ('if rights != 127 goto bad', 'if rights != 63 goto bad'),
             ('eq rights (lit 0x7f) (held', 'eq rights (lit 0x3f) (held')),
            ('WlanOff', 'scOffLease',
             ('v = load64 s 16', 'v = load64 s 24'),
             ('check 0x10 action', 'check 0x18 action')),
            ('WlanOff', 'scOffRequest',
             ('if 0xffffffff < value goto bad', 'if 0x1ffffffff < value goto bad'),
             ('lt (lit 0xffffffff) value bad (emit', 'lt (lit 0x1ffffffff) value bad (emit')),
            ('WlanOff', 'scOffRequest',
             ('if action != 2 goto bad', 'if action != 3 goto bad'),
             ('eq action (lit 0x2) (eq left', 'eq action (lit 0x3) (eq left')),
            ('WlanOff', 'scOffWrite',
             ('store32 bar value 0x24', 'store64 bar value 0x24'),
             ('let issue := write32 bar (lit 0x24)', 'let issue := write64 bar (lit 0x24)')),
            ('WlanOff', 'scOffWrite',
             ('v = value & 0xb00000c0', 'v = value & 0xb0000040'),
             ('eq (band value (lit 0xb00000c0)) (lit bits)', 'eq (band value (lit 0xb0000040)) (lit bits)')),
            ('WlanOff', 'scOffWrite',
             ('if stage == 4 goto reset', 'if stage == 3 goto reset'),
             ('eq stage (lit 0x4) (allow 0xb0000040)', 'eq stage (lit 0x3) (allow 0xb0000040)')),
            ('WlanOff', 'scOffRead',
             ('value = load32 bar 0x24', 'value = load64 bar 0x24'),
             ('let get := read32 bar (lit 0x24)', 'let get := read64 bar (lit 0x24)')),
            ('WlanOff', 'scOffRead',
             ('if 10 < left goto bad', 'if 11 < left goto bad'),
             ('lt (lit 0xa) left bad get', 'lt (lit 0xb) left bad get')),
            ('WlanOff', 'scOffRead',
             ('v = call scStopStep a epoch rights 1 0x24 value', 'v = call scStopStep a epoch rights 1 0x24 0'),
             ('let get := read32 bar (lit 0x24) (fun (v : V) =>\n    step a epoch rights (lit 0x1) (lit 0x24) v', 'let get := read32 bar (lit 0x24) (fun (v : V) =>\n    step a epoch rights (lit 0x1) (lit 0x24) z')),
            ('WlanWake', 'scWakeIdentity',
             ('rf = load32 bar 0x9c', 'rf = load32 bar 0x98'),
             ('read32 bar (lit 0x9c) (fun (rf : V)', 'read32 bar (lit 0x98) (fun (rf : V)')),
            ('WlanWake', 'scWakeIdentity',
             ('rev = load32 bar 0x28', 'rev = load64 bar 0x28'),
             ('read32 bar (lit 0x28) (fun (rev : V)', 'read64 bar (lit 0x28) (fun (rev : V)')),
            ('WlanWake', 'scWakeIdentity',
             ('v = call scSilicon rev rf', 'v = call scSilicon rf rev'),
             ('silicon rev rf (fun (v : V) => eq v (lit 0x480)\n      (ret', 'silicon rf rev (fun (v : V) => eq v (lit 0x480)\n      (ret')),
            ('WlanWake', 'scWakeIdentity',
             ('if v != 0x480 goto bad', 'if v != 0 goto bad'),
             ('(fun (v : V) => eq v (lit 0x480)\n      (ret', '(fun (v : V) => eq v (lit 0x0)\n      (ret')),
            ('WlanWake', 'scWakeIdentity',
             ('v = rf << 32', 'v = rf << 16'),
             ('(ret (bor (shl rf (lit 0x20)) rev)) (ret', '(ret (bor (shl rf (lit 0x10)) rev)) (ret')),
            ('WlanWake', 'scWakeAction',
             ('v = call scClock p epoch 15 bar 0x4000 action', 'v = call scClock p epoch 15 bar 0x4000 2'),
             ('let take := clock p epoch (lit 0xf) bar (lit 0x4000) action', 'let take := clock p epoch (lit 0xf) bar (lit 0x4000) (lit 0x2)')),
            ('WlanWake', 'scWakeAction',
             ('v = call iwpStep p epoch 15 3 0x24 10', 'v = call iwpStep p epoch 15 3 0 10'),
             ('(waited 0x24) bad', '(waited 0x0) bad')),
            ('WlanWake', 'scWakeWindow',
             ('if 5024 < serial goto stale', 'if 8192 < serial goto stale'),
             ('let order := lt (lit 0x13a0)', 'let order := lt (lit 0x2000)')),
            ('WlanWake', 'scWakeWindow',
             ('v = call scDmaApart a 0x300000 bar 0x4000', 'v = call scDmaApart a 0x300000 bar 0x1000'),
             ('let separate := apart a (lit 0x300000) bar (lit 0x4000)', 'let separate := apart a (lit 0x300000) bar (lit 0x1000)')),
            ('WlanWake', 'scWakeWindow',
             ('p = s + 0xd40', 'p = s + 0xd00'),
             ('let power := plus s (lit 0xd40)', 'let power := plus s (lit 0xd00)')),
            ('WlanWake', 'scWakeLease',
             ('if rights != 31 goto fault', 'if rights != 15 goto fault'),
             ('let permit := eq rights (lit 0x1f)', 'let permit := eq rights (lit 0xf)')),
            ('WlanWake', 'scWakeLease',
             ('if bound != bar goto fault', 'if bound == bar goto fault'),
             ('(eq v bar act stop)', '(eq v bar stop act)')),
            ('WlanWake', 'scWakeLease',
             ('if v != serial goto stale', 'if v == serial goto stale'),
             ('eq v serial permit no', 'eq v serial no permit')),
            ('WlanWake', 'scWakeStart',
             ('store64 s bar 0xf08', 'store64 s id 0xf08'),
             ('let publish := fun (id : V) => write64 s (lit 0xf08) bar\n    (write64', 'let publish := fun (id : V) => write64 s (lit 0xf08) id\n    (write64')),
            ('WlanWake', 'scWakeStart',
             ('if action != 0 goto fault', 'if action != 1 goto fault'),
             ('eq bound z (eq action z read fail)', 'eq bound z (eq action one read fail)')),
            ('WlanWake', 'scWakeReady',
             ('if v != id goto fault', 'if v == id goto fault'),
             ('eq v id latch fail', 'eq v id fail latch')),
            ('WlanWake', 'scWakeReady',
             ('store64 p 0x2000 48', 'store64 p 0x1fff 48'),
             ('let latch := write64 p (lit 0x30) (lit 0x2000)', 'let latch := write64 p (lit 0x30) (lit 0x1fff)')),
            ('WlanWake', 'scWakeReady',
             ('next = serial + 1', 'next = serial + 2'),
             ('let advance := write64 p (lit 0x30) (plus serial (lit 0x1))', 'let advance := write64 p (lit 0x30) (plus serial (lit 0x2))')),
            ('WlanSense', 'scSenseGp',
             ('arg = load64 a 0xdd78', 'arg = load64 a 0xdd70'),
             ('read64 a (lit 0xdd78) (fun (prior : V) => eq prior id valid bad)', 'read64 a (lit 0xdd70) (fun (prior : V) => eq prior id valid bad)')),
            ('WlanSense', 'scSenseGp',
             ('if arg != v goto bad', 'if arg == v goto bad'),
             ('eq prior id valid bad', 'eq prior id bad valid')),
            ('WlanSense', 'scSenseLease',
             ('if bar != bound goto fault', 'if bar == bound goto fault'),
             ('eq bar bound init fault', 'eq bar bound fault init')),
            ('WlanPort', 'scPortLease',
             ('if v != bar goto fault', 'if v == bar goto fault'),
             ('eq v bar live fail', 'eq v bar fail live')),
            ('WlanSense', 'scSenseRoutes',
             ('if step == 12 goto none', 'if step == 13 goto none'),
             ('eq step (lit 0xc) none q0', 'eq step (lit 0xd) none q0')),
            ('WlanSense', 'scSenseGp',
             ('v = gp & 0xbb300040', 'v = gp & 0xbb100040'),
             ('eq (band gp (lit 0xbb300040)) (lit 0x8300040) (lt', 'eq (band gp (lit 0xbb100040)) (lit 0x8300040) (lt')),
            ('WlanSense', 'scSenseGp',
             ('if 2 < step goto live', 'if 1 < step goto live'),
             ('lt (lit 0x2) step valid early', 'lt (lit 0x1) step valid early')),
            ('WlanSense', 'scSenseSnapshot',
             ('hw = load32 bar 0x2808', 'hw = load32 bar 0x2800'),
             ('read32 bar (lit 0x2808) (fun (hw : V)', 'read32 bar (lit 0x2800) (fun (hw : V)')),
            ('WlanSense', 'scSenseSnapshot',
             ('store64 arg fh 8', 'store64 arg hw 8'),
             ('(lit 0x8) fh (write64 p (lit 0x10) hw feed)', '(lit 0x8) hw (write64 p (lit 0x10) hw feed)')),
            ('WlanSense', 'scSenseFeed',
             ('phase = step - 1', 'phase = step - 2'),
             ('let nvm := probe a epoch (sat step (lit 0x1))', 'let nvm := probe a epoch (sat step (lit 0x2))')),
            ('WlanSense', 'scSenseWindow',
             ('v = call scDmaApart a 0x300000 bar 0x4000', 'v = call scDmaApart a 0x1000 bar 0x4000'),
             ('let ranges := apart a (lit 0x300000)', 'let ranges := apart a (lit 0x1000)')),
            ('WlanSense', 'scSenseLease',
             ('if bound != bar goto fault', 'if bound == bar goto fault'),
             ('(eq bound bar live fault)', '(eq bound bar fault live)')),
            ('WlanSense', 'scSenseLease',
             ('if count != 12 goto fault', 'if count != 11 goto fault'),
             ('let nvm := eq count (lit 0xc)', 'let nvm := eq count (lit 0xb)')),
            ('WlanSense', 'scSensePermit',
             ('if grant != 0x31f1f goto fault', 'if grant != 0x11f1f goto fault'),
             ('(allow 0x31f1f 0x11f1f)', '(allow 0x11f1f 0x11f1f)')),
            ('WlanSense', 'scSensePermit',
             ('if source != v goto fault', 'if source == v goto fault'),
             ('eq source n (toservice a s epoch step (lit ready) bar source) fault', 'eq source n fault (toservice a s epoch step (lit ready) bar source)')),
            ('WlanSense', 'scSenseIssue',
             ('if result == 0 goto fault', 'if result != 0 goto fault'),
             ('eq result z fault (issue result)', 'eq result z (issue result) fault')),
            ('WlanSense', 'scSenseIssue',
             ('v = call scPort a epoch step 31 bar 0x4000', 'v = call scPort a epoch step 15 bar 0x4000'),
             ('let issue := fun (result : V) => port a epoch step (lit 0x1f)', 'let issue := fun (result : V) => port a epoch step (lit 0xf)')),
            ('WlanDomain', 'scDomainBounds',
             ('if 0x7fffffffff60 < g', 'if 0x7fffffffffb0 < g'),
             ('bound g 0x7fffffffff60', 'bound g 0x7fffffffffb0')),
            ('WlanDomain', 'scDomainSeparate',
             ('scDmaApart out 0x9000 g 160', 'scDmaApart out 0x9000 g 80'),
             ('check out 0x9000 g 0xa0', 'check out 0x9000 g 0x50')),
            ('WlanDomain', 'scDomainSource',
             ('scDmaApart g 160 fw n', 'scDmaApart g 80 fw n'),
             ('free g 0xa0 (free bar', 'free g 0x50 (free bar')),
            ('WlanDomain', 'scDomainBacking',
             ('scDmaApart root 0x9000 pa', 'scDmaApart tables 0x9000 pa'),
             ('apart root (lit 0x9000) pa', 'apart tables (lit 0x9000) pa')),
            ('WlanDomain', 'scDomainCold',
             ('if v != 31 goto bad', 'if v != 15 goto bad'),
             ('field 0x78 (lit 0x1f)', 'field 0x78 (lit 0xf)')),
            ('WlanDomain', 'scDomainCold',
             ('v = load64 g 128', 'v = load64 g 136'),
             ('field 0x80 z (field 0x88', 'field 0x88 z (field 0x88')),
            ('WlanDomain', 'scDomainFresh',
             ('if epoch <= v goto bad', 'if epoch < v goto bad'),
             ('lt last epoch free bad', 'lt epoch last bad free')),
            ('WlanDomain', 'scDomainFresh',
             ('v = load64 g 152\nif v != 0', 'v = load64 g 152\nif v == 0'),
             ('eq held z unbound bad', 'eq held z bad unbound')),
            ('WlanDomain', 'scDomainWipe',
             ('if off < 0x4000 goto wipe', 'if off < 0x3000 goto wipe'),
             ('z z (lt next (lit 0x4000)', 'z z (lt next (lit 0x3000)')),
            ('WlanDomain', 'scDomainSeal', BAD['WlanDomain'][:2],
             ('put 0x3000 (bor tables (lit 0x89)', 'put 0x3000 (bor tables (lit 0x109)')),
            ('WlanDomain', 'scDomainSeal',
             ('store64 out v 0x1460', 'store64 out v 0x1440'),
             ('put 0x1460 (plus root', 'put 0x1440 (plus root')),
            ('WlanDomain', 'scDomainSeal',
             ('store64 out v 8', 'store64 out v 0'),
             ('put 0x8 (plus root', 'put 0x0 (plus root')),
            ('WlanDomain', 'scDomainWords',
             ('page = page >> 3', 'page = page >> 2'),
             ('let page := shr (sat off (lit 0x7000)) (lit 0x3)',
              'let page := shr (sat off (lit 0x7000)) (lit 0x2)')),
            ('WlanDomain', 'scDomainTicket',
             ('pd = pd >> 18', 'pd = pd >> 17'),
             ('plus (shr bus (lit 0x12))', 'plus (shr bus (lit 0x11))')),
            ('WlanDomain', 'scDomainScan',
             ('if off < 0x9000 goto scan', 'if off < 0x8000 goto scan'),
             ('let pass := lt next (lit 0x9000)', 'let pass := lt next (lit 0x8000)')),
            ('WlanDomain', 'scDomainScan',
             ('if v != want goto bad\noff', 'if v == want goto bad\noff'),
             ('eq v want pass (ret z)', 'eq v want (ret z) pass')),
            ('WlanUnit', 'scUnitBatch', ('call scUnitPut p 0x37 0', 'call scUnitPut p 0x17 0'),
             ('(lit 0x37) z drain', '(lit 0x17) z drain')),
            ('WlanUnit', 'scUnitWindow', ('if v != 0x402 goto bad', 'if v != 0x406 goto bad'),
             ('let permit := field 0xa0 (lit 0x402)', 'let permit := field 0xa0 (lit 0x406)')),
            ('WlanUnit', 'scUnitAuthority', ('if flags != 0x3ff goto bad', 'if flags != 0x1ff goto bad'),
             ('(eq flags (lit 0x3ff) yes no);', '(eq flags (lit 0x1ff) yes no);')),
            ('WlanUnit', 'scUnitQuiet', ('v = load32 m 0x34', 'v = load32 m 0x30'),
             ('dword 0x34 0x0', 'dword 0x30 0x0')),
            ('WlanUnit', 'scUnitCompletion', ('if status != tag goto bad', 'if status == tag goto bad'),
             ('eq status tag (eq head tail (ret (lit 0x82)) no) no', 'eq status tag no (eq head tail (ret (lit 0x82)) no)')),
            ('WlanUnit', 'scUnitSequence', BAD['WlanUnit'][:2],
             ('eq st rtps (command 0x84000000 0x9)', 'eq st rtps (command 0x44000000 0x9)')),
            ('WlanUnit', 'scUnitExtent', ('scDmaApart qpa 0x2000 root 0x9000', 'scDmaApart qpa 0x2000 root 0x8000'),
             ('avoid 0x58 0x9000', 'avoid 0x58 0x8000')),
            ('WlanUnit', 'scUnitDispatch', ('iqa = qpa | 0x800', 'iqa = qpa | 0x0'),
             ('(u c m phase q qpa tag : V) : R :=\n  let z := lit 0x0;\n  let one := lit 0x1;\n  let no := ret z;\n  let iqa := bor qpa (lit 0x800);', '(u c m phase q qpa tag : V) : R :=\n  let z := lit 0x0;\n  let one := lit 0x1;\n  let no := ret z;\n  let iqa := bor qpa (lit 0x0);')),
            ('WlanUnit', 'scUnitAdmission', ('store64 u 11 128', 'store64 u 10 128'),
             ('let fault := eq phase z no (write64 u (lit 0x80) (lit 0xb) no)', 'let fault := eq phase z no (write64 u (lit 0x80) (lit 0xa) no)')),
            ('WlanUnit', 'scUnitReadback', ('v = call scUnitExpect v phase 5 rt', 'v = call scUnitExpect v phase 6 rt'),
             ('checked 0x20 0x5 rt', 'checked 0x20 0x6 rt')),
            ('WlanUnit', 'scUnitRoute', ('base = call dmSelect p len 0xa3', 'base = call dmSelect p len 0xa2'),
             ('routeBase p len (lit 0xa3) selected', 'routeBase p len (lit 0xa2) selected')),
            ('XgGrant', 'xgExactRoute', BAD['XgGrant'][:2],
             ('eq x (lit 0x311e0f) rev no', 'eq x (lit 0x321e0f) rev no')),
            ('XgGrant', 'xgDirections',
             ('entry = pa + 0x6002', 'entry = pa + 0x6003'),
             ('leaf 0xb0 0x6002', 'leaf 0xb0 0x6003')),
            ('XgGrant', 'xgNoPhysicalAlias',
             ('scDmaApart sl 0x4000 pa 0x7000', 'scDmaApart sl 0x4000 pa 0x6000'),
             ('apart sl 0x4000 pa 0x7000', 'apart sl 0x4000 pa 0x6000')),
            ('XgGrant', 'xgTranslation',
             ('if 0x3fe00000 < iova', 'if 0x40000000 < iova'),
             ('lt (lit 0x3fe00000) p no', 'lt (lit 0x40000000) p no')),
            ('XgGrant', 'xgNoMaster',
             ('xgCheck s epoch 0x402', 'xgCheck s epoch 0x406'),
             ('xgCheck s epoch (lit 0x402) ret', 'xgCheck s epoch (lit 0x406) ret')),
            ('XgGrant', 'xgActiveOnly',
             ('if rights != 255', 'if rights != 254'),
             ('eq rights (lit 0xff) (xgCheck', 'eq rights (lit 0xfe) (xgCheck')),
            ('XgIdentify', 'xgQueueProfile',
             ('if v < 63 goto bad', 'if v < 62 goto bad'),
             ('lt (band cap (lit 0xffff)) (lit 0x3f) no', 'lt (band cap (lit 0xffff)) (lit 0x3e) no')),
            ('XgIdentify', 'xgIdentity',
             ('if v != 0x3130313730323231', 'if v != 0x3130313730323230'),
             ('field 0x40 0x3130313730323231', 'field 0x40 0x3130313730323230')),
            ('XgIdentify', 'xgFormat', BAD['XgIdentify'][:2],
             ('band x (lit 0xfcffffff)', 'band x (lit 0xfcfffffe)')),
            ('XgIdentify', 'xgGeometry',
             ('if count != 8001573552', 'if count != 8001573553'),
             ('eq count (lit 0x1dcee52b0)', 'eq count (lit 0x1dcee52b1)')),
            ('XgControl', 'xgLeaseWord',
             ('y = load64 p 640', 'y = load64 p 648'),
             ('read64 p (lit 0x280) (fun (y : V)', 'read64 p (lit 0x288) (fun (y : V)')),
            ('XgControl', 'xgClearQueues',
             ('if off < 0x7000 goto wipe', 'if off < 0x8000 goto wipe'),
             ('lt next (lit 0x7000) (towipe', 'lt next (lit 0x8000) (towipe')),
            ('XgControl', 'xgReservation',
             ('q = s + 464', 'q = s + 456'),
             ('init 0x1d0 one save', 'init 0x1c8 one save')),
            ('XgControl', 'xgBeforeEnable', BAD['XgControl'][:2],
             ('write64 bar (lit 0x28) iova', 'write64 bar (lit 0x30) iova')),
            ('XgControl', 'xgQueueReadback',
             ('v = load64 bar 48', 'v = load64 bar 40'),
             ('check read64 0x30 (plus iova', 'check read64 0x28 (plus iova')),
            ('XgQueue', 'xgDoorRange',
             ('store32 p cursor', 'store64 p cursor'),
             ('write32 (plus bar off) z cursor', 'write64 (plus bar off) z cursor')),
            ('XgQueue', 'xgExclusive',
             ('v = load64 s 464', 'v = load64 s 384'),
             ('check 0x1d0 slot', 'check 0x180 slot')),
            ('XgQueue', 'xgAdminPages',
             ('dma = iova + 20480', 'dma = iova + 16384'),
             ('(page 0x5000)', '(page 0x4000)')),
            ('XgQueue', 'xgReadOnly', BAD['XgQueue'][:2],
             ('field 0x0 (lit 0x2)', 'field 0x0 (lit 0x1)')),
            ('XgQueue', 'xgSqeImage',
             ('want = want | 0x100000002', 'want = want | 0x100000001'),
             ('let head := bor (shl cid (lit 0x10)) (lit 0x100000002)',
              'let head := bor (shl cid (lit 0x10)) (lit 0x100000001)')),
            ('XgQueue', 'xgReadBound',
             ('if 8 < blocks goto bad', 'if 9 < blocks goto bad'),
             ('lt (lit 0x8) blocks no (lt (sat', 'lt (lit 0x9) blocks no (lt (sat')),
            ('XgQueue', 'xgPublishRead',
             ('v = call xgKick s q cid 2', 'v = call xgKick s q cid 0'),
             ('let ring := xgKick s q cid (lit 0x2)', 'let ring := xgKick s q cid (lit 0x0)')),
            ('XgQueue', 'xgRetire',
             ('v = load64 q 64', 'v = load64 q 56'),
             ('clear 0x40 ack', 'clear 0x38 ack')),
            ('XgDrive', 'xgStopped',
             ('if v == 9 goto complete', 'if v == 5 goto complete'),
             ('eq v (lit 0x9) done', 'eq v (lit 0x5) done')),
            ('XgDrive', 'xgAdminOrder',
             ('p = a + 20480', 'p = a + 16384'),
             ('identify xgNamespace 0x5000', 'identify xgNamespace 0x4000')),
            ('XgDrive', 'xgSerial',
             ('if phase == 7 goto ready', 'if phase == 8 goto ready'),
             ('eq phase (lit 0x7) request poll', 'eq phase (lit 0x8) request poll')),
            ('XgDrive', 'xgLiveOnly',
             ('v = call xgRegisters s 0x460001', 'v = call xgRegisters s 0x460000'),
             ('xgRegisters s (lit 0x460001) (fun (ok : V) => eq ok one',
              'xgRegisters s (lit 0x460000) (fun (ok : V) => eq ok one')),
            ('XgDrive', 'xgQuarantine',
             ('store64 s 255 256', 'store64 s 7 256'),
             ('eq v z (write64 s (lit 0x100) (lit 0xff)', 'eq v z (write64 s (lit 0x100) (lit 0x7)')),
            ('XgDrive', 'xgCompletedRead', BAD['XgDrive'][:2],
             ('write64 s (lit 0x138) bytes', 'write64 s (lit 0x130) bytes')),
            ('XgDrive', 'xgNoRetry',
             ('if left < 2 goto bad', 'if left < 1 goto bad'),
             ('lt left (lit 0x2)', 'lt left (lit 0x1)')),
            ('XgDrive', 'xgOwner',
             ('if 12 < phase goto absent', 'if 13 < phase goto absent'),
             ('lt (lit 0xc) phase no (active phase)', 'lt (lit 0xd) phase no (active phase)')),
            ('XgDomain', 'xgDomainBounds',
             ('if bytes != 0x8000 goto bad', 'if bytes != 0x7000 goto bad'),
             ('eq bytes (lit 0x8000) (span', 'eq bytes (lit 0x7000) (span')),
            ('XgDomain', 'xgDomainApart',
             ('scDmaApart out 0x8000 g 160', 'scDmaApart out 0x8000 g 152'),
             ('sep out 0x8000 g 0xa0', 'sep out 0x8000 g 0x98')),
            ('XgDomain', 'xgDomainPreflight',
             ('v = call xgPreflight s epoch\nif v != 1', 'v = call xgPreflight s epoch\nif v == 1'),
             ('preflight s epoch (pass window)', 'preflight s epoch (fun (v : V) => eq v (lit 0x1) bad window)')),
            ('XgDomain', 'xgDomainPreflight',
             ('v = load64 s 96', 'v = load64 s 88'),
             ('window := read64 s (lit 0x60)', 'window := read64 s (lit 0x58)')),
            ('XgDomain', 'xgDomainMirror',
             ('if off < 80 goto match', 'if off < 72 goto match'),
             ('lt next (lit 0x50) (same', 'lt next (lit 0x48) (same')),
            ('XgDomain', 'xgDomainReserve',
             ('scDmaApart root 0x8000 cpu 4096', 'scDmaApart root 0x8000 cpu 0'),
             ('protect 0x78 0x1000', 'protect 0x78 0x0')),
            ('XgDomain', 'xgDomainReserve',
             ('want = root + 0x4000', 'want = root + 0x3000'),
             ('field s 0x28 (plus root (lit 0x4000))', 'field s 0x28 (plus root (lit 0x3000))')),
            ('XgDomain', 'xgDomainCold',
             ('if v != 31 goto bad', 'if v != 15 goto bad'),
             ('field 0x78 (lit 0x1f)', 'field 0x78 (lit 0xf)')),
            ('XgDomain', 'xgDomainCold',
             ('v = load64 g 136', 'v = load64 g 128'),
             ('field 0x88 z (ret root)', 'field 0x80 z (ret root)')),
            ('XgDomain', 'xgDomainFresh',
             ('if epoch <= v goto bad', 'if epoch < v goto bad'),
             ('lt v epoch (free root) bad', 'lt epoch v bad (free root)')),
            ('XgDomain', 'xgDomainWipe',
             ('if off < 0x8000 goto wipe', 'if off < 0x7000 goto wipe'),
             ('lt next (lit 0x8000)\n    (wipe', 'lt next (lit 0x7000)\n    (wipe')),
            ('XgDomain', 'xgDomainLeaves',
             ('v = pa + 0x1002', 'v = pa + 0x1003'),
             ('leaf 0x7008 0x1002', 'leaf 0x7008 0x1003')),
            ('XgDomain', 'xgDomainLeaves',
             ('v = pa + 0x2001', 'v = pa + 0x2002'),
             ('leaf 0x7010 0x2001', 'leaf 0x7010 0x2002')),
            ('XgDomain', 'xgDomainLeaves',
             ('store64 out v 0x7030', 'store64 out v 0x7038'),
             ('leaf 0x7030 0x6002', 'leaf 0x7038 0x6002')),
            ('XgDomain', 'xgDomainLinks',
             ('off = iova >> 18', 'off = iova >> 17'),
             ('pde := plus out (shr iova (lit 0x12))', 'pde := plus out (shr iova (lit 0x11))')),
            ('XgDomain', 'xgDomainLinks',
             ('store64 out 2 0x3008', 'store64 out 1 0x3008'),
             ('write64 out (lit 0x3008) (lit 0x2) pasid', 'write64 out (lit 0x3008) (lit 0x1) pasid')),
            ('XgDomain', 'xgDomainLinks',
             ('v = root + 0x4089\nstore64 out v 0x3000', 'v = root + 0x4109\nstore64 out v 0x3000'),
             ('child 0x3000 0x4089', 'child 0x3000 0x4109')),
            ('XgDomain', 'xgDomainLinks',
             ('store64 out v 16', 'store64 out v 8'),
             ('child 0x10 0x1001', 'child 0x8 0x1001')),
            ('XgDomain', 'xgDomainWords',
             ('if 0x7038 <= off goto absent', 'if 0x7040 <= off goto absent'),
             ('lt off (lit 0x7038) leaf zero', 'lt off (lit 0x7040) leaf zero')),
            ('XgDomain', 'xgDomainWords',
             ('if off == 16 goto bus', 'if off == 8 goto bus'),
             ('at 0x10 (entry 0x1001)', 'at 0x8 (entry 0x1001)')),
            ('XgDomain', 'xgDomainHeld',
             ('v = load64 g 152\nif v != rt', 'v = load64 g 152\nif v == rt'),
             ('field 0x98 rt start', 'read64 g (lit 0x98) (fun (v : V) => eq v rt bad start)')),
            ('XgDomain', 'xgDomainScan',
             ('if off < 0x8000 goto scan', 'if off < 0x7ff8 goto scan'),
             ('lt next (lit 0x8000) (scan', 'lt next (lit 0x7ff8) (scan')),
            ('XgDomain', 'xgDomainScan',
             ('if v != want goto bad\noff = off + 8\nif off < 0x8000', 'if v == want goto bad\noff = off + 8\nif off < 0x8000'),
             ('eq v want pass (ret z)', 'eq v want (ret z) pass')),
            ('DualRoot', 'dualRootOwner',
             ('if v != 255 goto bad', 'if v != 127 goto bad'),
             ('field 0x8 (lit 0xff) pair', 'field 0x8 (lit 0x7f) pair')),
            ('DualRoot', 'dualRootOwner',
             ('v = load64 d 40\nif v != 0x402', 'v = load64 d 40\nif v != 0x406'),
             ('field 0x28 (lit 0x402) cold', 'field 0x28 (lit 0x406) cold')),
            ('DualRoot', 'dualRootStorage',
             ('v = load64 d 0xc0\nif v != 0x9000', 'v = load64 d 0xc0\nif v != 0x8000'),
             ('size 0xc0 0x9000', 'size 0xc0 0x8000')),
            ('DualRoot', 'dualRootReserved',
             ('v = load64 d 0x180\nif v != 0x2000', 'v = load64 d 0x180\nif v != 0x1000'),
             ('size 0x180 0x2000', 'size 0x180 0x1000')),
            ('DualRoot', 'dualRootUnused',
             ('v = load64 d 0x398', 'v = load64 d 0x390'),
             ('free 0x390 0x398', 'free 0x390 0x390')),
            ('DualRoot', 'dualRootAdmission',
             ('v = load64 d 0xa0\nv = v | 0x400', 'v = load64 d 0xd0\nv = v | 0x400'),
             ('let result := read64 d (lit 0xa0)', 'let result := read64 d (lit 0xd0)')),
            ('DualRoot', 'dualRootContexts',
             ('store64 out v 16', 'store64 out v 8'),
             ('child 0xd0 0x10', 'child 0xd0 0x8')),
            ('DualRoot', 'dualRootContexts',
             ('v = load64 d 0xb8\nv = v + 0x1001', 'v = load64 d 0xd0\nv = v + 0x1001'),
             ('child 0xb8 0x8', 'child 0xd0 0x8')),
            ('DualRoot', 'dualRootIntervals',
             ('if 0x800000000000 < v', 'if 0x800000001000 < v'),
             ('lt (lit 0x800000000000) (plus a n) no ram', 'lt (lit 0x800000001000) (plus a n) no ram')),
            ('DualRoot', 'dualRootCommonUnit',
             ('dmSelect p n 0x100', 'dmSelect p n 0xa3'),
             ('route 0x100 (ret', 'route 0xa3 (ret')),
            ('DualRoot', 'dualRootRadio',
             ('v = load16 cfg 4\nif v != 0x402', 'v = load16 cfg 4\nif v != 0x406'),
             ('eq cmd (lit 0x402) arenas no', 'eq cmd (lit 0x406) arenas no')),
            ('DualRoot', 'dualRootRadio',
             ('want = load64 d 0x1c8', 'want = load64 d 0x1b8'),
             ('same 0x1c8 (bind a)', 'same 0x1b8 (bind a)')),
            ('DualRoot', 'dualRootStorageGrant',
             ('v = load64 s 120', 'v = load64 s 112'),
             ('field 0x78 0x118', 'field 0x70 0x118')),
            ('DualRoot', 'dualRootStorageGrant',
             ('v = load16 s 196\nif v != 0x402', 'v = load16 s 196\nif v != 0x406'),
             ('eq v (lit 0x402) ram no', 'eq v (lit 0x406) ram no')),
            ('DualRoot', 'dualRootStageBoth',
             ('xgDomain s epoch bar g out 0x8000', 'xgDomain s epoch bar g out 0x7000'),
             ('out (lit 0x8000) (accept', 'out (lit 0x7000) (accept')),
            ('DualRoot', 'dualRootReadBoth',
             ('scDomainCheck a epoch bar g out 0x9000', 'scDomainCheck a epoch bar g out 0x8000'),
             ('wifi a epoch bar (plus d (lit 0x200)) out (lit 0x9000) (same 0xb8', 'wifi a epoch bar (plus d (lit 0x200)) out (lit 0x8000) (same 0xb8')),
            ('DualRoot', 'dualRootReadBoth',
             ('want = load64 d 0xd0\nwant = want | 0x400', 'want = load64 d 0xb8\nwant = want | 0x400'),
             ('disk s epoch bar (plus d (lit 0x300)) out (lit 0x8000) (same 0xd0', 'disk s epoch bar (plus d (lit 0x300)) out (lit 0x8000) (same 0xb8')),
            ('DualRoot', 'dualRootSourceSlots',
             ('xg = load64 ptr 16', 'xg = load64 ptr 8'),
             ('entry 0xc8 0x10', 'entry 0xc8 0x8')),
            ('DualRoot', 'dualRootPair',
             ('a = load64 p 8\nb = load64 q 8', 'a = load64 p 0\nb = load64 q 0'),
             ('compare n m 0x8 next', 'compare n m 0x0 next')),
            ('DualRoot', 'dualRootPair',
             ('q = q + 24', 'q = q + 48'),
             ('let next := pair (plus q (lit 0x18)) p;\n  let both :=', 'let next := pair (plus q (lit 0x30)) p;\n  let both :=')),
            ('DualRoot', 'dualRootApertures',
             ('if 0x158 < off', 'if 0x170 < off'),
             ('lt (lit 0x158) off ram aperture', 'lt (lit 0x170) off ram aperture')),
            ('DualRoot', 'dualRootMatrix',
             ('if off < 0x1d0', 'if off < 0x1b8'),
             ('lt next (lit 0x1d0) (extent', 'lt next (lit 0x1b8) (extent')),
            ('DualRoot', 'dualRootBlank',
             ('if off < 0xd40', 'if off < 0xd38'),
             ('lt next (lit 0xd40) (empty', 'lt next (lit 0xd38) (empty')),
            ('DualRoot', 'dualRootScan',
             ('if off < 4096 goto scan', 'if off < 4088 goto scan'),
             ('lt next (lit 0x1000) (scan out sc', 'lt next (lit 0xff8) (scan out sc')),
            ('DualRoot', 'dualRootDestination',
             ('out = load64 d 0x98\noff = 0', 'out = load64 d 0xb0\noff = 0'),
             ('read64 d (lit 0x98) (fun (out : V) => wipe', 'read64 d (lit 0xb0) (fun (out : V) => wipe')),
            ('DualRoot', 'dualRootZero',
             ('if off < 4096 goto wipe', 'if off < 4088 goto wipe'),
             ('lt next (lit 0x1000) (wipe', 'lt next (lit 0xff8) (wipe')),
            ('DualRoot', 'dualRootOnlyBoth',
             ('if off != 16 goto compare', 'if off != 24 goto compare'),
             ('eq off (lit 0x10) (at xg)', 'eq off (lit 0x18) (at xg)')),
            ('DualRoot', 'dualRootSealWord',
             ('ptr = dst + off\nstore64 ptr v', 'ptr = src + off\nstore64 ptr v'),
             ('write64 (plus dst off) z v more', 'write64 (plus src off) z v more')),
            ('DualRoot', 'dualRootSameWord',
             ('if off < n goto match', 'if off < 8 goto match'),
             ('lt next n (match dst src n next)', 'lt next (lit 0x8) (match dst src n next)')),
            ('DualRoot', 'dualRootConstruct',
             ('v = call dualRootSources d epoch\nif v != 1 goto bad\ncall dualRootBuild', 'v = call dualRootSources d epoch\nif v == 1 goto bad\ncall dualRootBuild'),
             ('sources d epoch (ok (join rt))', 'sources d epoch (fun (v : V) => eq v (lit 0x1) no (join rt))')),
            ('DualRoot', 'dualRootCommit',
             ('store64 d rt 0x48', 'store64 d epoch 0x48'),
             ('write64 d (lit 0x48) rt seal', 'write64 d (lit 0x48) epoch seal')),
            ('DualRoot', 'dualRootRelease',
             ('if v != 0x12000', 'if v != 0x11000'),
             ('field 0x510 (lit 0x12000)', 'field 0x510 (lit 0x11000)')),
            ('DualRoot', 'dualRootRelease',
             ('v = load64 d 0x508\nif v != rt', 'v = load64 d 0x48\nif v != rt'),
             ('field 0x508 rt size', 'field 0x48 rt size')),
            ('DualRoot', 'dualRootRecheck',
             ('v = call dualRootSame dst s 0x100', 'v = call dualRootSame dst s 0x80'),
             ('same (plus d (lit 0xc40)) s (lit 0x100) (ok images)', 'same (plus d (lit 0xc40)) s (lit 0x80) (ok images)')),
            ('DualRoot', 'dualRootOrigin',
             ('first = d + 0x80', 'first = d + 0x98'),
             ('extent d (plus d (lit 0x80)) (lit 0x80)', 'extent d (plus d (lit 0x98)) (lit 0x80)')),
            ('DualRoot', 'dualRootFirstWord',
             ('off = 0\n# cut match dst src n off', 'off = 8\n# cut match dst src n off'),
             ('match dst src n (lit 0x0)', 'match dst src n (lit 0x8)')),
            ('DualUnit', 'dualUnitRelease',
             ('if v != 0x8000 goto bad', 'if v != 0x7000 goto bad'),
             ('released 0xd0 0xd0 0xd8 0x8000', 'released 0xd0 0xd0 0xd8 0x7000')),
            ('DualUnit', 'dualUnitBounds',
             ('scDmaApart u 8192 m 4096', 'scDmaApart u 4096 m 4096'),
             ('separate u 0x2000 m 0x1000', 'separate u 0x1000 m 0x1000')),
            ('DualUnit', 'dualUnitWindow',
             ('v = load64 c 168\nif v != 0x402 goto bad', 'v = load64 c 168\nif v != 0x406 goto bad'),
             ('field 0xa8 (lit 0x402) (rights', 'field 0xa8 (lit 0x406) (rights')),
            ('DualUnit', 'dualUnitAuthority',
             ('if flags != 0x7ff goto bad', 'if flags != 0x5ff goto bad'),
             ('eq flags (lit 0x7ff) yes no', 'eq flags (lit 0x5ff) yes no')),
            ('DualUnit', 'dualUnitVisibility',
             ('if v != 4 goto bad', 'if v != 2 goto bad'),
             ('ranges pa (lit 0x80) (plus pa (lit 0x1000)) (lit 0x4)',
              'ranges pa (lit 0x80) (plus pa (lit 0x1000)) (lit 0x2)')),
            ('DualUnit', 'dualUnitRoutes', BAD['DualUnit'][:2],
             ('visit 0xa3 (visit 0x100', 'visit 0xa3 (visit 0xa3')),
            ('DualUnit', 'dualUnitRoot',
             ('want = load64 d 0xa0', 'want = load64 d 0xb8'),
             ('check d epoch (fun (rt : V) => eq rt z no (read64 d (lit 0xa0)',
              'check d epoch (fun (rt : V) => eq rt z no (read64 d (lit 0xb8)')),
            ('DualUnit', 'dualUnitImage',
             ('scUnitImage q qpa tag', 'scUnitImage q qpa qpa'),
             ('image q qpa tag (fun (v : V)', 'image q qpa qpa (fun (v : V)')),
            ('DualUnit', 'dualUnitDispatch',
             ('scUnitIssue m phase iqa rt reply', 'scUnitIssue m phase iqa iqa reply'),
             ('issue m phase iqa rt answer', 'issue m phase iqa iqa answer')),
            ('DualUnit', 'dualUnitEntry',
             ('if 9 < phase goto stale', 'if 10 < phase goto stale'),
             ('lt (lit 0x9) phase no fresh', 'lt (lit 0xa) phase no fresh')),
            ('DualUnit', 'dualUnitAdmission',
             ('store64 u 11 128', 'store64 u 10 128'),
             ('let fault := eq phase z no (write64 u (lit 0x80) (lit 0xb) no)',
              'let fault := eq phase z no (write64 u (lit 0x80) (lit 0xa) no)')),
            ('XgLeaseMap', 'xgLeaseSource',
             ('pd = load64 d 0x248', 'pd = load64 d 0x348'),
             ('read64 d (lit 0x248) (begin out root pa)', 'read64 d (lit 0x348) (begin out root pa)')),
            ('XgLeaseMap', 'xgLeaseRadioScan',
             ('if off < 0x9000 goto radio', 'if off < 0x8ff8 goto radio'),
             ('lt next (lit 0x9000) (radio d out', 'lt next (lit 0x8ff8) (radio d out')),
            ('XgLeaseMap', 'xgLeaseDiskScan',
             ('if off < 0x8000 goto disk', 'if off < 0x7ff8 goto disk'),
             ('lt next (lit 0x8000) (disk d out', 'lt next (lit 0x7ff8) (disk d out')),
            ('XgLeaseMap', 'xgLeaseRadioState',
             ('v = load64 s 0xf00', 'v = load64 s 0xf08'),
             ('at 0xf00 z layout', 'at 0xf08 z layout')),
            ('XgLeaseMap', 'xgLeasePreserved',
             ('rt = load64 d 0xa0', 'rt = load64 d 0xd0'),
             ('let root := read64 d (lit 0xa0)', 'let root := read64 d (lit 0xd0)')),
            ('XgLeaseMap', 'xgLeaseBoth',
             ('v = load64 t 40', 'v = load64 t 32'),
             ('read64 t (lit 0x28) (fun (v : V) => eq v rt bound no)',
              'read64 t (lit 0x20) (fun (v : V) => eq v rt bound no)')),
            ('XgLeaseMap', 'xgLeaseIdentity',
             ('v = call dualRootSame s c 120', 'v = call dualRootSame s c 88'),
             ('dualRootSame s c (lit 0x78) (ok addr)', 'dualRootSame s c (lit 0x58) (ok addr)')),
            ('XgLeaseMap', 'xgLeaseNoSubstitute',
             ('if stage != 0 goto active', 'if stage != 1 goto active'),
             ('eq stage z off bound', 'eq stage (lit 0x1) off bound')),
            ('XgLeaseMap', 'xgLeaseTranslation',
             BAD['XgLeaseMap'][:2],
             ('scUnitBack m (lit 0xa) (bor pa (lit 0x800)) rt (ok reply)',
              'scUnitBack m (lit 0xa) (bor pa (lit 0x800)) (bor pa (lit 0x800)) (ok reply)')),
            ('XgLeaseMap', 'xgLeaseBoundary',
             ('if v != 9 goto bad', 'if v != 5 goto bad'),
             ('status 0x464001 0x9', 'status 0x464001 0x5')),
            ('XgLease', 'xgLeaseOrigin',
             ('off = 0\n# cut scan', 'off = 8\n# cut scan'),
             ('scan p n (lit 0x0)\n\ndef Plan_', 'scan p n (lit 0x8)\n\ndef Plan_')),
            ('XgLease', 'xgLeaseEveryZero',
             ('off = off + 8', 'off = off + 16'),
             ('let next := plus off (lit 0x8)', 'let next := plus off (lit 0x10)')),
            ('XgLease', 'xgLeaseTerminal',
             ('if v != 128 goto bad', 'if v != 96 goto bad'),
             ('eq v (lit 0x80) tag no', 'eq v (lit 0x60) tag no')),
            ('XgLease', 'xgLeaseFresh',
             ('if v <= now goto bad', 'if v < now goto bad'),
             ('lt now expiry fresh no', 'lt expiry now no fresh')),
            ('XgLease', 'xgLeaseReadWindow',
             ('v = load64 t 288\nif v != 2', 'v = load64 t 288\nif v != 1'),
             ('at 0x120 (lit 0x2) (at 0x128', 'at 0x120 (lit 0x1) (at 0x128')),
            ('XgLease', 'xgLeaseFrozen',
             ('v = call dualRootSame p q 96', 'v = call dualRootSame p q 16'),
             ('(lit 0x60)\n    (fun (v : V) => eq v one (lt one stage',
              '(lit 0x10)\n    (fun (v : V) => eq v one (lt one stage')),
            ('XgLease', 'xgLeasePaired',
             ('if p != 8 goto bad', 'if p != 7 goto bad'),
             ('eq stage (lit 0x4) (exact 0x8)', 'eq stage (lit 0x4) (exact 0x7)')),
            ('XgLease', 'xgLeaseAuthority',
             ('v = load64 t 160\nif v != 0x402', 'v = load64 t 160\nif v != 0x406'),
             ('eq sc (lit 0x402) witness no', 'eq sc (lit 0x406) witness no')),
            ('XgLease', 'xgLeaseConsume',
             ('v = load64 t 280', 'v = load64 t 368'),
             ('at t 0x118 n (ret', 'at t 0x170 n (ret')),
            ('XgLease', 'xgLeaseOutcome',
             ('if result != 3 goto bad', 'if result != 2 goto bad'),
             ('eq result (lit 0x3) bytes no) stop', 'eq result (lit 0x2) bytes no) stop')),
            ('XgLease', 'xgLeaseSingleAction',
             ('op = 3\ngoto run', 'op = 2\ngoto run'),
             ('send (lit 0x3) z z', 'send (lit 0x2) z z')),
            ('XgLease', 'xgLeaseTransport',
             BAD['XgLease'][:2],
             ('xgDrive c epoch rights op arg n (fun (v : V)',
              'xgDrive c epoch (lit 0xff) op arg n (fun (v : V)')),
            ('XgLease', 'xgLeaseCommitSeal',
             ('store64 u v 168', 'store64 u v 176'),
             ('write64 u (lit 0xa8) (plus s (lit 0x1)) (read64',
              'write64 u (lit 0xb0) (plus s (lit 0x1)) (read64')),
            ('XgLease', 'xgLeaseOwner',
             ('if v != 10 goto absent', 'if v != 9 goto absent'),
             ('eq p (lit 0xa) state no', 'eq p (lit 0x9) state no')),
            ('XgLease', 'xgLeaseDispatch',
             ('v = call xgLeaseUnit t m rt', 'v = call xgLeaseUnit t m c'),
             ('xgLeaseUnit t m rt (ok (xgLeaseBar', 'xgLeaseUnit t m c (ok (xgLeaseBar')),
            ('XgMediation', 'xgMediateSingleStore',
             ('store16 p want 4', 'store16 p want 6'),
             ('write16 p (lit 0x4) (lit want) back', 'write16 p (lit 0x6) (lit want) back')),
            ('XgMediation', 'xgMediateSingleStore',
             ('next = call xgLease d u m epoch serial now',
              'next = call xgLease d u m epoch serial serial'),
             ('xgLease d u m epoch serial now step', 'xgLease d u m epoch serial serial step')),
            ('XgMediation', 'xgMediateSingleStore',
             ('if v != old goto fault', 'if v == old goto fault'),
             ('eq v (lit old) issue fault', 'eq v (lit old) fault issue')),
            ('XgMediation', 'xgMediateSingleStore',
             ('want = 0x402', 'want = 0x406'),
             ('change 0x406 0x402', 'change 0x406 0x406')),
            ('XgMediation', 'xgMediateAuthority',
             ('if v != 0x20402 goto bad', 'if v != 0x10406 goto bad'),
             ('(right 0x20402) none', '(right 0x10406) none')),
            ('XgMediation', 'xgMediateAuthority',
             ('v = call xgLeaseBlank a 520', 'v = call xgLeaseBlank a 512'),
             ('let none := xgLeaseBlank a (lit 0x208) ret;',
              'let none := xgLeaseBlank a (lit 0x200) ret;')),
            ('XgMediation', 'xgMediateIdentity',
             ('v = load16 u 1412', 'v = load16 u 1414'),
             ('read16 u (lit 0x584) (fun (v : V)', 'read16 u (lit 0x586) (fun (v : V)')),
            ('XgMediation', 'xgMediateAuthority',
             ('v = call dualRootSame a t 448', 'v = call dualRootSame a t 288'),
             ('let ticket := dualRootSame a (plus u (lit 0x400)) (lit 0x1c0)',
              'let ticket := dualRootSame a (plus u (lit 0x400)) (lit 0x120)')),
            ('XgMediation', 'xgMediateOnlyBme',
             ('x = x ^ 0x400000000', 'x = x ^ 0x1000400000000'),
             ('eq (bxor x (lit 0x400000000)) y tail', 'eq (bxor x (lit 0x1000400000000)) y tail')),
            ('XgMediation', 'xgMediateExclusive',
             ('store64 u 254 288', 'store64 u 0 288'),
             ('write64 u slot (lit 0xfe) held', 'write64 u slot (lit 0x0) held')),
            ('XgMediation', 'xgMediateSingleStore',
             BAD['XgMediation'][:2],
             ('write16 p (lit 0x4) (lit want) back', 'write32 p (lit 0x4) (lit want) back')),
            ('XgMediation', 'xgMediateSingleStore',
             ('if next == 1 goto grant', 'if stage == 1 goto grant'),
             ('eq next one grant', 'eq stage one grant')),
            ('XgMediation', 'xgMediateSingleStore',
             ('if next == 8 goto revoke', 'if next == 7 goto revoke'),
             ('eq next (lit 0x8) revoke', 'eq next (lit 0x7) revoke')),
            ('XgMediation', 'xgMediateSingleStore',
             ('if v != want goto fault', 'if v != want goto commit'),
             ('eq v (lit want) checked fault', 'eq v (lit want) checked commit')),
            ('WlanAntenna', 'scAntSelect',
             ('v = rx << 20', 'v = rx << 16'),
             ('(shl rx (lit 0x14));\n  let mask', '(shl rx (lit 0x10));\n  let mask')),
            ('WlanAntenna', 'scAntVersion',
             ('v = call scVersion p size 0x198', 'v = call scVersion p size 0x98'),
             ('version p size (lit 0x198) (fun (pair', 'version p size (lit 0x98) (fun (pair')),
            ('WlanAntenna', 'scAntEmit', BAD['WlanAntenna'][:2],
             ('write32 tb z (lit 0x20198)', 'write32 tb z (lit 0x20199)')),
            ('WlanAntenna', 'scAntRetire',
             ('if v != 0x20198 goto bad', 'if v != 0x30198 goto bad'),
             ('eq header (lit 0x20198) release no', 'eq header (lit 0x30198) release no')),
            ('WlanRuntime', 'scRunClosed',
             ('if v != 4 goto bad', 'if v != 3 goto bad'),
             ('let done := was 0xe00 (lit 0x4)', 'let done := was 0xe00 (lit 0x3)')),
            ('WlanRuntime', 'scRunCopy',
             ('scCopy dst src 512', 'scCopy dst src 504'),
             ('(lit 0x200) (fun (v : V) => eq v one pub', '(lit 0x1f8) (fun (v : V) => eq v one pub')),
            ('WlanRuntime', 'scRunStart',
             ('limit = now + 2000000', 'limit = now + 2000001'),
             ('let commit := write64 s (lit 0xa8) (plus now (lit 0x1e8480))',
              'let commit := write64 s (lit 0xa8) (plus now (lit 0x1e8481))')),
            ('WlanRuntime', 'scRunExpired', BAD['WlanRuntime'][:2],
             ('lt now limit ok no', 'lt limit now no ok')),
            ('WlanRuntime', 'scRunFinish',
             ('store64 s 13\nrearm:', 'store64 s 14\nrearm:'),
             ('write64 s z (lit 0xd) rearm', 'write64 s z (lit 0xe) rearm')),
            ('WlanRuntime', 'scRunSingle',
             ('if head != 6 goto bad', 'if head != 7 goto bad'),
             ('let ack := eq head (lit 0x6)', 'let ack := eq head (lit 0x7)')),
            ('WlanRuntime', 'scRunTimeout',
             ('scRunClock s step note\nif v != 1', 'scRunClock s step note\nif v == 1'),
             ('eq v (lit 0x1) live fault', 'eq v (lit 0x1) fault live')),
            ('WlanRuntime', 'scRunIssue',
             ('scPort a epoch step 31 bar', 'scPort a epoch step 30 bar'),
             ('let port := issue a epoch step (lit 0x1f)', 'let port := issue a epoch step (lit 0x1e)')),
            ('CoreIdle', 'ciLps0',
             ('if v != 0x200000 goto bad', 'if v != 0 goto bad'),
             ('eq (band v (lit 0xff200000)) (lit 0x200000)', 'eq (band v (lit 0xff200000)) z')),
            ('CoreIdle', 'ciEpoch',
             ('want = epoch + 1', 'want = epoch + 0'),
             ('eq phase z (bound s t phase (plus epoch (lit 0x1))',
              'eq phase z (bound s t phase (plus epoch (lit 0x0))')),
            ('CoreIdle', 'ciOneShot',
             ('if serial <= last goto bad', 'if serial < last goto bad'),
             ('lt last serial room bad', 'lt serial last bad room')),
            ('CoreIdle', 'ciOneShot',
             ('if v != 63 goto bad', 'if v != 62 goto bad'),
             ('check 0x18 (lit 0x3f)', 'check 0x18 (lit 0x3e)')),
            ('CoreIdle', 'ciArm',
             ('v = call ciSample s old t 0', 'v = call ciSample s old t 1'),
             ('ciSample s e t z (pass ready)', 'ciSample s e t (lit 0x1) (pass ready)')),
            ('CoreIdle', 'ciParkOnly',
             ('if phase != 1 goto bad', 'if phase != 2 goto bad'),
             ('eq phase (lit 0x1) (pmAbort', 'eq phase (lit 0x2) (pmAbort')),
            ('CoreIdle', 'ciNoLostWake', BAD['CoreIdle'][:2],
             ('eq pending z sleep cancel', 'eq pending z cancel sleep')),
            ('CoreIdle', 'ciNoLostWake',
             ('if seq != old goto cancel', 'if seq == old goto cancel'),
             ('eq seq old (eq pending z sleep cancel) cancel', 'eq seq old cancel (eq pending z sleep cancel)')),
            ('CoreIdle', 'ciWakeGate',
             ('v = pending & armed', 'v = pending | armed'),
             ('eq (band pending mask) pending event', 'eq (bor pending mask) pending event')),
            ('CoreIdle', 'ciWakeGate',
             ('if v == fresh goto bad', 'if v != fresh goto bad'),
             ('eq v fresh bad check', 'eq v fresh check bad')),
            ('CoreIdle', 'ciThaw',
             ('v = call pmFinish s epoch\nif v != 1', 'v = call pmFinish s epoch\nif v == 1'),
             ('eq v one thaw bad', 'eq v one bad thaw')),
            ('SdwId', 'sdwPing',
             ('v = ping & 0x555554', 'v = ping & 0x555555'),
             ('let attached := eq (band ping (lit 0x555554))', 'let attached := eq (band ping (lit 0x555555))')),
            ('SdwId', 'sdwPack',
             ('slots = slots << 4', 'slots = slots << 3'),
             ('let pack := advance (bor (shl slots (lit 0x4))', 'let pack := advance (bor (shl slots (lit 0x3))')),
            ('SdwId', 'sdwUnicast',
             ('if 11 < dev goto bad\nif roster', 'if 12 < dev goto bad\nif roster'),
             ('lt (lit 0xb) dev bad link', 'lt (lit 0xc) dev bad link')),
            ('SdwId', 'sdwBurst', BAD['SdwId'][:2],
             ('word 0x20 0x20005000', 'word 0x20 0x30005000')),
            ('SdwId', 'sdwCompletion',
             ('v = irq & 0xfffffffffffffff5', 'v = irq & 0xfffffffffffffef5'),
             ('let ready := band irq (lit 0xfffffffffffffff5)', 'let ready := band irq (lit 0xfffffffffffffef5)')),
            ('SdwId', 'sdwAck',
             ('v = word & 0xffff00ff', 'v = word & 0xffff00fd'),
             ('eq (band word (lit 0xffff00ff)) one', 'eq (band word (lit 0xffff00fd)) one')),
            ('SdwId', 'sdwIdentity',
             ('if id == 0x3201fa355701', 'if id == 0x3201fa355601'),
             ('eq id (lit 0x3201fa355701)', 'eq id (lit 0x3201fa355601)')),
            ('SdwId', 'sdwFresh',
             ('mask = bit * 15', 'mask = bit * 14'),
             ('let used := band (mul bit (lit 0xf))', 'let used := band (mul bit (lit 0xe))')),
            ('SdwId', 'sdwCoverage',
             ('v = load32 s 92', 'v = load32 s 88'),
             ('let end := check 0x5c', 'let end := check 0x58')),
            ('SdwId', 'sdwDiscover',
             ('c = call sdwScan ping3 2', 'c = call sdwScan ping3 1'),
             ('addresses ping3 0x2', 'addresses ping3 0x1')),
            ('SdwId', 'sdwReceipt',
             ('if v != ping goto bad\n# cut accept', 'if v == ping goto bad\n# cut accept'),
             ('eq v ping run bad', 'eq v ping bad run')),
            ('SdwId', 'sdwTerminal',
             ('store64 s next 24', 'store64 s book 24'),
             ('write64 s (lit 0x18) next (write64 s z done', 'write64 s (lit 0x18) book (write64 s z done')),
            ('XgRetire', 'xgRetireAuthority',
             ('if flags != 0x200ff goto bad', 'if flags != 0x100ff goto bad'),
             ('allow 0x200ff', 'allow 0x100ff')),
            ('XgRetire', 'xgRetireReclean',
             ('want = pa + 4224', 'want = pa + 4096'),
             ('at 0x1e8 (plus pa (lit 0x1080))', 'at 0x1e8 (plus pa (lit 0x1000))')),
            ('XgRetire', 'xgRetireSource',
             ('pd = load64 d 0x248', 'pd = load64 d 0x240'),
             ('read64 d (lit 0x248) (start out root arg)', 'read64 d (lit 0x240) (start out root arg)')),
            ('XgRetire', 'xgRetireRadio',
             ('if off < 0x9000 goto radio', 'if off < 0x8000 goto radio'),
             ('lt next (lit 0x9000) (radio', 'lt next (lit 0x8000) (radio')),
            ('XgRetire', 'xgRetireDisk',
             ('if off < 0x8000 goto disk', 'if off < 0x7000 goto disk'),
             ('lt next (lit 0x8000) (disk', 'lt next (lit 0x7000) (disk')),
            ('XgRetire', 'xgRetireAbsent',
             ('v = call xgLeaseBlank p 4080', 'v = call xgLeaseBlank p 4072'),
             ('let rest := xgLeaseBlank (plus j (lit 0x10)) (lit 0xff0)',
              'let rest := xgLeaseBlank (plus j (lit 0x10)) (lit 0xfe8)')),
            ('XgRetire', 'xgRetireBinding',
             ('v = call dualRootSame p d 0x440', 'v = call dualRootSame p d 0x438'),
             ('d (lit 0x440) (ok ranges)', 'd (lit 0x438) (ok ranges)')),
            ('XgRetire', 'xgRetireJoint',
             ('v = call xgRetireVisible t', 'v = call xgRetireVisible d'),
             ('ok (xgRetireVisible t ret)', 'ok (xgRetireVisible d ret)')),
            ('XgRetire', 'xgRetireShutdown',
             ('v = call xgLeaseReceipt u c t 9', 'v = call xgLeaseReceipt u c t 5'),
             ('xgLeaseReceipt u c t stopped (ok image)', 'xgLeaseReceipt u c t (lit 0x5) (ok image)')),
            ('XgRetire', 'xgRetireDisconnect', BAD['XgRetire'][:2],
             ('write64 joint (lit 0x10) z echo', 'write64 joint (lit 0x8) z echo')),
            ('XgRetire', 'xgRetireDisconnect',
             ('v = call scUnitBuild batch phys tag', 'v = call scUnitBuild batch pa tag'),
             ('scUnitBuild batch phys tag (ok', 'scUnitBuild batch pa tag (ok')),
            ('XgRetire', 'xgRetireHealth',
             ('if v != 0xc4000000 goto bad', 'if v != 0x44000000 goto bad'),
             ('eq v (lit 0xc4000000) (scUnitHealth', 'eq v (lit 0x44000000) (scUnitHealth')),
            ('XgRetire', 'xgRetireFence',
             ('if head != 256 goto bad', 'if head != 128 goto bad'),
             ('eq head tail (ret (lit 0xa))', 'eq head (lit 0x80) (ret (lit 0xa))')),
            ('XgRetire', 'xgRetireBound',
             ('if 8 < phase goto bad', 'if 9 < phase goto bad'),
             ('lt (lit 0x8) phase (ret (lit 0x0))', 'lt (lit 0x9) phase (ret (lit 0x0))')),
            ('XgRetire', 'xgRetireDispatch',
             ('store64 m 256 0x88', 'store64 m 224 0x88'),
             ('write64 m (lit 0x88) (lit 0x100)', 'write64 m (lit 0x88) (lit 0xe0)')),
            ('XgRetire', 'xgRetireOwner',
             ('v = load64 u 288\nif v != 9', 'v = load64 u 288\nif v != 8'),
             ('eq v (lit 0x9) clock fault', 'eq v (lit 0x8) clock fault')),
            ('XgRetire', 'xgRetireQuarantine',
             ('if next == 0 goto fault', 'if next == 0 goto absent'),
             ('eq next z fault (eq next', 'eq next z (ret z) (eq next')),
            ('XgRetire', 'xgRetireQuarantine',
             ('v = phase + 1\nif next != v', 'v = phase + 0\nif next != v'),
             ('eq next (plus phase (lit 0x1)) commit', 'eq next (plus phase (lit 0x0)) commit')),
        )
        for name, law, impl, plan in cases:
            with self.subTest(module=name, law=law):
                self._reject(name, {name: impl, name + 'Plan': plan}, law)

    def _reject(self, name, changes, target):
        tmp = Path(tempfile.mkdtemp(dir=self.work))
        original = (io.HERE / 'XpsIo.form').read_text()
        for unit in (*io.MODULES, *(n + 'Plan' for n in io.MODULES), 'XpsWords'):
            source = unit + '.form'
            data = (io.HERE / source).read_text()
            if unit in changes:
                before, after = changes[unit]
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
        self.assertTrue(f'{target} failed type checking'.encode() in log,
                        f'{target}: {log[-512:]!r}')
        self.assertFalse(list(out.iterdir()))

    def test_linked_instruction(self):
        # Keep the ELF map and its entry intact. Alter the first procedure.
        self._reject_byte(0, 1)

    def test_linked_dma_permission(self):
        # vtPrepare: change ACQ (slot 2) from device-write to read/write.
        # The exact mov $2, or and store to PT+16 sequence occurs once.
        acq = bytes.fromhex('48 c7 c1 02 00 00 00 48 09 c8 48 89 45 c8 '
                            '48 8b 45 90 48 8b 4d c8 48 89 48 10')
        self.assertEqual(self.text.count(acq), 1)
        self._reject_byte(self.text.index(acq) + 3, 2519)

    def test_linked_vtd_port(self):
        # vpAfter: clear DW in the high-half store to IOTLB_REG.
        cmd = bytes.fromhex('48 b9 00 00 03 90 00 00 00 00 89 88 fc 00 00 00')
        self.assertEqual(self.text.count(cmd), 1)
        self._reject_byte(self.text.index(cmd) + 4, 6169)

    def test_linked_pad_port_data(self):
        # Redirect the posted dword without changing either RAW read.
        tx = bytes.fromhex('48 8b 45 e8 48 8b 4d c8 89 48 10 48 8b 45 e8 8b 40 34')
        self.assertEqual(self.text.count(tx), 1)
        self._reject_byte(self.text.index(tx) + 10, 6481)
        # Redirect the receive dword without changing its data check.
        rx = bytes.fromhex('48 8b 45 f0 8b 40 10 48 89 45 d8 48 8b 45 d8 48 b9 00 f7 ff ff')
        self.assertEqual(self.text.count(rx), 1)
        self._reject_byte(self.text.index(rx) + 6, 6497)

    def test_linked_pad_port_abort(self):
        # TX_ABRT_SOURCE displacement, not the following CLR_TX_ABRT.
        code = bytes.fromhex('48 8b 45 f0 8b 80 80 00 00 00 48 89 45 e0 48 8b 45 f8 48 8b 40 78')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 6, 6606)

    def test_linked_pad_link_completion(self):
        # plStep: only port result 2 may send the completion to psEvent.
        code = bytes.fromhex('48 8b 45 c8 48 c7 c1 02 00 00 00 48 39 c8 75 52 '
                             '48 8b 7d f8 48 c7 c6 01 00 00 00')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 7, 6769)

    def test_linked_sc_identity(self):
        # scPci: change 8086:e440 to 8086:e441 in the movabs immediate.
        pci = bytes.fromhex('48 b9 86 80 40 e4 00 00 00 00')
        self.assertEqual(self.text.count(pci), 1)
        self._reject_byte(self.text.index(pci) + 4, 2932)

    def test_linked_sc_bind_wake(self):
        # scBind: change the offset of the private terminal power record.
        code = bytes.fromhex('48 8b 45 f8 48 c7 c1 40 dd 00 00 48 01 c8 48 89 45 b8')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 7, 3874)

    def test_linked_sc_nvm_sequence(self):
        # scProbePost: Q0 command index 2 must match its descriptor and reply.
        command = bytes.fromhex('48 c7 c1 02 0c 02 00 89 08')
        self.assertEqual(self.text.count(command), 1)
        self._reject_byte(self.text.index(command) + 5, 4816)

    def test_linked_sc_close_latch(self):
        # scClose: an active failure must store 5 (fault), never 4 (success).
        latch = bytes.fromhex('48 8b 45 c0 48 c7 c1 05 00 00 00 48 89 08 '
                              '48 c7 c0 00 00 00 00 c9 c3')
        self.assertEqual(self.text.count(latch), 1)
        self._reject_byte(self.text.index(latch) + 7, 5176)

    def test_linked_sc_peripheral_read(self):
        # scPrph: change the data port, keeping the selector store intact.
        read = bytes.fromhex('89 88 48 04 00 00 48 8b 45 f8 8b 80 50 04 00 00')
        self.assertEqual(self.text.count(read), 1)
        self._reject_byte(self.text.index(read) + 12, 5292)

    def test_linked_sc_split_address(self):
        # scCsrLoad: alter only the upper dword store's displacement.
        pair = bytes.fromhex('89 88 18 01 00 00 48 8b 45 f0 48 c7 c1 00 00 00 00 '
                             '89 88 1c 01 00 00')
        self.assertEqual(self.text.count(pair), 1)
        self._reject_byte(self.text.index(pair) + 19, 5341)

    def test_linked_sc_port_latch(self):
        # scPort: never publish the normal terminal cursor after a fault.
        # Include the success return before this latch, distinguishing scService.
        latch = bytes.fromhex('48 c7 c0 01 00 00 00 c9 c3 48 8b 45 c8 '
                              '48 c7 c1 0f 00 00 00 48 89 88 00 0f 00 00')
        self.assertEqual(self.text.count(latch), 1)
        self._reject_byte(self.text.index(latch) + 16, 5569)

    def test_linked_sc_reset(self):
        # scAck: redirect the shutdown request, keeping the doorbell word.
        code = bytes.fromhex('48 8b 45 e0 48 c7 c1 03 00 00 00 89 88 30 01 00 00')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 13, 5644)

    def test_linked_sc_mask(self):
        # scFlushIssue: drop RXQ0 from the shutdown FH mask.
        code = bytes.fromhex('48 8b 45 e8 48 c7 c1 01 00 2b 00 89 88 04 28 00 00')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 7, 5752)

    def test_linked_sc_readback(self):
        # scFlushOpen: change only the FH mask source displacement.
        code = bytes.fromhex('48 8b 45 e0 8b 80 04 28 00 00 48 89 45 c8 48 8b 45 e0')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 6, 5792)

    def test_linked_sc_off(self):
        # scOff: redirect the APM GP store while retaining its guarded operand.
        code = bytes.fromhex('48 8b 45 e0 48 8b 4d a8 89 48 24 48 8b 7d f8 48 8b 75 f0')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 10, 5826)

    def test_linked_sc_wake_rf(self):
        # scWakeId: redirect the RF identity dword, leaving REV intact.
        code = bytes.fromhex('8b 40 28 48 89 45 f0 48 8b 45 f8 8b 80 9c 00 00 00')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 13, 5846)

    def test_linked_sc_wake_seal(self):
        # scWake: alter the ready serial after the final identity check.
        code = bytes.fromhex('48 c7 c1 00 20 00 00 48 89 48 30 48 c7 c0 04 00 00 00')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 4, 5920)

    def test_linked_sc_service_identity(self):
        # scSenseTake: compare against the wrong private record.
        code = bytes.fromhex('48 8b 45 f8 48 8b 80 78 dd 00 00')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 7, 5944)

    def test_linked_sc_service_gp(self):
        # scSenseTake: change the GP displacement only.
        code = bytes.fromhex('4c 89 4d d0 48 8b 45 d8 8b 40 24 48 89 45 c8 48 8b 45 c8')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 10, 5935)

    def test_linked_sc_service_irq(self):
        # scSenseTake: redirect the second raw cause read.
        code = bytes.fromhex('48 89 45 b0 48 8b 45 d8 8b 80 08 28 00 00 48 89 45 a8 48 8b 45 f8')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 10, 5952)

    def test_linked_sc_service_grant(self):
        # scService: change the late grant comparison, not the basic grant.
        code = bytes.fromhex('48 39 c8 72 21 48 8b 45 e0 48 c7 c1 1f 1f 03 00 48 39 c8')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 13, 6005)

    def test_linked_sc_domain_pasid(self):
        # scDomain: PASID 0 second-stage translation must be present.
        code = bytes.fromhex('48 c7 c1 89 00 00 00 48 09 c8 48 89 45 c0')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 3, 6898)

    def test_linked_sc_domain_context(self):
        # scDomain: upper context slot for 00:14.3, not a nearby function.
        code = bytes.fromhex('48 89 88 60 14 00 00 48 8b 45 c8')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 3, 6903)

    def test_linked_sc_unit_enable(self):
        # Inject one-shot SIRTP into the TE command, retaining QIE.
        code = bytes.fromhex('48 b9 00 00 00 84 00 00 00 00 89 48 18 48 c7 c0 09 00 00 00')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 5, 7318)

    def test_linked_xg_read_opcode(self):
        # xgRequest: change the READ opcode immediate in the descriptor.
        code = bytes.fromhex('4c 89 45 d8 48 8b 45 f8 48 c7 c1 02 00 00 00 48 89 08 '
                             '48 8b 45 f8 48 8b 4d f0 48 89 48 08')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 11, 7825)

    def test_linked_xg_domain_acq(self):
        # XgDomain: grant an illicit device read of the admin completion page.
        acq = bytes.fromhex('48 89 88 00 70 00 00 48 8b 45 b8 48 c7 c1 02 10 00 00')
        self.assertEqual(self.text.count(acq), 1)
        self._reject_byte(self.text.index(acq) + 14, 8208)

    def test_linked_xg_domain_present(self):
        # Clear the PASID-table P bit immediately after DID 2.
        present = bytes.fromhex('48 c7 c1 02 00 00 00 48 89 88 08 30 00 00 '
                                '48 8b 45 c8 48 c7 c1 89 40 00 00')
        self.assertEqual(self.text.count(present), 1)
        self._reject_byte(self.text.index(present) + 21, 8229)

    def test_linked_xg_domain_root(self):
        # Move only the bus-1 lower-half root store by one byte.
        bus = bytes.fromhex('48 89 48 10 48 8b 45 c8 48 c7 c1 00 04 00 00')
        self.assertEqual(self.text.count(bus), 1)
        self._reject_byte(self.text.index(bus) + 3, 8236)

    def test_linked_dual_root_radio(self):
        # Move only the bus-0 upper store. The next load is the XG table PA.
        code = bytes.fromhex('48 89 48 08 48 8b 45 f8 48 8b 80 d0 00 00 00')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 3, 8560)

    def test_linked_dual_root_disk(self):
        # Move only the bus-1 lower store in the new root.
        code = bytes.fromhex('48 8b 45 f0 48 8b 4d d8 48 89 48 10 48 c7 c0 01 00 00 00')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 11, 8563)

    def test_linked_dual_root_release(self):
        # Corrupt the external release-length comparison, not the load.
        code = bytes.fromhex('48 8b 80 10 05 00 00 48 89 45 e8 48 8b 45 e8 48 c7 c1 00 20 01 00')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 19, 8651)

    def test_linked_dual_unit_authority(self):
        # Drop queue-publication bit 8 from the late TE ticket comparison.
        code = bytes.fromhex('48 8b 45 b0 48 c7 c1 ff 07 00 00 48 39 c8 75 7a')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 8, 8719)

    def test_linked_lease_header(self):
        # The sole allowed drift in the first PCI qword is XG BME. Do
        # not silently mask a simultaneous change to the I/O enable bit.
        code = bytes.fromhex('48 8b 45 e0 48 b9 ff ff ff ff fb ff ff ff 48 21 c8')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 10, 9028)

    def test_linked_lease_direction(self):
        # Owner authorization must designate READ, not another operation.
        code = bytes.fromhex('20 01 00 00 48 89 45 e8 48 8b 45 e8 48 c7 c1 02 00 00 00')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 15, 9152)

    def test_linked_lease_authority(self):
        # An active service call requires the full fresh owner ticket.
        code = bytes.fromhex('48 8b 45 d8 48 c7 c1 ff 20 00 00 48 39 c8 0f 85 b3')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 7, 9247)

    def test_linked_lease_consumed(self):
        # Shift only the load of the independently acknowledged byte count.
        code = bytes.fromhex('48 39 c8 75 25 48 8b 45 e8 48 8b 80 18 01 00 00 48 89 45 d8')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 12, 9276)

    def test_linked_lease_terminal(self):
        # Only the joint installer's actual phase 10 is a handoff.
        code = bytes.fromhex('48 8b 45 b0 48 c7 c1 0a 00 00 00 48 39 c8 0f 85 56 02 00 00')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 7, 9347)

    def test_linked_lease_quarantine(self):
        # A failed transition must invalidate the actual lease stage.
        code = bytes.fromhex('48 8b 45 f0 48 c7 c1 ff 00 00 00 48 89 88 a0 00 00 00')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 14, 9388)

    def test_linked_mediation(self):
        # Mutate a single byte in the linked executable, not in the input
        # assembly. The post-store read must be the *second* load of +4.
        for row, offset, encoded in [
            (9413, 9, '48 8b 45 c8 48 c7 c1 06 04 01 00 48 39 c8'),  # grant right
            (9416, 9, '48 8b 45 c8 48 c7 c1 02 04 02 00 48 39 c8'),  # revoke right
            (9430, 10, '48 8b 45 f0 48 b9 00 00 00 00 04 00 00 00 48 31 c8'),  # BME delta
            (9457, 9, '4c 8b 45 d8 4c 8b 4d d0 e8 62 f9 ff ff'),  # xgLease rel32
            (9472, 3, '48 c7 c0 06 04 00 00 48 89 45 a0'),  # grant value
            (9476, 3, '48 c7 c0 02 04 00 00 48 89 45 a0'),  # revoke value
            (9480, 8, '48 8b 45 b0 48 8b 4d a0 66 89 48 04'),  # word store prefix
            (9481, 12, '66 89 48 04 48 8b 45 b0 48 0f b7 40 04'),  # readback offset
            (9490, 7, '48 8b 45 f0 48 c7 c1 ff 00 00 00 48 89 88 20 01 00 00'),  # quarantine
        ]:
            with self.subTest(row=row):
                code = bytes.fromhex(encoded)
                self.assertEqual(self.text.count(code), 1)
                self._reject_byte(self.text.index(code) + offset, row)

    def test_linked_pad_confirm(self):
        # Bound rows preceding PadConfirm.
        prior = 2622
        for index, offset, encoded in [
            (9, 4, '48 c7 c1 34 02 00 00 66 89 48 02'),  # GET_REPORT -> SET_REPORT
            (35, 6, '48 c7 c1 04 00 04 03 48 39 c8'),  # Mode 3 -> 2
        ]:
            with self.subTest(row=prior + index):
                code = bytes.fromhex(encoded)
                self.assertEqual(self.text.count(code), 1)
                self._reject_byte(self.text.index(code) + offset, prior + index)

    def test_linked_sc_antenna_opcode(self):
        # Change TX_ANT_CONFIGURATION_CMD, keeping its group and sequence.
        code = bytes.fromhex('48 c7 c1 98 01 02 00 89 08 48 8b 45 a0 48 c7 c1 04 00 00 00')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 3, 9555)

    def test_linked_sc_runtime_grant(self):
        # Require the runtime grant, not first-load neutral settings.
        code = bytes.fromhex('48 c7 c1 1f 1f 06 00 48 39 c8 0f 85 e6 02 00 00')
        self.assertEqual(self.text.count(code), 1)
        self._reject_byte(self.text.index(code) + 5, 9767)

    def test_linked_core_idle(self):
        # Flip the owner mask or one control-flow decision at a time.
        for row, offset, encoded in [
            (9864, 7, '48 8b 45 d8 48 c7 c1 3f 00 00 00 48 39 c8 75 41 48 8b 45 e8'),  # all owners
            (9899, 14, '48 8b 45 e8 48 c7 c1 01 00 00 00 48 39 c8 75 17 48 8b 7d f8 48 8b 75 f0 e8 1a e2 fd ff'),  # park-only abort
            (9916, 14, '48 8b 45 d0 48 c7 c1 00 00 00 00 48 39 c8 75 37 48 8b 45 e8 48 8b 40 20'),  # pending wake
            (9942, 11, '48 8b 45 b8 48 8b 4d b0 48 39 c8 76 63 48 8b 45 f8 48 8b 40 18'),  # new wake count
        ]:
            with self.subTest(row=row):
                code = bytes.fromhex(encoded)
                self.assertEqual(self.text.count(code), 1)
                self._reject_byte(self.text.index(code) + offset, row)

    def test_linked_soundwire(self):
        # Repeat DEVID_1 instead of reading DEVID_0, drop the ACK bit,
        # or substitute 3556 for 3557 in the UID 2 comparison.
        base = 9969  # Number of linked propositions preceding SdwId.
        for row, offset, encoded in [
            (42, 4, '48 c7 c1 00 50 00 20 48 09 c8'),
            (72, 2, '48 b9 ff 00 ff ff 00 00 00 00'),
            (96, 3, '48 b9 01 57 35 fa 01 32 00 00'),
        ]:
            with self.subTest(row=base + row):
                code = bytes.fromhex(encoded)
                self.assertEqual(self.text.count(code), 1)
                self._reject_byte(self.text.index(code) + offset, base + row)

    def test_linked_xg_retire(self):
        # Move the joint bus-1 lower store. Then shorten the sole IQT post.
        for row, offset, encoded in [
            (10392, 14, '48 8b 45 c8 48 c7 c1 00 00 00 00 48 89 48 10 48 8b 45 c8 48 8b 40 10'),
            (10470, 8, '48 8b 45 e0 48 c7 c1 00 01 00 00 48 89 88 88 00 00 00'),
        ]:
            with self.subTest(row=row):
                code = bytes.fromhex(encoded)
                self.assertEqual(self.text.count(code), 1)
                self._reject_byte(self.text.index(code) + offset, row)

    def _reject_byte(self, offset, row):
        q = self.work / 'quote'
        twin = self.work / 'drivers.elf'
        body = bytearray(twin.read_bytes())
        self.assertEqual(body[4096:4096+len(self.text)], self.text)
        body[4096+offset] ^= 1
        bad = self.work / 'changed.elf'
        bad.write_bytes(body)
        result = subprocess.run(['bash', q / 'machine/check.sh', ROOT / 'form', 'linux', bad,
                                 ','.join(io.MODULES)], cwd=self.work, capture_output=True,
                                env={'LC_ALL': 'C', 'PATH': '/usr/bin:/bin', 'TMPDIR': str(self.work)},
                                timeout=120)
        self.assertEqual(result.returncode, 1)
        self.assertIn(f'Bound{row} failed type checking'.encode(), result.stdout + result.stderr)


if __name__ == '__main__':
    unittest.main()
