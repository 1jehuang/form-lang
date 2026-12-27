"""Exercise independent access laws directly, bypassing publisher hash checks."""
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parent
ROOT = KERNEL.parents[1]
ACCESS = KERNEL / 'access'


class AccessLaws(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = Path(tmp.name)
        inputs = (ACCESS / 'inputs.sha256').read_text().splitlines()
        for source in [*(ROOT / 'FormLang').glob('*.form'),
                       *(ROOT / line.split()[1] for line in inputs),
                       *ACCESS.glob('*.form')]:
            shutil.copyfile(source, self.work / source.name)

    def check_law(self, root, declaration, *changes):
        def check():
            return subprocess.run([ROOT / 'form', '--check', root + '.form'], cwd=self.work,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  text=True, timeout=240)

        clean = check()
        self.assertEqual(clean.returncode, 0, clean.stdout)
        for name, old, new in changes:
            path = self.work / (name + '.form')
            source = path.read_text()
            # The CPS selector is repeated in its local witnesses. Move those
            # together to reach the independent law, not a stale intermediate.
            self.assertIn(old, source)
            if not name.endswith('Flow'):
                self.assertEqual(source.count(old), 1, (name, old))
            path.write_text(source.replace(old, new))
        mutant = check()
        self.assertEqual(mutant.returncode, 1, mutant.stdout)
        self.assertNotRegex(mutant.stdout.lower(), 'budget exhausted|exceeded.*budget|out of fuel')
        self.assertIn(f'declaration {declaration} failed type checking', mutant.stdout)

    def test_futex_straddle(self):
        # The second read now crosses the end of the 16-byte grant.
        self.check_law('AccessFutex', 'xftTimeBody',
                       ('Futex', 'ns = load64 ptr 8', 'ns = load64 ptr 9'),
                       ('FutexFlow', 'read64 ptr (lit 0x8) (fun (ns : V)',
                        'read64 ptr (lit 0x9) (fun (ns : V)'))

    def test_shutdown_writes_outside_frame(self):
        self.check_law('AccessShutdown', 'sdStopSafe',
                       ('Local', 'store64 p state 24', 'store64 p state 56'),
                       ('ChannelFlow', 'write64 p (lit 0x18) state', 'write64 p (lit 0x38) state'))

    def test_shutdown_slot_width(self):
        # A nine-byte observation is not protected by an eight-byte separation.
        self.check_law('AccessLoanRam', 'lbPreserve',
                       ('AccessLoanRam', 'view (srLoad m t eight) (srLoad', 'view (srLoad m t (succ eight)) (srLoad'))

    def test_ring_straddle(self):
        self.check_law('AccessLoanSpan', 'lbOverlap',
                       ('AccessLoanSpan', 'srStore lbMark zero eight zero', 'srStore lbMark zero seven zero'))

    def test_reuse_peer_reset(self):
        # Change the second endpoint only. Keep the checked flow and both
        # local PairReset witnesses consistent with the bad implementation.
        self.check_law('LoanInit', 'liSpine',
                       ('Local', 'store64 r 0 131088\nerr = call fdInstall a',
                        'store64 r 1 131088\nerr = call fdInstall a'),
                       ('ChannelFlow', 'write64 peerRing (lit 0x20010) z',
                        'write64 peerRing (lit 0x20010) (lit 0x1)'),
                       ('ChannelFlow', 'write64 b1 (lit 0x20010) z',
                        'write64 b1 (lit 0x20010) (lit 0x1)'))

    def test_loan_commit_offset(self):
        self.check_law('LoanCommit', 'lcRead',
                       ('LoanCommit', 'srStore (srStore m t eight n) u eight d',
                        'srStore (srStore m t eight n) (succ u) eight d'))

    def test_loan_frame_crossing(self):
        # Checking only the base of a write does not protect high memory.
        self.check_law('LoanFrame', 'lfAbove',
                       ('LoanFrame', 'Le (add a n) top', 'Le a top'))

    def test_count_first_counterexample(self):
        # Count one and carrier one is safe. Only the unpaired zeroing of
        # the count makes this witness refute the former implementation.
        self.check_law('LoanMiddle', 'lmCounterexample',
                       ('LoanMiddle', 'srStore lmRam zero eight zero', 'srStore lmRam zero eight one'))

    def test_write_payload(self):
        # Select the branch destination, not the value committed to RAM.
        self.check_law('EdgeRam', 'erOn',
                       ('EdgeRam', '(take trap : Bit) => v)', '(take trap : Bit) => d)'))

    def test_loan_clear_not_one(self):
        # With any count other than one, a full carrier write can only
        # be a clear. Compare the value, not two large address terms.
        shutil.copyfile(ACCESS / 'test/ClearOnly.form', self.work / 'ClearOnly.form')
        self.check_law('ClearOnly', 'clearOnly',
                       ('ClearOnly', ': Eq Nat v zero :=', ': Eq Nat v one :='))

    def test_loan_grant_operand(self):
        self.check_law('LoanOperand', 'wgRow',
                       ('LoanGrant', 'W (add addr off) eight val ->',
                        'W (add addr off) eight zero ->'))

    def test_loan_suffix_grant(self):
        self.check_law('SuffixGuard', 'sgGuarded',
                       ('SuffixGuard', 'e (g zero) p', 'e (guards zero) p'))

    def test_loan_grant_last_byte(self):
        self.check_law('LoanPermission', 'lpObserve',
                       ('LoanPermission', 'Lt i eight -> SrOutside (add j i) a n',
                        'Lt i seven -> SrOutside (add j i) a n'))

    def test_loan_boot_cut(self):
        # The property only starts at publication. Rewinding by the
        # length of the boot prefix is not a valid splice.
        self.check_law('LoanResident', 'lhCut',
                       ('LoanResident', 'P (shFinal (spRun s (add n i) start)) :=',
                        'P (shFinal (spRun s n start)) :='))

    def test_loan_row_position(self):
        self.check_law('LoanPlacement', 'wpAt',
                       ('LoanPlacement', '(sgIn b l a r) (add (wpCount l) i)',
                        '(sgIn b l a r) (succ (add (wpCount l) i))'))

    def test_loan_carrier_displacement(self):
        self.check_law('LoanOffsets', 'woCarrier',
                       ('LoanOffsets', '(encS32 ib10 ib00 ib02 ib00) (alLit lwx20010)',
                        '(encS32 ib10 ib00 ib02 ib00) (alLit lwx20008)'),
                       ('LoanOffsets', 'woWide (alBits lwx10) lwx20010',
                        'woWide (alBits lwx10) lwx20008'))

    def test_loan_store_register(self):
        self.check_law('LoanInstruction', 'wrU',
                       ('LoanInstruction', 'stack r (srStore m (sxData x r) eight (r one)) w',
                        'stack r (srStore m (sxData x r) eight (r zero)) w'))

    def test_loan_count_tick(self):
        self.check_law('LoanWindow', 'wwWindow',
                       ('LoanWindow', '(WwAt s a six n)))', '(WwAt s a five n)))'))

    def test_ticket_destination(self):
        self.check_law('AccessTicket', 'xtAt',
                       ('AccessTicket', 'Eq Nat (swAdd a i) d -> use i k',
                        'Eq Nat (swAdd a k) d -> use i k'))

    def test_lease_generation(self):
        self.check_law('Lease', 'ls_exact',
                       ('Lease', 'upd (lsGen s) k (succ (lsGen s k))', 'upd (lsGen s) k (lsGen s k)'))

    def test_capability_width(self):
        self.check_law('CapabilityRules', 'cpFits',
                       ('CapabilityRules', '(cpBytes n)) (cpBytes w)', '(cpBytes d)) (cpBytes w)'))

    def test_comparison_carry(self):
        self.check_law('CapabilityBound', 'ccbLift',
                       ('CapabilityBound', 'ArchIf (ArchXor a b) b c', 'ArchIf (ArchXor a b) a c'))

    def test_edge_charge(self):
        self.check_law('SystemInvariant', 'svRun',
                       ('SystemInvariant', 'spEdge q t a k d', 'spEdge q t a zero d'))

    def test_protected_offset(self):
        self.check_law('AccessInvariant', 'viInstall',
                       ('AccessInvariant', '(SvByte (add b j) start) start\n',
                        '(SvByte b start) start\n'))

    def test_floor(self):
        self.check_law('AccessShape', 'ahShape',
                       ('Pages', 'local room limit\nif va < 0x400000 goto bad', 'local room limit\nif va < 0x200000 goto bad'),
                       ('FaultFlow', '(va count : V) : R :=\n  lt va (lit 0x400000)', '(va count : V) : R :=\n  lt va (lit 0x200000)'))

    def test_descent(self):
        self.check_law('AccessWalk', 'awStep',
                       ('Pages', 'shift = shift - 9', 'shift = shift - 8'),
                       ('WalkFlow', 'sat shift (lit 0x9)', 'sat shift (lit 0x8)'))

    def test_pool_link(self):
        self.check_law('AccessPool', 'akEffects',
                       ('Pages', 'store64 head link', 'store64 head frame'),
                       ('FaultFlow', 'write64 pgPool (lit 0x0) link', 'write64 pgPool (lit 0x0) frame'))

    def test_fill_destination(self):
        self.check_law('AccessDemand', 'afDestination',
                       ('Pages', 'store64 slot bits\ncall kInvalidate va\nreturn 1',
                        'store64 va bits\ncall kInvalidate va\nreturn 1'),
                       ('DemandFlow', 'store dst (lit 0x0)', 'store va (lit 0x0)'))

    def test_byte_store(self):
        self.check_law('AccessBytes', 'bfLast',
                       ('AccessBytes', 'srStore m (add b d) eight v q', 'srStore m (add b d) seven v q'))

    def test_byte_tail(self):
        self.check_law('AccessByteSpan', 'bdTail',
                       ('AccessByteSpan', 'srLoad (srStore m a (succ n) v) (succ a) n',
                        'srLoad (srStore m a (succ n) v) a n'))

    def test_entry_high_digit(self):
        self.check_law('AccessEntryBound', 'bqProof1',
                       ('AccessEntryBound', 'bqInv (bqAt bqK2 perms)', 'bqInv (bqAt bqK1 perms)'),
                       ('AccessEntryBound', 'bqFlip (bqAt bqK2 perms)', 'bqFlip (bqAt bqK1 perms)'))

    def test_text_bypass(self):
        self.check_law('AccessText', 'xtCheck',
                       ('Supervisor', 'ok = call userOk source chunk 0\nif ok == 0 goto failed',
                        'ok = call userOk source chunk 0\nif ok != 0 goto failed'),
                       ('AdapterFlow', 'eq ok z (ret z) (copy src dst cap used size)',
                        'eq ok z (copy src dst cap used size) (ret z)'))

    def test_text_source(self):
        self.check_law('AccessText', 'xtLoad',
                       ('Supervisor', 'ch = load8 source\nstore8 dst ch', 'ch = load8 dst\nstore8 dst ch'),
                       ('AdapterFlow', 'read8 src z (fun (ch : V) =>', 'read8 dst z (fun (ch : V) =>'))

    def test_uname_bypass(self):
        self.check_law('AccessUname', 'xuSafe',
                       ('Platform', 'ok = call userOk out 390 1\nif ok == 0 goto fault',
                        'ok = call userOk out 390 1\nif 1 == 0 goto fault'),
                       ('PlatformFlow', 'eq ok z (ret (wrap z (lit PlatformHexe)))\n      (clear dst size',
                        'eq (lit PlatformHex1) z (ret (wrap z (lit PlatformHexe)))\n      (clear dst size'))

    def test_uname_extent(self):
        self.check_law('AccessUname', 'xuSafe',
                       ('Platform', 'call kZero out 390', 'call kZero out 391'),
                       ('PlatformFlow', 'clear dst size (fun (ignored : V) =>',
                        'clear dst (lit 0x187) (fun (ignored : V) =>'))

    def test_stride(self):
        self.check_law('AccessScan', 'azWalk',
                       ('AccessScan', 'prev (add p asPage)', 'prev (add p (add asPage asPage))'))

    def test_write_grant(self):
        self.check_law('AccessFresh', 'afWrite2',
                       ('AccessFresh', 'ayFlag yes (aeEntry phys two)',
                        'ayFlag yes (alLit (wAnd 0xfffffffffffffffd (pgEntry (aeWord phys) (aeWord two))))'))

    def test_entry_write(self):
        self.check_law('Leaves', 'entry2',
                       ('Leaves', 'writebit = Pte_write_mask & perms;', 'writebit = Pte_write_mask & upper;'))

    def test_mapped_byte(self):
        self.check_law('GlobalLoad', 'gbMiss',
                       ('GlobalBytes', 'upd (put (succ x)) x v', 'upd (put (succ x)) x zero'))

    def test_mapped_address(self):
        self.check_law('GlobalLoad', 'gbAgree',
                       ('GlobalBytes', 'cons (m x) (r (succ x))', 'cons (m (succ x)) (r (succ x))'))

    def test_peer(self):
        self.check_law('GlobalVisibility', 'gbPair',
                       ('GlobalVisibility', 'Eq Nat (m j) (u j)) : LoMem', 'Eq Nat (m j) (m j)) : LoMem'))

    def test_interrupt(self):
        self.check_law('GlobalActive', 'gcDelivery',
                       ('GlobalBus', 'spEdge yes t a k', 'spEdge no t a k'))

    def test_history(self):
        self.check_law('GlobalChronicle', 'gaUnder',
                       ('GlobalChronicle', 'GaEdge p c t k (gaStart h)', 'GaEdge p (gaStart h) t k c'))

    def test_partial(self):
        self.check_law('GlobalBusResult', 'gxFaultAtomic',
                       ('GlobalBus', 'srStore m dst (meWrite t k) out', 'srStore m dst (succ (meWrite t k)) out'))

    def test_raw(self):
        self.check_law('GlobalBusRead', 'gxLowRaw',
                       ('GlobalBus', 'device pc stack r w t a', 'device pc stack r m t a'))

    def test_abi(self):
        self.check_law('GuardInput', 'goRdi',
                       ('GuardCode', 'goNext so_S x k', 'goNext so_S y k'))

    def test_result(self):
        self.check_law('GuardResult', 'goOutcome',
                       ('GuardCode', 'target k (goReload slot k r m) m', 'target k r m'))

    def test_branch(self):
        self.check_law('GuardBranch', 'goBranchTaken',
                       ('GuardCode', 'pick SoOp same so_I so_J', 'pick SoOp same so_J so_I'))

    def test_segment(self):
        self.check_law('ElfMemory', 'gemZero',
                       ('ElfBase', 'pick Nat (geIn b e j) zero', 'pick Nat (geIn b e j) one'))

    def test_boot_cli(self):
        self.check_law('BootDecode', 'guDecoded',
                       ('BootDecode', 'upd w zero zero', 'upd w zero one'))

    def test_boot_modrm(self):
        self.check_law('BootDecode', 'guDecoded',
                       ('BootDecode', 'beq (gukH b) ib05', 'beq (gukH b) ibf6'))

    def test_boot_program(self):
        self.check_law('BootChain', 'guChain',
                       ('BootProgram', 'guCons guCli', 'guCons guCld'))

    def test_boot_issue(self):
        self.check_law('BootIssue', 'gubRun',
                       ('BootIssue', 'gxUse p c r m w t o', 'gxUse p c r m r t o'))

    def test_walk_erasure(self):
        self.check_law('WalkVisible', 'gmPeeks',
                       ('GlobalWalk', '(gmRead m a d) zero', '(gmRead m a d) one'))

    def test_walk_span(self):
        self.check_law('WalkVisible', 'gmPeeks',
                       ('GlobalWalk', 'lguardSpan v (add a d) eight', 'lguardSpan v (add a d) seven'))

    def test_audit_dual(self):
        self.check_law('AuditDevice', 'gvWide',
                       ('AuditProbe', '(a n : Nat) => yes', '(a n : Nat) => no'))

    def test_audit_operands(self):
        self.check_law('AuditDevice', 'gvBus',
                       ('AuditProbe', '=> gvTry t src dst k', '=> gvTry t dst src k'))

    def test_audit_width(self):
        self.check_law('AuditOrd', 'gvOrdinary',
                       ('AuditProbe', 'gvTry (sxTag a) j j k', 'gvTry (sxTag a) j j zero'))

    def test_audit_control(self):
        self.check_law('AuditStep', 'gvStep',
                       ('AuditProbe', 'pick GvAsk stop gvSkip', 'pick GvAsk bad gvSkip'))

    def test_audit_irq(self):
        self.check_law('AuditStep', 'gvStep',
                       ('AuditProbe', 'send pc stack r w', 'send pc stack w r'))

    def test_audit_prefix(self):
        self.check_law('AuditTwin', 'gvTwin',
                       ('AuditPrefix', 'shFinal (spRun s i c)', 'shFinal (spRun s (succ i) c)'))

    def test_reset_leaf_backedge(self):
        self.check_law('ResetSites', 'rxRun32',
                       ('ResetDecode', 'w ib11 (rzMore r)', 'w ib12 (rzMore r)'))

    def test_reset_wide_reissue(self):
        self.check_law('ResetSites', 'rxRun40',
                       ('ResetDecode', 'w ib24 (rzMore r)', 'w ib24 yes'))

    def test_reset_high_source(self):
        self.check_law('ResetSites', 'rxRun29',
                       ('ResetDecode', 'four) (r two) zero no', 'four) (r zero) zero no'))

    def test_reset_replay(self):
        self.check_law('ResetTrace', 'spProjection',
                       ('SystemPrefix', 'join c b t a k (r d)', 'join c b t a k (r c)'))

    def test_reset_countdown(self):
        self.check_law('ResetInduct', 'rziEntry',
                       ('ResetModel', '(isZero n) stop top', '(isZero n) top stop'))

    def test_reset_nx(self):
        self.check_law('ResetSites', 'rxLiteral18',
                       ('ResetDecode', 'lift ibba (raw two)', 'lift ibba (raw zero)'))

    def test_reset_write_bit(self):
        self.check_law('ResetSites', 'rxRun27',
                       ('ResetDecode', '(mov (rzOr r))', '(mov r)'))

    def test_reset_loop_stride(self):
        self.check_law('ResetSites', 'rxRun31',
                       ('ResetDecode', 'rzAdd r four eight', 'rzAdd r four four'))

    def test_reset_stale_rw_span(self):
        # Keep the relocated small-page base and ELF end fixed. Reusing the
        # former post-table slack must fail the exact upper-bound witness.
        self.check_law('ResetBounds', 'rzSmallCells',
                       ('ResetBounds', '(alBits 0x22f030)', '(alBits 0x174030)'))

    def test_reset_pre_burst_rw_span(self):
        self.check_law('ResetBounds', 'rzSmallCells',
                       ('ResetBounds', '(alBits 0x22f030)', '(alBits 0x1ad030)'))

    def test_reset_stride(self):
        self.check_law('ResetBounds', 'rzbCell',
                       ('ResetBase', 'add b (mul i eight)', 'add b (mul i four)'))

    def test_reset_high_offset(self):
        self.check_law('ResetRead', 'rzRead',
                       ('ResetBase', '(add d four) four y', '(add d three) four y'))


    def test_boot_offset(self):
        self.check_law('KernelArchitecture', 'kaStart',
                       ('KernelArchitecture', 'spstate r (kfLoad b bytes m) w',
                        'spstate r (kfLoad (succ b) bytes m) w'))

    def test_fetch_offset(self):
        self.check_law('KernelReadback', 'krTick',
                       ('KernelReadback', 'krIns (erRam c) (siIp b l i)',
                        'krIns (erRam c) (succ (siIp b l i))'))

    def test_write_footprint(self):
        self.check_law('EdgeRam', 'erOn',
                       ('EdgeRam', 'srStore m base n v', 'srStore m (succ base) n v'))

    def test_user_write_is_not_a_read(self):
        self.check_law('KernelPolicy', 'kaWrite',
                       ('KernelPolicy', 'probe yes a n -> rule yes a n :=',
                        'probe yes a n -> rule no a n :='))


if __name__ == '__main__':
    unittest.main()
