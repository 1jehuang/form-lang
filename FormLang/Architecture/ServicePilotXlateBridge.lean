import FormLang.Architecture.ServicePilotPopXlate
import FormLang.Architecture.ServicePilotReadyClose

/-! `X86.xlate` on the live supervisor state agrees with `ServicePilotPopXlate.phys`.

`live b raw t` is `ServicePilotReadyDerive.supervisor b raw t` after
`MOV CR3, r` with `r` holding `jobCR3 b t` (every register of `supervisor`
does). Its TLB and paging-structure caches are empty, CPL is 0, and its
memory is `tableWordView raw`.

* `walk_lo`: from a `Tables` memory, the hardware walk from `root t` of any
  `v < 2 MiB` ends in the supervisor 2 MiB PD leaf (entry 131) with frame
  `v / 4096 * 4096`, `u = false`, `w = true`.
* `xlate_lo`: `(X86.xlate (live b raw t) v false).1 = some v` for `v < 2 MiB`,
  given `ByteTables b raw` (the only memory premise) and `accept b`.
* `xlate_slot`: on the 22 frame slots this equals `phys b t`.
* `liveTr`/`restoreL`: the POPs of `restorePath` read at `liveTr b raw r`,
  the live translation; `restoreL_eq` (= `restorePath`), `restoreL_eq_X`
  (= `ServicePilotPopXlate.restoreX`).
* `ready`: `ServicePilotPopXlate.ready` restated over `restoreL`. Its
  `ByteTables` premise is discharged by `ServicePilotReadyClose.frame_tables`.

Remaining model boundary (named, not discharged here): the POP reads are
modelled as one `xlate` per slot on the freshly loaded state; the A-bit
writes and TLB fills of earlier slot reads are not threaded into later ones.
Each later read would hit an identical TLB entry for the same 4 KiB page, but
that sequential threading is not proved here. -/
namespace FormLang.Architecture.ServicePilotXlateBridge
open Backend.X64 Guest BootPair ServiceRun ServiceCertificate ServiceHandoff ServiceReuse
open X86 X86.Ni Sys.KBootPages BootCacheLive BootCacheWalk ServicePilotTlb ServicePilotFrame
  ServicePilotIretLink ServicePilotTlbReuse ServicePilotTableBridge
  ServicePilotGprRestore ServicePilotPopXlate
open BootInterrupt (regs frame)

/-- The supervisor state after `MOV CR3, r` (`r` arbitrary: all registers hold
`jobCR3 b t`). -/
def live (b : ByteArray) (raw : Nat → Nat) (t : Tenant) (r : Nat := 0) : MSt :=
  (step (.movCr3 r) (ServicePilotReadyDerive.supervisor b raw t)).1

private theorem entry_same {b : ByteArray} (cert : Sys.KBootPages.check b = true) {m : Nat → Nat}
    (tables : Tables b m) (t : Tenant) (l : Nat) (hl : l < 4) (i : Nat) (hi : i < 512) :
    Same (m ((Sys.KBootPages.root t + l) * 4096 + i)) (expected t l i) := by
  have h := tables t l hl i hi
  rwa [checked cert t l hl i hi] at h

private theorem tables_upd {b : ByteArray} {m : Nat → Nat} (tables : Tables b m) (a : Nat) :
    Tables b (upd m a (setA (m a))) :=
  tables_preserved tables (sameMem_upd _ _ _ (same_setA _))

/-- The hardware walk from `root t` of a low address: the supervisor 2 MiB leaf. -/
theorem walk_lo {b : ByteArray} (cert : Sys.KBootPages.check b = true) {m : Nat → Nat}
    (tables : Tables b m) (t : Tenant) (v : Nat) (lo : v < 2^21) :
    ∃ L, (walkL v 3 (Sys.KBootPages.root t * 4096) true true false m).1 = some L ∧
      L.frame = v / 4096 * 4096 ∧ L.u = false ∧ L.w = true := by
  have i3 : idx v 3 = 0 := by unfold idx; rw [Nat.div_eq_of_lt (by omega)]
  have i2 : idx v 2 = 0 := by unfold idx; rw [Nat.div_eq_of_lt (by omega)]
  have i1 : idx v 1 = 0 := by unfold idx; rw [Nat.div_eq_of_lt (by omega)]
  -- level 3
  have s3 := entry_same cert tables t 0 (by decide) 0 (by decide)
  simp only [Nat.add_zero] at s3
  have p3 : present (m (Sys.KBootPages.root t * 4096)) = true := by
    rw [same_present s3]; cases t <;> rfl
  have nb3 : nextBase (m (Sys.KBootPages.root t * 4096)) = (Sys.KBootPages.root t + 1) * 4096 := by
    rw [same_nb s3]; cases t <;> simp [Sys.KBootPages.expected, Sys.KBootPages.root, nextBase]
  have w3 : wBit (m (Sys.KBootPages.root t * 4096)) = true := by
    rw [same_w s3]; cases t <;> rfl
  have u3 : uBit (m (Sys.KBootPages.root t * 4096)) = true := by
    rw [same_u s3]; cases t <;> rfl
  generalize hm1 : upd m (Sys.KBootPages.root t * 4096)
    (setA (m (Sys.KBootPages.root t * 4096))) = m1
  have t1 : Tables b m1 := by rw [← hm1]; exact tables_upd tables (Sys.KBootPages.root t * 4096)
  -- level 2
  have s2 := entry_same cert t1 t 1 (by decide) 0 (by decide)
  simp only [Nat.add_zero] at s2
  have p2 : present (m1 ((Sys.KBootPages.root t + 1) * 4096)) = true := by
    rw [same_present s2]; cases t <;> rfl
  have nb2 : nextBase (m1 ((Sys.KBootPages.root t + 1) * 4096)) =
      (Sys.KBootPages.root t + 2) * 4096 := by
    rw [same_nb s2]; cases t <;> simp [Sys.KBootPages.expected, Sys.KBootPages.root, nextBase]
  have ps2 : psBit (m1 ((Sys.KBootPages.root t + 1) * 4096)) = false := by
    rw [same_ps s2]; cases t <;> rfl
  have w2 : wBit (m1 ((Sys.KBootPages.root t + 1) * 4096)) = true := by
    rw [same_w s2]; cases t <;> rfl
  have u2 : uBit (m1 ((Sys.KBootPages.root t + 1) * 4096)) = true := by
    rw [same_u s2]; cases t <;> rfl
  generalize hm2 : upd m1 ((Sys.KBootPages.root t + 1) * 4096)
    (setA (m1 ((Sys.KBootPages.root t + 1) * 4096))) = m2
  have t2 : Tables b m2 := by rw [← hm2]; exact tables_upd t1 ((Sys.KBootPages.root t + 1) * 4096)
  -- level 1: the 2 MiB supervisor leaf `131`
  have s1 := entry_same cert t2 t 2 (by decide) 0 (by decide)
  simp only [Nat.add_zero] at s1
  have p1 : present (m2 ((Sys.KBootPages.root t + 2) * 4096)) = true := by
    rw [same_present s1]; cases t <;> rfl
  have ps1 : psBit (m2 ((Sys.KBootPages.root t + 2) * 4096)) = true := by
    rw [same_ps s1]; cases t <;> rfl
  have w1 : wBit (m2 ((Sys.KBootPages.root t + 2) * 4096)) = true := by
    rw [same_w s1]; cases t <;> rfl
  have u1 : uBit (m2 ((Sys.KBootPages.root t + 2) * 4096)) = false := by
    rw [same_u s1]; cases t <;> rfl
  have f1 : m2 ((Sys.KBootPages.root t + 2) * 4096) % 2^52 / 2^21 = 0 := by
    have := same_big s1 16384
    rw [show (128 * 16384 : Nat) = 2^21 from rfl] at this
    rw [this]; cases t <;> rfl
  rw [walkL]
  simp only [i3, Nat.add_zero, p3, ite_true]
  simp only [show ¬ ((3 = 1 ∨ 3 = 2) ∧ psBit (m (Sys.KBootPages.root t * 4096)) = true) by
    omega, ite_false, nb3, hm1]
  rw [walkL]
  simp only [i2, Nat.add_zero, p2, ite_true, ps2, Bool.false_eq_true, and_false,
    ite_false, nb2, hm2]
  rw [walkL]
  simp only [i1, Nat.add_zero, p1, ite_true, ps1]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · simp only [f1, Nat.zero_mul, Nat.zero_add]
    rw [Nat.mod_eq_of_lt lo]
  · simp only [u1, Bool.and_false]
  · simp only [w3, w2, w1, Bool.and_self]

/-- Live CPL-0 translation of a low address after the CR3 load is the identity. -/
theorem xlate_lo {b : ByteArray} (pages : Sys.KBootPages.accept b) {raw : Nat → Nat}
    (bytes : ByteTables b raw) (t : Tenant) (r : Nat) (v : Nat) (lo : v < 2^21) :
    (xlate (live b raw t r) v false).1 = some v := by
  have c := pages
  simp only [Sys.KBootPages.accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at c
  have job := c.2 t (by cases t <;> simp)
  have tables : Tables b (tableWordView raw) :=
    ServicePilotReadyClose.supervisor_tables (t := t) bytes
  obtain ⟨L, hw, hf, hu, -⟩ := walk_lo c.1 tables t v lo
  have bound : Sys.KBootPages.root t * 4096 < 2^63 := by cases t <;> decide
  have pc : Sys.KBootPages.root t * 4096 % 4096 = 0 := by cases t <;> rfl
  have rt : Sys.KBootPages.root t * 4096 / 4096 * 4096 = Sys.KBootPages.root t * 4096 := by
    cases t <;> rfl
  have klo : ¬ KBASE ≤ v := by unfold KBASE; simp; omega
  simp only [live, step, ServicePilotReadyDerive.supervisor, job, Nat.mod_eq_of_lt bound]
  unfold xlate
  simp only [klo, ite_false]
  have b0 : (Sys.KBootPages.root t * 4096 / 2^63 % 2 = 1) = False := by
    rw [Nat.div_eq_of_lt bound]; simp
  simp only [b0, ite_false, hitOk, look, invPcid, ite_self]
  simp only [xmiss, walkFrom, X86.start, pscInv, ite_self, X86.root, rt]
  rw [hw]
  simp only [allowed, hu, hf]
  rw [ite_eq_right Bool.false_ne_true]
  split
  · dsimp only
    rw [Nat.div_add_mod' v 4096]
  · next h => exact absurd (by simp) h

/-- On the 22 frame slots, the live translation equals `phys`. -/
theorem xlate_slot {b : ByteArray} (pages : Sys.KBootPages.accept b) {raw : Nat → Nat}
    (bytes : ByteTables b raw) (t : Tenant) (r k : Nat) (hk : k < 22) :
    (xlate (live b raw t r) (frame false + 8*k) false).1 = phys b t (frame false + 8*k) := by
  rw [xlate_lo pages bytes t r _ (slot_lo k hk), (slot_ident pages t k hk).1]

/-- The live CPL-0 read translation after `MOV CR3, jobCR3 b .a`. -/
def liveTr (b : ByteArray) (raw : Nat → Nat) (r : Nat) (v : Nat) : Option Nat :=
  (xlate (live b raw .a r) v false).1

/-- `restorePath` with each POP slot read at its live `X86.xlate` translation
in the CR3-loaded supervisor state `live b raw .a r`. -/
def restoreL (b : ByteArray) (raw : Nat → Nat) (r : Nat) (k : MSt) : Option (MSt × User) :=
  (supervisorPath b raw k).map fun su =>
    ({su.1 with reg := popX raw (liveTr b raw r) (frame false) regs.reverse 0 su.1.reg}, su.2)

/-- Live-translated POPs equal the raw POPs. -/
theorem pops_live {b : ByteArray} (pages : Sys.KBootPages.accept b) {raw : Nat → Nat}
    (bytes : ByteTables b raw) (r : Nat) (f : Nat → Nat) :
    popX raw (liveTr b raw r) (frame false) regs.reverse 0 f =
      popAt raw (frame false) regs.reverse 0 f :=
  popX_eq raw _ _ 22 (fun k hk => by unfold liveTr; exact xlate_lo pages bytes .a r _ (slot_lo k hk))
    _ _ _ (by simp [regs, Backend.X64Trap.bootRegs])

theorem restoreL_eq {b : ByteArray} (pages : Sys.KBootPages.accept b) {raw : Nat → Nat}
    (bytes : ByteTables b raw) (r : Nat) (k : MSt) : restoreL b raw r k = restorePath b raw k := by
  simp only [restoreL, restorePath, pops_live pages bytes]

/-- The live-translated and `phys`-translated restore paths coincide. -/
theorem restoreL_eq_X {b : ByteArray} (pages : Sys.KBootPages.accept b) {raw : Nat → Nat}
    (bytes : ByteTables b raw) (r : Nat) (k : MSt) : restoreL b raw r k = restoreX b raw k := by
  rw [restoreL_eq pages bytes, restoreX_eq pages]

variable {b : Image} {uart : Receipt.Bytes} {B : Nat} {lsr : Nat → Nat}

/-- `ServicePilotPopXlate.ready` with the POP registers given by reads at the
live `X86.xlate` translation after `MOV CR3, jobCR3 b .a`. -/
theorem ready (ok : ServiceCapstone.check b = some uart)
    (enter : ServicePilotEnter.check b)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    (q : Request) (small : q.count ≤ 256) (r : Nat) :
    let k := ServicePilotReadyDerive.supervisor b (build p.d.out q).m.mem .a
    ∃ s u, restoreL b (build p.d.out q).m.mem r k = some (s, u) ∧ Ready b .a s ∧
      s.cr3 = jobCR3 b .a ∧ s.cpl = 3 ∧ s.mem = k.mem ∧
      (∀ r ∈ regs, s.reg r = arg q r) ∧
      s.reg 7 = q.tag ∧ s.reg 6 = Placement.dataVA .a / 8 ∧ s.reg 2 = q.count ∧
      s.reg 1 = q.count := by
  dsimp only
  rw [restoreL_eq_X (pages_of ok) (ServicePilotReadyClose.frame_tables ok run q small)]
  exact ServicePilotPopXlate.ready ok enter run q small

end FormLang.Architecture.ServicePilotXlateBridge
