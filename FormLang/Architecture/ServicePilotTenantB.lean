import FormLang.Architecture.ServicePilotXlateBridge

/-! Tenant B analogue of `ServicePilotReadyClose`/`GprRestore`/`PopXlate`/`XlateBridge`.

The checked publish site loads `token false`, so `ServicePilotIretLink.supervisorPath`
only reaches tenant A. Here the same decoded resume/restore path is
parameterized by the published RAX value (`pathT`, with
`supervisorPath = pathT b (imm ..)` by `rfl`) and run with `token true`.

* `buildB x q`: tenant B's saved frame (22 words `wordB q` at `frame true`)
  and payload at `Placement.dataPA .b`, written over `x`. `both p q qB` is
  `buildB` over the tenant A `build`, so both frames live in one memory
  derived from the same loaded image `p.d.out`.
* `ready_b`: on `both`, the B path reaches `Ready b .b` with CR3
  `jobCR3 b .b ≠ jobCR3 b .a`, CPL 3, IRET user state, and every POPped GPR
  equal to `argB qB` (RSI = `dataVA .b / 8`), POP reads through either the
  `phys b .b` walk or the live `X86.xlate` after `MOV CR3, jobCR3 b .b`.
* `ready_a`: on the same `both` memory, the tenant A results still hold.
* `ready_load_word_b/byte_b`: `ServicePilotTableRun` loads from the B state.

Named undischarged premises / model boundary:
1. No checked publish site loads `token true`: `pathB` *assumes* RAX = `token true`
   (the resume/restore bytes and every other decoded field are the checked ones).
2. `buildB` is a model of a tenant B fixture (no native B fixture is linked);
   it mirrors `ServicePilotFrame.build` with B's frame and payload addresses.
   No `ServicePilotFrame.restore` refinement for B (`BootRestore.view .. true`)
   is proved here.
3. Inherited: POP reads are per-slot `xlate` on the freshly loaded state, and the
   IRET/segment boundary of `ServicePilotIretLink`. -/
namespace FormLang.Architecture.ServicePilotTenantB
open Backend.X64 Guest BootPair ServiceRun ServiceCertificate ServiceHandoff ServiceReuse
open X86 Sys.KBootPages BootCacheLive BootCacheWalk ServicePilotTlb ServicePilotFrame
  ServicePilotIretLink ServicePilotTlbReuse ServicePilotTableBridge
  ServicePilotGprRestore ServicePilotPopXlate ServicePilotXlateBridge
open BootInterrupt (regs frame)

/-- `supervisorPath` with the published RAX value as a parameter. -/
def pathT (b : ByteArray) (rax : Nat) (raw : Nat → Nat) (k : MSt) : Option (MSt × User) := do
  let c := resumeAt b
  let raw1 := upd raw (le c 4 4) rax
  let (dst, base, disp) ← decodeLoad c 8
  let regs := upd k.reg 0 rax
  let k1 : MSt := {k with reg := upd regs dst (raw1 (regs base + disp))}
  let src ← decodeMovCr3 c 12
  let k2 := (step (.movCr3 src) k1).1
  let sp0 := rax + le c 18 4
  let raw2 := upd raw1 (le c 26 4) sp0
  let sp := sp0 - le c 33 4 + 8 * ServicePilotIretLink.pops + byte (restoreAt b) 36
  pure (iret raw2 sp k2)

set_option maxRecDepth 8000 in
theorem pathT_a (b : ByteArray) (raw : Nat → Nat) (k : MSt) :
    pathT b (ServicePilotEnter.imm (ServicePilotEnter.code b) 0x4fd) raw k =
      supervisorPath b raw k := rfl

/-- Tenant B path: premise 1, RAX published as `token true`. -/
def pathB (b : ByteArray) (raw : Nat → Nat) (k : MSt) : Option (MSt × User) :=
  pathT b (token true) raw k

def loadedB (b : ByteArray) (k : MSt) : MSt :=
  {k with reg := upd (upd k.reg 0 (token true)) 1 (jobCR3 b .b)}

theorem path_rawB {b : ByteArray} (cert : PairedImage.accept b = true)
    (ok : ServicePilotEnter.check b) (raw : Nat → Nat) (k : MSt) (w : Nat → Nat)
    (record : raw (token true + 8) = jobCR3 b .b)
    (slot : ∀ i, 17 ≤ i → i < 22 → raw (frame true + 8*i) = w i)
    (cs : w 18 % 4 = 3) :
    pathB b raw k =
      some (ServicePilotReadyDerive.entered (loadedB b k) 1, ⟨w 17, w 18, w 19, w 20, w 21⟩) := by
  obtain ⟨-,-,-,-,-,st,ld,mv,-,lea,-,tss,-,sub,-⟩ := sites cert ok
  have add : byte (restoreAt b) 36 = 0x10 := by
    obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,r⟩ := sites cert ok
    have := congrArg (·[26]?) r
    simpa using this
  have fr : frame true = 0x116f50 := by decide
  have tk : token true = 0x113000 := rfl
  have s17 := slot 17 (by omega) (by omega)
  have s18 := slot 18 (by omega) (by omega)
  have s19 := slot 19 (by omega) (by omega)
  have s20 := slot 20 (by omega) (by omega)
  have s21 := slot 21 (by omega) (by omega)
  rw [fr] at s17 s18 s19 s20 s21
  rw [tk] at record
  simp only [pathB, pathT, tk, st, ld, mv, lea, tss, sub, add, ServicePilotIretLink.pops, Option.bind_eq_bind,
    Option.bind, Option.pure_def, iret]
  have r1 : (if (1126400 + 8 = 1052968) then 1126400 else raw (1126400 + 8)) = jobCR3 b .b := by
    rw [ite_eq_right (by decide), record]
  have sp : 1126400 + 16384 - 176 + 8 * 15 + 16 = 1142608 + 8*17 := by decide
  simp only [upd, ite_true, r1, sp]
  simp only [Nat.reduceAdd, Nat.reduceMul] at s17 s18 s19 s20 s21 ⊢
  simp only [Nat.reduceEqDiff, ite_false, s17, s18, s19, s20, s21, cs]
  rfl

theorem path_readyB {b : ByteArray} (cert : PairedImage.accept b = true)
    (ok : ServicePilotEnter.check b) (raw : Nat → Nat) (k : MSt) (w : Nat → Nat)
    (record : raw (token true + 8) = jobCR3 b .b)
    (slot : ∀ i, 17 ≤ i → i < 22 → raw (frame true + 8*i) = w i)
    (cs : w 18 % 4 = 3) (tables : Tables b k.mem) (g : BootCache.NoGlobalUser k) :
    ∃ s u, pathB b raw k = some (s, u) ∧ Ready b .b s ∧ s.cr3 = jobCR3 b .b ∧
      s.cpl = 3 ∧ s.mem = k.mem ∧ u = ⟨w 17, w 18, w 19, w 20, w 21⟩ := by
  refine ⟨_, _, path_rawB cert ok raw k w record slot cs, ?_, ?_, rfl, rfl, rfl⟩
  · exact ServicePilotReadyDerive.entered_ready (kboot cert) tables g (by simp [loadedB, upd])
  · show (loadedB b k).reg 1 % 2^63 = _
    simp only [loadedB, upd, ite_true]
    exact Nat.mod_eq_of_lt (jobCR3_small (kboot cert) .b)

/-! ### Tenant B frame (premise 2: model fixture) -/

def putW (m : Nat → Nat) (base n : Nat) (src : Nat → Nat) (a : Nat) : Nat :=
  if base ≤ a ∧ (a-base) % 8 = 0 ∧ (a-base)/8 < n then src ((a-base)/8) else m a

/-- B's saved frame words: as `word` with RSI = `dataVA .b / 8`. -/
def wordB (q : Request) (k : Nat) : Nat := if k = 10 then Placement.dataVA .b / 8 else ServicePilotFrame.word q k

/-- B's SysV live-ins. -/
def argB (q : Request) (r : Nat) : Nat := if r = 6 then Placement.dataVA .b / 8 else arg q r

def buildB (x : XSt) (q : Request) : XSt :=
  let m := putW x.m.mem (Placement.dataPA .b) q.count (fun j => x.m.mem (8*q.source + 8*j))
  let m := putW m (frame true) 22 (wordB q)
  {x with m := {x.m with mem := m}}

theorem buildB_frame (x : XSt) (q : Request) (small : q.count ≤ 256) (a : Nat)
    (away : a < 0x111000 ∨ (0x111800 ≤ a ∧ a < 0x116f50) ∨ 0x117000 ≤ a) :
    (buildB x q).m.mem a = x.m.mem a := by
  have fr : frame true = 0x116f50 := by decide
  have pa : Placement.dataPA .b = 0x111000 := by decide
  simp only [buildB, putW, fr, pa]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem buildB_slots (x : XSt) (q : Request) (k : Nat) (hk : k < 22) :
    (buildB x q).m.mem (frame true + 8*k) = wordB q k := by
  simp only [buildB, putW]
  rw [ite_eq_left (by omega)]
  congr 1; omega

/-- Both tenants' frames over the loaded pilot memory. -/
def both (x : XSt) (q qB : Request) : XSt := buildB (build x q) qB

variable {b : Image} {uart : Receipt.Bytes} {B : Nat} {lsr : Nat → Nat}

section Loaded
variable (ok : ServiceCapstone.check b = some uart)
  {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
  {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
  (q qB : Request) (small : q.count ≤ 256) (smallB : qB.count ≤ 256)

include ok run small smallB in
theorem both_tables : ByteTables b (both p.d.out q qB).m.mem :=
  ServicePilotTableRun.transport (ServicePilotReadyClose.frame_tables ok run q small)
    fun a c => buildB_frame _ qB smallB a (by
      have := ServicePilotTableRun.cell_range c; omega)

include ok run small smallB in
theorem both_record (t : Bool) :
    (both p.d.out q qB).m.mem (token t + 8) = jobCR3 b (if t then .b else .a) := by
  rw [both, buildB_frame _ qB smallB _ (by cases t <;> decide),
    ServicePilotRecordLink.build_record _ q small t, ServicePilotRecordLink.run_record ok run t]

include smallB in
theorem both_slots_a (k : Nat) (hk : k < 22) :
    (both p.d.out q qB).m.mem (frame false + 8*k) = ServicePilotFrame.word q k := by
  have fr : frame false = 0x10cf50 := by decide
  rw [both, buildB_frame _ qB smallB _ (by omega)]
  exact slots _ q k hk

theorem both_slots_b (k : Nat) (hk : k < 22) :
    (both p.d.out q qB).m.mem (frame true + 8*k) = wordB qB k :=
  buildB_slots _ qB k hk

end Loaded

/-! ### GPR restore and translations for B -/

def restorePathB (b : ByteArray) (raw : Nat → Nat) (k : MSt) : Option (MSt × User) :=
  (pathB b raw k).map fun su =>
    ({su.1 with reg := popAt raw (frame true) regs.reverse 0 su.1.reg}, su.2)

/-- POPs read through the `phys b .b` walk. -/
def restoreXB (b : ByteArray) (raw : Nat → Nat) (k : MSt) : Option (MSt × User) :=
  (pathB b raw k).map fun su =>
    ({su.1 with reg := popX raw (phys b .b) (frame true) regs.reverse 0 su.1.reg}, su.2)

/-- The live CPL-0 translation after `MOV CR3, jobCR3 b .b`. -/
def liveTrB (b : ByteArray) (raw : Nat → Nat) (r : Nat) (v : Nat) : Option Nat :=
  (xlate (live b raw .b r) v false).1

def restoreLB (b : ByteArray) (raw : Nat → Nat) (r : Nat) (k : MSt) : Option (MSt × User) :=
  (pathB b raw k).map fun su =>
    ({su.1 with reg := popX raw (liveTrB b raw r) (frame true) regs.reverse 0 su.1.reg}, su.2)

theorem slotB_lo (k : Nat) (hk : k < 22) : frame true + 8*k < 2^21 := by
  have : frame true = 0x116f50 := rfl
  omega

theorem restoreXB_eq {b : ByteArray} (pages : Sys.KBootPages.accept b) (raw : Nat → Nat)
    (k : MSt) : restoreXB b raw k = restorePathB b raw k := by
  have e : ∀ f, popX raw (phys b .b) (frame true) regs.reverse 0 f =
      popAt raw (frame true) regs.reverse 0 f := fun f =>
    popX_eq raw _ _ 22 (fun k hk => (ident pages .b _ (slotB_lo k hk)).1) _ _ _
      (by simp [regs, Backend.X64Trap.bootRegs])
  simp only [restoreXB, restorePathB, e]

theorem restoreLB_eq {b : ByteArray} (pages : Sys.KBootPages.accept b) {raw : Nat → Nat}
    (bytes : ByteTables b raw) (r : Nat) (k : MSt) : restoreLB b raw r k = restorePathB b raw k := by
  have e : ∀ f, popX raw (liveTrB b raw r) (frame true) regs.reverse 0 f =
      popAt raw (frame true) regs.reverse 0 f := fun f =>
    popX_eq raw _ _ 22 (fun k hk => by unfold liveTrB; exact xlate_lo pages bytes .b r _ (slotB_lo k hk)) _ _ _
      (by simp [regs, Backend.X64Trap.bootRegs])
  simp only [restoreLB, restorePathB, e]

/-- Every popped register gets B's saved value. -/
theorem poppedB (raw : Nat → Nat) (q : Request)
    (h : ∀ k, k < 22 → raw (frame true + 8*k) = wordB q k) (f : Nat → Nat) (r : Nat)
    (hr : r ∈ regs) : popAt raw (frame true) regs.reverse 0 f r = argB q r := by
  rw [popAt_eq _ _ (wordB q) 22 h _ _ _ (by decide)]
  rw [ServicePilotGprRestore.mem] at hr ⊢
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    popW, upd]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [wordB, ServicePilotFrame.word, argB, arg]

/-! ### Main results -/

/-- Tenant B on the shared memory `both`: Ready, CR3, CPL, IRET user state and
restored GPRs, with POPs raw, through `phys b .b`, and through live `xlate`. -/
theorem ready_b (ok : ServiceCapstone.check b = some uart)
    (enter : ServicePilotEnter.check b)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    (q qB : Request) (small : q.count ≤ 256) (smallB : qB.count ≤ 256) (r : Nat) :
    let raw := (both p.d.out q qB).m.mem
    let k := ServicePilotReadyDerive.supervisor b raw .b
    ∃ s u, restorePathB b raw k = some (s, u) ∧ restoreXB b raw k = some (s, u) ∧
      restoreLB b raw r k = some (s, u) ∧ Ready b .b s ∧
      s.cr3 = jobCR3 b .b ∧ s.cr3 ≠ jobCR3 b .a ∧ s.cpl = 3 ∧ s.mem = k.mem ∧
      u = ⟨entry qB, 0x23, 0x202, 0x205000, 0x1b⟩ ∧
      (∀ r ∈ regs, s.reg r = argB qB r) ∧
      s.reg 7 = qB.tag ∧ s.reg 6 = Placement.dataVA .b / 8 ∧ s.reg 2 = qB.count ∧
      s.reg 1 = qB.count := by
  intro raw k
  have cert := ServicePilotReadyClose.paired ok
  have pages := pages_of ok
  have bytes := both_tables ok run q qB small smallB
  have sl := both_slots_b (p := p) q qB
  obtain ⟨s, u, h, rd, c, l, m, hu⟩ := path_readyB cert enter raw k (wordB qB)
    (both_record ok run q qB small smallB true)
    (fun i _ hi => sl i hi) (by simp [wordB, ServicePilotFrame.word])
    (ServicePilotReadyClose.supervisor_tables bytes .b)
    (ServicePilotReadyClose.supervisor_noGlobal _ .b)
  have g := poppedB raw qB sl s.reg
  have hp : restorePathB b raw k =
      some ({s with reg := popAt raw (frame true) regs.reverse 0 s.reg}, u) := by
    simp only [restorePathB, h, Option.map_some]
  have kc := kboot cert
  have ca : jobCR3 b .a = 259*4096 := by
    have := kc; simp only [Sys.KBootPages.accept, Bool.and_eq_true, List.all_eq_true,
      beq_iff_eq] at this
    exact this.2 .a (by simp)
  have cb : jobCR3 b .b = 269*4096 := by
    have := kc; simp only [Sys.KBootPages.accept, Bool.and_eq_true, List.all_eq_true,
      beq_iff_eq] at this
    exact this.2 .b (by simp)
  refine ⟨_, u, hp, (restoreXB_eq pages raw k).trans hp,
    (restoreLB_eq pages bytes r k).trans hp, ready_withReg rd _, c,
    by show s.cr3 ≠ _; rw [c, ca, cb]; decide, l, m,
    by rw [hu]; simp [wordB, ServicePilotFrame.word], g, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [g 7 (by rw [ServicePilotGprRestore.mem]; simp),
      g 6 (by rw [ServicePilotGprRestore.mem]; simp), g 2 (by rw [ServicePilotGprRestore.mem]; simp),
      g 1 (by rw [ServicePilotGprRestore.mem]; simp), argB, arg]
    simp

/-- Tenant A on the same `both` memory: the existing A results are unaffected by
B's frame. -/
theorem ready_a (ok : ServiceCapstone.check b = some uart)
    (enter : ServicePilotEnter.check b)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    (q qB : Request) (small : q.count ≤ 256) (smallB : qB.count ≤ 256) (r : Nat) :
    let raw := (both p.d.out q qB).m.mem
    let k := ServicePilotReadyDerive.supervisor b raw .a
    ∃ s u, restorePath b raw k = some (s, u) ∧ restoreX b raw k = some (s, u) ∧
      restoreL b raw r k = some (s, u) ∧ Ready b .a s ∧
      s.cr3 = jobCR3 b .a ∧ s.cpl = 3 ∧ s.mem = k.mem ∧
      u = ⟨entry q, 0x23, 0x202, 0x205000, 0x1b⟩ ∧
      (∀ r ∈ regs, s.reg r = arg q r) := by
  intro raw k
  have cert := ServicePilotReadyClose.paired ok
  have pages := pages_of ok
  have bytes := both_tables ok run q qB small smallB
  have sl := both_slots_a (p := p) q qB smallB
  have rcd := both_record ok run q qB small smallB false
  have e := path_raw cert enter raw k (ServicePilotFrame.word q) rcd
    (fun i _ hi => sl i hi) (by simp [ServicePilotFrame.word])
  obtain ⟨s, u, h, rd, c, l, m⟩ := path_ready cert enter raw k (ServicePilotFrame.word q) rcd
    (fun i _ hi => sl i hi) (by simp [ServicePilotFrame.word])
    (ServicePilotReadyClose.supervisor_tables bytes .a)
    (ServicePilotReadyClose.supervisor_noGlobal _ .a)
  have hu : u = ⟨ServicePilotFrame.word q 17, ServicePilotFrame.word q 18,
      ServicePilotFrame.word q 19, ServicePilotFrame.word q 20, ServicePilotFrame.word q 21⟩ := by
    rw [e] at h; exact (Prod.mk.inj (Option.some.inj h)).2.symm
  have hp : restorePath b raw k =
      some ({s with reg := popAt raw (frame false) regs.reverse 0 s.reg}, u) := by
    simp only [restorePath, h, Option.map_some]
  refine ⟨_, u, hp, (restoreX_eq pages raw k).trans hp,
    (restoreL_eq pages bytes r k).trans hp, ready_withReg rd _, c, l, m,
    by rw [hu]; simp [ServicePilotFrame.word], fun x hx => ?_⟩
  show popAt raw (frame false) regs.reverse 0 s.reg x = _
  rw [popAt_eq _ _ (ServicePilotFrame.word q) 22 (fun k hk => sl k hk) _ _ _ (by decide)]
  rw [← popAt_eq (build p.d.out q).m.mem _ (ServicePilotFrame.word q) 22
    (fun k hk => slots _ q k hk) _ _ _ (by decide)]
  exact popped p.d.out q _ x hx

/-- End to end word load from the tenant B state. -/
theorem ready_load_word_b (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    (enter : ServicePilotEnter.check b)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    (q qB : Request) (small : q.count ≤ 256) (smallB : qB.count ≤ 256)
    {q' : Sys.KService.Request} (small' : q'.code.length ≤ 256) (i : Bool) :
    ∃ s u, restorePathB b (both p.d.out q qB).m.mem
        (ServicePilotReadyDerive.supervisor b (both p.d.out q qB).m.mem .b) = some (s, u) ∧
      s.cr3 = jobCR3 b .b ∧ s.cpl = 3 ∧ (∀ r ∈ regs, s.reg r = argB qB r) ∧
      ∀ (rs : Nat) (ops : List (Nat × Nat)) (rd ra : Nat) {pa : Nat},
      let r := bridge s (reuse p.d.out i q').m.mem .b
        (fun a => (reuse p.d.out i q').m.mem (cell a))
      r.reg rs = jobCR3 b (peer .b) →
      (afterSwitch r rs ops).reg ra < KBASE →
      (xlate (afterSwitch r rs ops) ((afterSwitch r rs ops).reg ra) false).1 = some pa →
      ¬ privateByte .b pa ∧
      (Shared pa ∨ (privateByte (peer .b) pa ∧
        (step (.ld rd ra) (afterSwitch r rs ops)).1.reg rd = ServiceReuse.expected i q' pa)) := by
  obtain ⟨s, u, h, -, -, r, c, -, l, -, -, g, -⟩ := ready_b ok enter run q qB small smallB 0
  exact ⟨s, u, h, c, l, g, fun rs ops rd ra _ =>
    ServicePilotTableRun.load_word ok exit run small' i r rs ops rd ra⟩

/-- End to end byte load from the tenant B state. -/
theorem ready_load_byte_b (ok : ServiceCapstone.check b = some uart)
    (enter : ServicePilotEnter.check b)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    (q qB : Request) (small : q.count ≤ 256) (smallB : qB.count ≤ 256)
    {q' : Sys.KService.Request} (small' : q'.code.length ≤ 256) (i : Bool) :
    ∃ s u, restorePathB b (both p.d.out q qB).m.mem
        (ServicePilotReadyDerive.supervisor b (both p.d.out q qB).m.mem .b) = some (s, u) ∧
      s.cr3 = jobCR3 b .b ∧ s.cpl = 3 ∧ (∀ r ∈ regs, s.reg r = argB qB r) ∧
      ∀ (rs : Nat) (ops : List (Nat × Nat)) (rd ra : Nat) {pa : Nat},
      let r := bridge s (reuse p.d.out i q').m.mem .b (Scrub.Low.byte (reuse p.d.out i q'))
      r.reg rs = jobCR3 b (peer .b) →
      (afterSwitch r rs ops).reg ra < KBASE →
      (xlate (afterSwitch r rs ops) ((afterSwitch r rs ops).reg ra) false).1 = some pa →
      ¬ privateByte .b pa ∧
      (Shared pa ∨ (privateByte (peer .b) pa ∧
        (step (.ld rd ra) (afterSwitch r rs ops)).1.reg rd =
          Isa.getB (ServiceReuse.expected i q' pa) (pa%8) 1)) := by
  obtain ⟨s, u, h, -, -, r, c, -, l, -, -, g, -⟩ := ready_b ok enter run q qB small smallB 0
  exact ⟨s, u, h, c, l, g, fun rs ops rd ra _ =>
    ServicePilotTableRun.load_byte ok run small' i r rs ops rd ra⟩

end FormLang.Architecture.ServicePilotTenantB
