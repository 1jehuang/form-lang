import FormLang.Architecture.ServiceResidentWipeMemory

/-! Resident terminal erasure, from the controller's returned EAX or either
terminal entry. Assume the checked instruction bytes at the stated PCs,
ordinary coherent identity-mapped supervisor RAM, and uninterrupted forward
execution for the completed path. Neither branch uses the incoming stack.
Readback is also exposed independently to test missed stores and incomplete
scans. This projection does not execute the controller, prove it drained,
model exception delivery, or guarantee physical erasure or OUT delivery. -/
namespace FormLang.Architecture.ServiceResidentWipe
open BootByteWalk (Bytes)

/-- `true` enters clean_stop, `false` enters failed. Direct jumps to failed
need no assumption at all about a controller return value. -/
def route (b : ByteArray) (eax : UInt32) : Bool := eax.toNat == (decode b).expected

private def select (p : Plan) (clean : Bool) (equal : Option Bool) : Option Nat :=
  equal.map fun ok => if ok then (if clean then p.clean else p.failed) else p.mismatch

/-- A potential OUT value. A cut before the decision is not a successful exit. -/
def observe (b : ByteArray) (clean : Bool) (rd : Read) : Option Nat :=
  select (decode b) clean (scan rd (reads b)).equal

variable {b : ByteArray}

private theorem select_clean (clean : Bool) (equal : Option Bool) :
    select resident clean equal = some 0x10 ↔ clean ∧ equal = some true := by
  cases equal with
  | none => simp [select]
  | some ok => cases ok <;> cases clean <;> decide

theorem clean_iff (h : check b) (clean : Bool) (rd : Read) :
    observe b clean rd = some 0x10 ↔ clean ∧ ∀ p ∈ reads b, rd p = some 0 := by
  rw [observe,decoded h,select_clean,scan_iff]

theorem clean_bytes (h : check b) (clean : Bool) (m : Bytes) :
    observe b clean (memory m) = some 0x10 ↔ clean ∧ ∀ a, Scanned a → m a = 0 := by
  rw [observe,decoded h,select_clean,scan_bytes]
  simp only [scan_coverage h]

theorem failure (h : check b) (rd : Read) : observe b false rd ≠ some 0x10 := by
  simp [clean_iff h]

/-- Withhold any scheduled qword observation or return a nonzero word.
An earlier mismatch may already have stopped the scan. -/
theorem no_success (h : check b) (clean : Bool) (rd : Read) {p : Nat} (target : p ∈ reads b)
    (bad : rd p ≠ some 0) : observe b clean rd ≠ some 0x10 :=
  fun ok => bad (((clean_iff h clean rd).mp ok).2 p target)

/-- On completed ordinary reads a single residual byte forces the dedicated
wipe_failed status, overriding even the original failure code. -/
theorem refuse (h : check b) (clean : Bool) (m : Bytes) {a : Nat} (inside : Scanned a)
    (dirty : m a ≠ 0) : observe b clean (memory m) = some 0x12 := by
  rw [observe,decoded h,scan_dirty m _ ((scan_coverage h a).mpr inside) dirty]
  rfl

/-- Any subsequence of writes (in fact, any replacement schedule) missing
a dirty byte of a scanned range cannot be mistaken for a successful wipe. -/
theorem omitted (h : check b) (clean : Bool) (m : Bytes) (actual : List Nat) {a : Nat}
    (inside : Scanned a) (dirty : m a ≠ 0) (miss : ¬ Covers actual a) :
    observe b clean (memory (erase actual m)) = some 0x12 := by
  apply refuse h clean _ inside
  rw [erase_exact,ite_eq_right miss]
  exact dirty

/-- Drop the last REP STOSQ but keep all three scans. Any initial nonzero
byte in that range, including the very last byte of slot 15, is detected. -/
theorem withheld_upper (h : check b) (clean : Bool) (m : Bytes) {a : Nat}
    (lo : 0x111000 ≤ a) (hi : a < 0x11e000) (dirty : m a ≠ 0) :
    observe b clean (memory (erase (targets ((decode b).stores.take 5)) m)) = some 0x12 := by
  apply omitted h clean m _ (.inr (.inr ⟨lo,hi⟩)) dirty
  rw [decoded h]
  simp only [resident,ranges,List.take_succ_cons,List.take_zero,covers_cons,covers_nil,or_false]
  omega

/-- The three scalar clears are writes, not SCASQ operands. Readback alone
cannot detect a missing scalar clear, even at `current`. -/
theorem scalar_limit (h : check b) :
    ∃ m : Bytes, m 0x101128 ≠ 0 ∧ observe b true (memory m) = some 0x10 := by
  refine ⟨fun a => if a = 0x101128 then 1 else 0,by decide,?_⟩
  rw [clean_bytes h]
  exact ⟨rfl,fun a inside => ite_eq_right (by unfold Scanned at inside; omega)⟩

theorem read_bound (h : check b) (rd : Read) (n : Nat) :
    (scan rd ((reads b).take n)).probes ≤ min n 10240 := by
  simpa only [List.length_take,(lengths h).2] using scan_bound rd ((reads b).take n)

theorem verified (h : check b) (m : Bytes) :
    scan (memory (wipe b m)) (reads b) = ⟨some true,10240⟩ := by
  rw [← (lengths h).2]
  apply scan_complete
  rw [scan_bytes]
  intro a hit
  have inside : Written a := .inr (.inr ((scan_coverage h a).mp hit))
  rw [exact h,ite_eq_left inside]

abbrev Regs := Nat → Nat

private def clearReg (r : Regs) (q : Nat) : Regs := fun k => if k = q then 0 else r k

/-- MOV EAX,EBX, MOV ESP,pilot_top and the decoded 32-bit self-XORs.
Only the pre-OUT register projection is modeled. -/
def finish (b : ByteArray) (r : Regs) (status : Nat) : Regs :=
  let p := decode b
  let out := fun q => if q = 0 then status % 2^32 else if q = 4 then p.top else r q
  p.clear.foldl clearReg out

private theorem clearRegs (qs : List Nat) (r : Regs) (q : Nat) :
    qs.foldl clearReg r q = if q ∈ qs then 0 else r q := by
  induction qs generalizing r with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons,ih]
    by_cases mem : q ∈ ps <;> simp [clearReg,mem]

/-- Every GPR, including RSP, is independent of its incoming contents.
The result also holds on the mismatch path with EBX = 0x12. -/
theorem registers (h : check b) (r : Regs) (status q : Nat) (hq : q < 16) :
    finish b r status q = if q = 0 then status % 2^32 else if q = 4 then 0x11b020 else 0 := by
  simp only [finish,decoded h,clearRegs]
  by_cases a : q = 0
  · subst q; rfl
  by_cases d : q = 4
  · subst q; rfl
  have mem : q ∈ resident.clear := by simp [resident]; omega
  simp [mem,a,d]

/-- Both entry paths erase arbitrary dirty memory, preserve everything
outside the exact footprint, and have identical store and probe counts.
An originally failed path is never promoted to clean by a successful wipe. -/
structure Post (b : ByteArray) (clean : Bool) (m : Bytes) : Prop where
  erased : Cleared (wipe b m)
  frame : ∀ a, ¬ Written a → wipe b m a = m a
  stores : (writes b).length = 10243
  scans : scan (memory (wipe b m)) (reads b) = ⟨some true,10240⟩
  port : (decode b).port = 0xf4
  status : observe b clean (memory (wipe b m)) = some (if clean then 0x10 else 0x11)
  gpr : ∀ r q, q < 16 → finish b r (if clean then 0x10 else 0x11) q =
    if q = 0 then (if clean then 0x10 else 0x11) else if q = 4 then 0x11b020 else 0

theorem terminal (h : check b) (clean : Bool) (m : Bytes) : Post b clean m := by
  refine ⟨cleared h m,?_,(lengths h).1,verified h m,?_,?_,?_⟩
  · intro a off; rw [exact h,ite_eq_right off]
  · rw [decoded h]; rfl
  · rw [observe,verified h,decoded h]; cases clean <;> rfl
  · intro r q hq; rw [registers h r _ q hq]; cases clean <;> rfl

/-- In particular EAX = 1 is a positive witness for any initial memory.
The previous CALL/RET itself is intentionally outside this model. -/
theorem controller (h : check b) (eax : UInt32) (m : Bytes) :
    observe b (route b eax) (memory (wipe b m)) = some 0x10 ↔ eax = 1 := by
  rw [(terminal h _ m).status,route,decoded h]
  change some (if eax.toNat == 1 then 0x10 else 0x11) = some (0x10 : Nat) ↔ eax = 1
  simp [← UInt32.toNat_inj]

/-- Nonvacuity for any accepted page image: both roots are live while every
wipe target is initially dirty. The complete clean and failure runs satisfy
`Post`, but withholding the final REP on the same memory forces 0x12. -/
theorem witness (h : check b) (pages : ServiceResidentPages.check b) :
    ∃ m : Bytes, ServiceResidentPages.Ready b m ∧ (∀ a, Written a → m a ≠ 0) ∧
      ServiceResidentPages.Ready b (wipe b m) ∧ Post b true m ∧ Post b false m ∧
      observe b true (memory (erase (targets ((decode b).stores.take 5)) m)) = some 0x12 := by
  let m : Bytes := fun a => if Written a then 255 else BootByteWalk.segment b a
  have live : ServiceResidentPages.Ready b m :=
    ready_frame (ServiceResidentPages.ready pages (BootByteWalk.segment_realizes b))
      (fun _ off => ite_eq_right off)
  have dirty (a : Nat) (inside : Written a) : m a ≠ 0 := by simp [m,inside]
  exact ⟨m,live,dirty,ready h live,terminal h true m,terminal h false m,
    withheld_upper h true m (a := 0x11d1ef) (by decide) (by decide) (dirty _ (by decide))⟩

end FormLang.Architecture.ServiceResidentWipe
