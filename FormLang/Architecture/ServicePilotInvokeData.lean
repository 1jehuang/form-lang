import FormLang.Architecture.ServicePilotOneLoad

/-! Ordinary data loads of the live, headerless pilot Invoke. The cursor is
in words, starting at the first staged byte, not three words past a header.
The live prefix determines the lifted site and the index. Stack operations
are distinct instructions, not ordinary `.ld` operands. -/
namespace FormLang.Architecture.ServicePilotInvokeData
open Backend.X64 Sys.KInvoke Sys.KService Sys.KBootPages
open BootByteWalk (Bytes)
open ServicePilotLoadedRun (load)
open ServicePilotWitnessElf (pilot pilot_pages)
open ServicePilotInvokeBytes (pilot_check rip)
open ServicePilotCallWarm renaming post → afterCall
open ServicePilotLiveDecode (bytes)
open ServicePilotLoadedText (decodeAt)
open ServicePilotNormal (Execution guest)
open ServicePilotOneLoad (Decoded)

variable {ram : Bytes} {q : Request} {x y z : XSt} {pc n k : Nat}

private theorem fetched {p m} (rest : XSteps Invoke.program p y Guest.Low.Wrapper.exitPC z m) :
    ∃ i, fetchX Invoke.program p = some i := by
  cases rest with
  | refl => exact ⟨_, Guest.Low.Wrapper.terminal⟩
  | step f _ _ => exact ⟨_, f⟩

/-- Recover the actual instruction, including its byte displacement, at any
live boundary. The residual path supplies a fetch even at the final RET. -/
theorem lift_prefix (r : ServicePilotGuestDecode.Run pilot q x z n)
    (decoded : Decoded (load pilot ram) q x z n)
    (seg : ServicePilotLiveDecode.Trace 0x200030 (afterCall x) pc y k) :
    ∃ p i, XSteps Invoke.program 0 (afterCall x) p y k ∧ rip p = pc ∧
      fetchX Invoke.program p = some i ∧
      decodeAt (bytes y) pc = some (withRel (relAt Invoke.program p.toNat i) i, blen i) := by
  have loaded := decoded.run.trace_iff.mp seg
  obtain ⟨_, _, _, p, path, pos, rest⟩ := ServicePilotGuestDecode.every_prefix pilot_check r
    ((ServicePilotLoadedText.trace_iff ram).mp loaded)
  obtain ⟨i, f⟩ := fetched rest
  refine ⟨p, i, path, pos, f, ?_⟩
  rw [(decoded.run.every_prefix seg).agree, ← pos,
    ServicePilotLoadedText.decode_eq ram (ServicePilotInvokeBytes.bounds f).1]
  exact ServicePilotInvokeBytes.instruction pilot_check f

/-- Each lane of the aligned load lies in this request's staging interval.
Both the running translation and the pilot image identify that same byte. -/
structure PayloadByte (q : Request) (y : XSt) (v a : Nat) : Prop where
  virtual : 0x201000 ≤ v ∧ v < 0x201000 + 8*q.code.length
  physical : 0x107000 ≤ a ∧ a < 0x107000 + 8*q.code.length
  own : privateByte .a a ∧ ¬ privateByte .b a
  live : X86.xlate y.m v false = (some a, y.m.tlb, 0, y.m.mem)
  image : ∀ p, Walk pilot (jobCR3 pilot .a / 4096) .read v p ↔ p = a

/-- The full word read from the cell is the staged byte's natural value,
never an out-of-bounds default. -/
structure Read (q : Request) (y : XSt) (d a j : Nat) : Prop where
  site : d = 11 ∧ a = 14
  index : j < q.code.length
  address : y.r a = 0x201000 + 8*j
  aligned : y.r a % 8 = 0 ∧ (0x107000 + 8*j) % 8 = 0
  translation : X86.xlate y.m (y.r a) false = (some (0x107000 + 8*j), y.m.tlb, 0, y.m.mem)
  bytes : ∀ i < 8, PayloadByte q y (y.r a + i) (0x107000 + 8*j + i)
  word : y.m.mem (0x107000 + 8*j) = loadCode q.code j
  result : (exec1 (.ld d a) y).r d = loadCode q.code j
  byte : (exec1 (.ld d a) y).r d = q.code[j].toNat

private theorem translate {off : Nat} (hit : Guest.Low.Hit .a y.m) (lt : off < 4096) :
    X86.xlate y.m (0x201000 + off) false = (some (0x107000 + off), y.m.tlb, 0, y.m.mem) := by
  obtain ⟨_, f, look, perm, addr⟩ := hit
  have low : 0x201000 + off < X86.KBASE := by unfold X86.KBASE; omega
  have vpn : X86.vpn (0x201000 + off) = X86.vpn (Placement.dataVA .a) := by
    change (0x201000 + off) / 4096 = 513; omega
  simp only [X86.xlate, Nat.not_le.mpr low, ite_false, X86.hitOk, vpn, look,
    Bool.not_false, Bool.true_or, ite_true, Option.getD_some, perm, addr,
    show (0x201000 + off) % 4096 = off by omega]
  rfl

private theorem lane {off : Nat} (hit : Guest.Low.Hit .a y.m) (small : q.code.length ≤ 256)
    (lt : off < 8*q.code.length) : PayloadByte q y (0x201000 + off) (0x107000 + off) := by
  have bound : off < 4096 := by omega
  refine ⟨by omega, by omega, ?_, translate hit bound, ?_⟩
  · simp only [privateByte, root]; omega
  · intro p
    exact (Placement.data_walk pilot_pages .a .read bound p).trans
      (and_iff_right (by decide))

private def Page (q : Request) (x : XSt) : Prop :=
  Guest.Low.Hit .a x.m ∧ ∀ j, j < q.code.length → x.m.mem (0x107000 + 8*j) = loadCode q.code j

private def Args (q : Request) (x : XSt) : Prop :=
  Page q x ∧ x.r 6 = 0x40200 ∧ x.r 2 = q.code.length

-- The cursor advances before the corresponding count decrement. During
-- those five instruction boundaries there is one outstanding decrement.
private def Budget (q : Request) (x : XSt) (debt : Nat := 0) : Prop :=
  Page q x ∧ x.r 15 = 0 ∧ x.r 0 = 1 ∧ 0x40200 ≤ x.r 6 ∧
    x.r 6 + x.r 2 ≤ 0x40200 + q.code.length + debt

private def Active (q : Request) (x : XSt) (debt : Nat := 0) : Prop :=
  Budget q x debt ∧ x.r 2 ≠ 0

private theorem read (small : q.code.length ≤ 256) (h : Active q y)
    (address : y.r 14 = 8*y.r 6) : ∃ j, Read q y 11 14 j := by
  obtain ⟨⟨⟨hit, words⟩, _, _, lo, bound⟩, ne⟩ := h
  let j := y.r 6 - 0x40200
  have idx : j < q.code.length := by unfold j; omega
  have va : y.r 14 = 0x201000 + 8*j := by unfold j; omega
  have xl := translate (y := y) (off := 8*j) hit (by omega)
  rw [← va] at xl
  have word := words j idx
  have result : (exec1 (.ld 11 14) y).r 11 = loadCode q.code j := by
    unfold XSt.r at xl ⊢
    simp only [exec1, x86, X86.step, xl, X86.upd, ite_true, word]
  refine ⟨j, ⟨rfl, rfl⟩, idx, va, by omega, xl, ?_, word, result, ?_⟩
  · intro i hi
    rw [va, Nat.add_assoc, Nat.add_assoc]
    exact lane hit small (by omega)
  · rw [result, loadCode, List.getElem?_eq_getElem idx]; rfl

open Guest.Low.Wrapper (StackHit stack_translate stackPA)

private def Saving (q : Request) (p : Int) (x : XSt) : Prop :=
  Args q x ∧ StackHit .a x.m ∧ x.r RSP = 0x204ff8 - 8*p.toNat

-- Only the entry pushes can write before a load. They hit a different page.
private theorem push {p : Int} (r : Nat) (small : q.code.length ≤ 256)
    (pos : 0 ≤ p) (lt : p < 6) (h : Saving q p x) : Saving q (p+1) (exec1 (.push r) x) := by
  obtain ⟨⟨⟨hit, words⟩, ptr, len⟩, stack, rsp⟩ := h
  let s := x.set RSP (x.r RSP - 8)
  have eq : s.m.reg RSP = x.r RSP - 8 := by change s.r RSP = _; simp [s]
  have slot : frame Placement.sp (s.m.reg RSP) := by rw [Placement.frame_bytes]; omega
  have tr := stack_translate (m := s.m) (tenant := .a) stack slot true
  change Saving q (p+1) (x86 (.st RSP r) s)
  simp only [x86, X86.step, tr]
  refine ⟨⟨⟨hit, ?_⟩, ptr, len⟩, stack, ?_⟩
  · intro j hj
    have off : 0x107000 + 8*j ≠ stackPA .a (s.m.reg RSP) := by
      change 0x107000 + 8*j ≠ 0x108000 + (s.m.reg RSP - 0x204000); omega
    change X86.upd s.m.mem (stackPA .a (s.m.reg RSP)) (s.m.reg r) (0x107000 + 8*j) = _
    rw [X86.upd, ite_eq_right off]
    exact words j hj
  · change s.m.reg RSP = _; omega

-- The loop back-edge (74 -> 12) returns with no outstanding decrement.
-- The result moves and restores (75 onward) cannot return to the loop.
private abbrev Clear (p : Int) := 8 ≤ p ∧ p ≤ 12 ∨ 24 ≤ p ∧ p < 75

private def Inv (q : Request) (p : Int) (x : XSt) : Prop :=
  if p ≤ 6 then Saving q p x
  else if 75 ≤ p then True
  else if Clear p then Budget q x
  else if p = 7 then Args q x ∧ x.r 15 = 0
  else if p = 13 then Budget q x ∧ x.zf = decide (x.r 2 = 0)
  else if p = 17 then Active q x ∧ x.r 14 = 8*x.r 6
  else if p < 19 then Active q x
  else if p = 19 then Active q x 1
  else if p ≤ 21 then Active q x 1 ∧ x.r 14 = x.r 2
  else Active q x 1 ∧ x.r 14 + 1 = x.r 2 ∧ x.cf = false

private theorem clear {p : Int} (hp : Clear p) : Inv q p x ↔ Budget q x := by
  unfold Clear at hp
  rw [Inv, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hp]

private def scratch (d : Nat) : Bool := decide (15 ≠ d ∧ 0 ≠ d ∧ 6 ≠ d ∧ 2 ≠ d)

-- Invalid opcodes may clear the remaining count. No arithmetic outside
-- the guard/increment/decrement block can increase it or change the cursor.
private def plain : XInstr → Bool
  | .movI d v => scratch d || decide (d = 2 ∧ v = 0)
  | .lea d .. | .movR d _ | .zero d | .subR d _ | .cmovb d _ => scratch d
  | .test .. | .jz .. | .jmp .. => true
  | _ => false

private def edges (p : Int) : XInstr → Bool
  | .jz o => decide (Clear (p+o) ∧ Clear (p+1))
  | .jmp o => decide (Clear (p+o))
  | _ => decide (Clear (p+1))

private def saves : XInstr → Bool | .push _ => true | _ => false
private def returns : XInstr → Bool | .movR .. | .pop .. | .ret => true | _ => false
private def dataSite (p : Int) : XInstr → Bool
  | .ld d a => decide (p = 17 ∧ d = 11 ∧ a = 14)
  | _ => true

private def shape (p : Int) (i : XInstr) : Bool :=
  dataSite p i &&
    if p < 6 then saves i
    else if 75 ≤ p then returns i
    else if Clear p ∧ p ≠ 12 then plain i && edges p i
    else true

private theorem layout : Invoke.program.zipIdx.all (fun z => shape z.2 z.1) := by decide +kernel

private theorem site {p i} (f : fetchX Invoke.program p = some i) : 0 ≤ p ∧ shape p i := by
  unfold fetchX at f
  split at f <;> try contradiction
  rename_i hp
  have m : (i, p.toNat) ∈ Invoke.program.zipIdx :=
    List.mem_of_getElem? (i := p.toNat) (by simp [List.getElem?_zipIdx, f])
  exact ⟨hp, by simpa only [Int.toNat_of_nonneg hp] using List.all_eq_true.mp layout _ m⟩

private theorem assign {d : Nat} (v : Nat) (h : Budget q x) (ok : scratch d) :
    Budget q (x.set d v) := by
  obtain ⟨a, b, c, e⟩ := of_decide_eq_true ok
  simp only [Budget, set_r, ite_eq_right a, ite_eq_right b, ite_eq_right c, ite_eq_right e]
  exact h

private theorem preserve {i : XInstr} (h : Budget q x) (ok : plain i) : Budget q (exec1 i x) := by
  cases i <;> simp only [plain, Bool.false_eq_true] at ok <;> try contradiction
  case movI d v =>
    simp only [Bool.or_eq_true, decide_eq_true_eq] at ok
    rcases ok with ok | ⟨rfl, rfl⟩
    · exact assign v h ok
    obtain ⟨page, gp, one, lo, room⟩ := h
    refine ⟨page, gp, one, lo, ?_⟩
    change x.r 6 + 0 ≤ _; omega
  case cmovb d a => simp only [exec1]; split <;> first | exact h | exact assign _ h ok
  all_goals first | exact h | exact assign _ h ok

private theorem target {p p' i} (ok : edges p i) (a : next i p x = some p') : Clear p' := by
  cases i <;> simp only [edges, decide_eq_true_eq] at ok <;>
    simp only [next, Option.some.injEq] at a <;> try contradiction
  all_goals subst p' <;> first | exact ok | split <;> first | exact ok.1 | exact ok.2

-- Establish the constants and test remaining length. The empty case
-- transfers to the epilogue without computing an effective address.
private theorem guard {p p' i} (loc : p = 6 ∨ p = 7 ∨ p = 12 ∨ p = 13) (h : Inv q p x)
    (f : fetchX Invoke.program p = some i) (a : next i p x = some p') :
    Inv q p' (exec1 i x) := by
  rcases loc with rfl | rfl | rfl | rfl
  · have : XInstr.movI 15 0 = i := Option.some.inj f
    subst i; cases a
    change Saving q 6 x at h
    exact ⟨h.1, rfl⟩
  · have : XInstr.movI 0 1 = i := Option.some.inj f
    subst i; cases a
    change Args q x ∧ x.r 15 = 0 at h
    obtain ⟨⟨page, ptr, len⟩, gp⟩ := h
    refine ⟨page, gp, rfl, Nat.le_of_eq ptr.symm, ?_⟩
    change x.r 6 + x.r 2 ≤ _; omega
  · have : XInstr.test 2 = i := Option.some.inj f
    subst i; cases a
    exact ⟨h, rfl⟩
  · have : XInstr.jz 62 = i := Option.some.inj f
    subst i
    change Budget q x ∧ x.zf = decide (x.r 2 = 0) at h
    simp only [next, Option.some.injEq] at a
    split at a <;> subst p'
    · exact True.intro
    · rename_i nz
      exact ⟨h.1, fun zero => nz (h.2.trans (decide_eq_true zero))⟩

-- The gas test may skip the read. Otherwise LEA supplies the checked
-- address, and the actual X86.step hit leaves the payload intact.
private theorem loadStep {p p' i} (small : q.code.length ≤ 256)
    (range : 14 ≤ p ∧ p ≤ 17) (h : Inv q p x)
    (f : fetchX Invoke.program p = some i) (a : next i p x = some p') :
    Inv q p' (exec1 i x) := by
  have loc : p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 := by omega
  rcases loc with rfl | rfl | rfl | rfl
  · have : XInstr.test 1 = i := Option.some.inj f
    subst i; cases a
    exact h
  · have : XInstr.jz 56 = i := Option.some.inj f
    subst i
    change Active q x at h
    simp only [next, Option.some.injEq] at a
    split at a <;> subst p'
    · exact h.1
    · exact h
  · have : XInstr.leaS 14 15 6 = i := Option.some.inj f
    subst i; cases a
    change Active q x at h
    refine ⟨h, ?_⟩
    change x.r 15 + 8*x.r 6 = 8*x.r 6
    rw [h.1.2.1, Nat.zero_add]
  · have : XInstr.ld 11 14 = i := Option.some.inj f
    subst i; cases a
    change Active q x ∧ x.r 14 = 8*x.r 6 at h
    obtain ⟨_, r⟩ := read small h.1 h.2
    have xl := r.translation
    unfold XSt.r at xl
    simp only [exec1, x86, X86.step, xl]
    exact h.1

-- The tested count is positive, so SUB does not borrow or wrap.
private theorem decrement (small : q.code.length ≤ 256) (h : Active q x 1)
    (eq : x.r 14 = x.r 2) : wr ((x.r 14 : Int) - x.r 0) + 1 = x.r 2 ∧
      decide (x.r 14 < x.r 0) = false := by
  obtain ⟨⟨_, _, one, lo, room⟩, ne⟩ := h
  unfold wr
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  exact ⟨by omega, decide_eq_false (by omega)⟩

-- CMOVB keeps the decremented value and the final MOV discharges the unit.
private theorem spend {p p' i} (small : q.code.length ≤ 256)
    (range : 18 ≤ p ∧ p ≤ 23) (h : Inv q p x)
    (f : fetchX Invoke.program p = some i) (a : next i p x = some p') :
    Inv q p' (exec1 i x) := by
  have loc : p = 18 ∨ p = 19 ∨ p = 20 ∨ p = 21 ∨ p = 22 ∨ p = 23 := by omega
  rcases loc with rfl | rfl | rfl | rfl | rfl | rfl
  · have : XInstr.lea 6 6 0 = i := Option.some.inj f
    subst i; cases a
    change Active q x at h
    obtain ⟨⟨page, gp, one, lo, room⟩, ne⟩ := h
    refine ⟨⟨page, gp, one, ?_, ?_⟩, ne⟩
    · change 0x40200 ≤ x.r 6 + x.r 0; omega
    · change x.r 6 + x.r 0 + x.r 2 ≤ _; omega
  · have : XInstr.movR 14 2 = i := Option.some.inj f
    subst i; cases a
    exact ⟨h, rfl⟩
  · have : XInstr.zero 13 = i := Option.some.inj f
    subst i; cases a
    exact h
  · have : XInstr.subR 14 0 = i := Option.some.inj f
    subst i; cases a
    change Active q x 1 ∧ x.r 14 = x.r 2 at h
    exact ⟨h.1, decrement small h.1 h.2⟩
  · have : XInstr.cmovb 14 13 = i := Option.some.inj f
    subst i; cases a
    change Active q x 1 ∧ x.r 14 + 1 = x.r 2 ∧ x.cf = false at h
    simp only [exec1, h.2.2, Bool.false_eq_true, ite_false]
    exact h
  · have : XInstr.movR 2 14 = i := Option.some.inj f
    subst i; cases a
    change Active q x 1 ∧ x.r 14 + 1 = x.r 2 ∧ x.cf = false at h
    obtain ⟨⟨⟨page, gp, one, lo, room⟩, _⟩, eq, _⟩ := h
    refine ⟨page, gp, one, lo, ?_⟩
    change x.r 6 + x.r 14 ≤ _; omega

private theorem step {p p' i} (small : q.code.length ≤ 256) (h : Inv q p x)
    (f : fetchX Invoke.program p = some i) (a : next i p x = some p') :
    Inv q p' (exec1 i x) := by
  obtain ⟨pos, ok⟩ := site f
  have check := (Bool.and_eq_true_iff.mp ok).2
  split at check
  · rename_i lt
    cases i <;> simp only [saves, Bool.false_eq_true] at check <;> try contradiction
    cases a
    rw [Inv, ite_eq_left (by omega)] at h ⊢
    exact push _ small pos lt h
  split at check
  · cases i <;> simp only [returns, Bool.false_eq_true] at check <;> try contradiction
    all_goals cases a; rw [Inv, ite_eq_right (by omega), ite_eq_left (by omega)]; trivial
  split at check
  · rename_i regular
    obtain ⟨op, edge⟩ := Bool.and_eq_true_iff.mp check
    exact (clear (target edge a)).mpr (preserve ((clear regular.1).mp h) op)
  · unfold Clear at *
    by_cases early : p ≤ 13
    · exact guard (by omega) h f a
    by_cases reading : p ≤ 17
    · exact loadStep small (by omega) h f a
    · exact spend small (by omega) h f a

private theorem along {p p'} (small : q.code.length ≤ 256) (h : Inv q p x)
    (path : XSteps Invoke.program p x p' y k) : Inv q p' y := by
  induction path with
  | refl => exact h
  | step f a _ ih => exact ih (step small h f a)

private theorem start (e : ServicePilotGuestDecode.Entry pilot q x) : Inv q 0 (afterCall x) := by
  have w := ServicePilotCallWarm.call_warm e.ready e.ht e.hp e.hk e.sp
  refine ⟨⟨⟨w.hit, ?_⟩, (w.regs 6 (by decide)).trans e.ptr,
    (w.regs 2 (by decide)).trans e.len⟩, w.stack, w.rsp⟩
  intro j hj
  have := e.small
  exact (w.data (8*j) (by omega)).trans (e.payload j hj)

/-- The cold entry determines the data and stack translations used in the
proof. No completed execution, supplied hit, or paired admission is needed. -/
theorem lifted_load {p d a} (e : ServicePilotGuestDecode.Entry pilot q x)
    (path : XSteps Invoke.program 0 (afterCall x) p y k)
    (f : fetchX Invoke.program p = some (.ld d a)) : ∃ j, Read q y d a j := by
  have loc := (Bool.and_eq_true_iff.mp (site f).2).1
  simp only [dataSite, decide_eq_true_eq] at loc
  obtain ⟨rfl, rfl, rfl⟩ := loc
  have h := along e.small (start e) path
  change Active q y ∧ y.r 14 = 8*y.r 6 at h
  exact read e.small h.1 h.2

private theorem unrel {rel i d a} (h : withRel rel i = .ld d a) : i = .ld d a := by
  cases i <;> first | exact h | contradiction

/-- Every live ordinary load in a decoded normal call reads the staged byte
of the actual request. The only site premise is what the live bytes decode. -/
theorem every_load {scratch gf u out d a len}
    (e : Execution pilot q x scratch (load pilot ram) gf u z out n)
    (decoded : Decoded (load pilot ram) q (guest pilot x u) z n)
    (seg : ServicePilotLiveDecode.Trace 0x200030 (afterCall (guest pilot x u)) pc y k)
    (op : decodeAt (bytes y) pc = some (.ld d a, len)) : ∃ j, Read q y d a j := by
  obtain ⟨p, i, path, _, f, dec⟩ := lift_prefix e.run decoded seg
  have eq : withRel (relAt Invoke.program p.toNat i) i = .ld d a :=
    congrArg Prod.fst (Option.some.inj (dec.symm.trans op))
  rw [unrel eq] at f
  exact lifted_load e.start.entry path f

#print axioms lift_prefix
#print axioms lifted_load
#print axioms every_load

end FormLang.Architecture.ServicePilotInvokeData
