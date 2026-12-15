import FormLang.Backend.X64GuestWrapperLow

/-! Invoke stack bounds depend only on control flow and the entry registers. -/
namespace FormLang.Architecture.ServicePlatformInvokeDepth
open Backend.X64 Sys.KService
open Guest.Low.Wrapper (exitPC)

variable {x y z : XSt} {r k : Nat} {b : ByteArray} {q : Request}

private def depth (p : Int) : Nat := min 6 (min p.toNat (exitPC - p).toNat)

private theorem bound (p : Int) : depth p ≤ 6 := Nat.min_le_left ..

private def addr (j : Nat) : Nat := 0x204ff8 - 8*j

private def steady (p j : Int) : Bool := decide (6 ≤ j ∧ depth j = depth p)

private def valid (p : Int) : XInstr → Bool
  | .push r => decide (p < 6 ∧ r ≠ RSP ∧ depth (p+1) = depth p + 1)
  | .pop r => decide (6 ≤ p+1 ∧ r ≠ RSP ∧ depth p = depth (p+1) + 1)
  | .ret => true
  | .jz d => steady p (p+1) && steady p (p+d)
  | .jmp d => steady p (p+d)
  | .st .. | .stn .. | .ldz .. => false
  | .movI d _ | .lea d .. | .leaS d .. | .ld d _ | .movR d _ | .zero d
  | .subR d _ | .cmovb d _ => steady p (p+1) && RSP != d
  | _ => steady p (p+1)

private theorem layout : Invoke.program.zipIdx.all (fun z => valid z.2 z.1) := by
  decide +kernel

private theorem site {p i} (f : fetchX Invoke.program p = some i) : valid p i := by
  unfold fetchX at f
  split at f <;> try contradiction
  rename_i hp
  have m : (i, p.toNat) ∈ Invoke.program.zipIdx :=
    List.mem_of_getElem? (i := p.toNat) (by simp [List.getElem?_zipIdx, f])
  simpa only [Int.toNat_of_nonneg hp] using List.all_eq_true.mp layout _ m

variable {p j : Int}

theorem legal {p i} (f : fetchX Invoke.program p = some i) :
    (∀ a s, i ≠ .st a s) ∧ (∀ n a s, i ≠ .stn n a s) ∧ (∀ n d a, i ≠ .ldz n d a) := by
  have h := site f
  exact ⟨fun _ _ e => by subst i; contradiction, fun _ _ _ e => by subst i; contradiction,
    fun _ _ _ e => by subst i; contradiction⟩

private structure Inv (x : XSt) (p : Int) (y : XSt) : Prop where
  sp : y.r RSP = addr (depth p)
  regs : p < 6 → ∀ r, r ≠ RSP → y.r r = x.r r

private theorem Inv.keep (s : Inv x p y) (edge : 6 ≤ j ∧ depth j = depth p)
    (sp : z.r RSP = y.r RSP) : Inv x j z :=
  ⟨by rw [sp, s.sp, edge.2], fun h => (Int.not_lt.mpr edge.1 h).elim⟩

private theorem push_regs : (exec1 (.push r) y).r = (y.set RSP (y.r RSP - 8)).r := by
  simp only [exec1, x86, X86.step, XSt.r]; split <;> rfl

private theorem Inv.step {i : XInstr} (s : Inv x p y)
    (ok : valid p i) (a : next i p y = some j) : Inv x j (exec1 i y) := by
  cases i <;> simp only [valid, steady, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq,
    Bool.false_eq_true] at ok <;> try contradiction
  all_goals simp only [next, Option.some.injEq] at a <;> try contradiction
  all_goals subst j
  case push =>
    constructor
    · rw [push_regs, ok.2.2]; simp [s.sp, addr, Nat.mul_add, Nat.sub_sub]
    · intro _ d hd; rw [push_regs]; simp [hd, s.regs ok.1 d hd]
  case pop =>
    have := bound p
    refine ⟨?_, fun h => (Int.not_lt.mpr ok.1 h).elim⟩
    simp [exec1, s.sp, addr]; omega
  case ld =>
    apply s.keep ok.1
    simp only [exec1, x86, X86.step, XSt.r]; split <;> simp [X86.upd, ok.2]
  case jz => split <;> first | exact s.keep ok.2 rfl
                             | exact s.keep ok.1 rfl
  case cmovb =>
    simp only [exec1]; split <;> refine s.keep ok.1 ?_ <;> simp [ok.2]
  all_goals first | exact s.keep ok rfl
                  | refine s.keep ok.1 ?_
  all_goals simp [exec1, x86_mov, x86_add, XSt.set, XSt.r, X86.upd, ok.2]

private theorem along (s : Inv x p y) (path : XSteps Invoke.program p y j z k) : Inv x j z := by
  induction path with
  | refl => exact s
  | step f a _ ih => exact ih (s.step (site f) a)

private theorem inv {t} (e : Guest.Low.Wrapper.Entry b t q x)
    (pre : XSteps Invoke.program 0 x p y k) : Inv x p y :=
  along ⟨e.rsp, fun _ _ _ => rfl⟩ pre

theorem push {b q x p y k r t} (e : Guest.Low.Wrapper.Entry b t q x)
    (pre : XSteps Invoke.program 0 x p y k) (f : fetchX Invoke.program p = some (.push r)) :
    r ≠ RSP ∧ y.r r < W ∧ 0x204fc8 ≤ y.r RSP - 8 ∧ y.r RSP - 8 < 0x204ff8 ∧
      (y.r RSP - 8) % 8 = 0 := by
  have h := site f
  simp only [valid, decide_eq_true_eq] at h
  have s := inv e pre
  refine ⟨h.2.1, by rw [s.regs h.1 r h.2.1]; exact e.fit r, ?_⟩
  have := bound (p+1)
  rw [s.sp]; unfold addr; omega

theorem pop {b q x p y k r t} (e : Guest.Low.Wrapper.Entry b t q x)
    (pre : XSteps Invoke.program 0 x p y k) (f : fetchX Invoke.program p = some (.pop r)) :
    r ≠ RSP ∧ 0x204fc8 ≤ y.r RSP ∧ y.r RSP < 0x204ff8 ∧ y.r RSP % 8 = 0 := by
  have h := site f
  simp only [valid, decide_eq_true_eq] at h
  refine ⟨h.2.1, ?_⟩
  have := bound p
  rw [(inv e pre).sp]; unfold addr; omega

end FormLang.Architecture.ServicePlatformInvokeDepth
