import Std.Data.HashMap
import FormLang.Stage2.NativeEntry
import FormLang.Design

/-! Finite certificates for the RV64 backend's dynamic safety premise. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa Backend.Rv64

/-- In a deterministic machine every path is a prefix of a halted run. -/
theorem safe_of_halted_run {C N a s b t c n} (h : SRun C N a s b t c n)
    (halt : fetch C b = none) : ReachableSafe C N a s := by
  induction h with
  | refl =>
    intro pc u cost i path hi
    cases path with
    | refl => rw [halt] at hi; contradiction
    | step hf _ _ => rw [halt] at hf; contradiction
  | step hf hs safe _ ih =>
    intro pc u cost i path hi
    cases path with
    | refl =>
      cases Option.some.inj (hf.symm.trans hi)
      exact safe
    | step hf' hs' tail =>
      cases Option.some.inj (hf.symm.trans hf')
      cases hs.symm.trans hs'
      exact ih halt tail hi

private def safeDec (N : Nat) (i : Instr) (s : MSt) : Decidable (Safe N i s) := by
  cases i with
  | basic b => cases b <;> unfold Safe <;> infer_instance
  | _ => unfold Safe; infer_instance

/-- Fuel counts Form instructions, not expanded RV64 instructions. Exhaustion
is not a certificate unless the machine has already stopped fetching. -/
def checkSafeRun (C : List Instr) (N : Nat) : Nat → Int → MSt → Bool
  | 0, pc, _ => (fetch C pc).isNone
  | fuel + 1, pc, s =>
    match fetch C pc with
    | none => true
    | some i =>
      let next := stepI i pc s
      @decide _ (safeDec N i s) && checkSafeRun C N fuel next.1 next.2.1

theorem checkSafeRun_run {C N fuel pc s} (h : checkSafeRun C N fuel pc s = true) :
    ∃ b t c n, SRun C N pc s b t c n ∧ fetch C b = none := by
  induction fuel generalizing pc s with
  | zero => exact ⟨_, _, _, _, .refl, by simpa [checkSafeRun] using h⟩
  | succ fuel ih =>
    rw [checkSafeRun] at h
    cases hf : fetch C pc with
    | none => exact ⟨_, _, _, _, .refl, hf⟩
    | some i =>
      rw [hf] at h
      letI := safeDec N i s
      obtain ⟨safe, rest⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨b,t,c,n,run,halt⟩ := ih rest
      exact ⟨b,t,_,_,.step hf rfl (of_decide_eq_true safe) run, halt⟩

theorem checkSafeRun_sound {C N fuel pc s} (h : checkSafeRun C N fuel pc s = true) :
    ReachableSafe C N pc s := by
  obtain ⟨_,_,_,_,run,halt⟩ := checkSafeRun_run h
  exact safe_of_halted_run run halt

/-- The retired Form instruction count suffices, including all loop visits. -/
theorem checkSafeRun_complete {C N a s b t c n} (h : SRun C N a s b t c n)
    (halt : fetch C b = none) : checkSafeRun C N (c.get .instr) a s = true := by
  induction h with
  | refl => simp [checkSafeRun, halt]
  | @step pc st i pc' st' cost _ _ _ _ hf hs safe _ ih =>
    have one := stepI_instr i pc st
    rw [hs] at one
    change cost.get .instr = 1 at one
    letI := safeDec N i st
    rw [Cost.add_get, one, Nat.add_comm, checkSafeRun, hf]
    simp only [hs, decide_eq_true safe, Bool.true_and]
    exact ih halt

/-- For self-compilation, termination already follows from `self_compile`.
The finite check is therefore equivalent to the backend safety premise. -/
theorem self_safe_iff {s : MSt} {N : Nat}
    (input : SelfHost.At s.mem Front.TXT (selfText ++ [0])) :
    ReachableSafe seedCode N 0 s ↔ ∃ fuel, checkSafeRun seedCode N fuel 0 s = true := by
  constructor
  · intro safe
    obtain ⟨_, _, _, _, _, _, run, _, _⟩ := self_compile input
    obtain ⟨_, trace⟩ := SRun.of_fetched run safe
    exact ⟨_, checkSafeRun_complete trace (fetch_end seedCode)⟩
  · rintro ⟨_, h⟩
    exact checkSafeRun_sound h

/-! An array for instruction fetch and sparse overlays avoid traversing
millions of nested `upd` closures when executing a long certificate. -/
private abbrev Cells := Std.HashMap Nat Nat

private def overlay (base : Nat → Nat) (writes : Cells) (a : Nat) :=
  writes.getD a (base a)

private theorem overlay_insert (f : Nat → Nat) (m : Cells) (a v : Nat) :
    overlay f (m.insert a v) = upd (overlay f m) a v := by
  funext x
  simp [overlay, Std.HashMap.getD_insert, upd, eq_comm (a := a) (b := x)]

private def view (s : MSt) (r m : Cells) : MSt := ⟨overlay s.regs r, overlay s.mem m⟩

private def update (s : MSt) (r m : Cells) (i : Instr) : Cells × Cells :=
  let st := view s r m
  match i with
  | .basic b =>
    let out := execB b st
    match b with
    | .li d _ | .add d .. | .sub d .. | .ld d _ | .ldw _ d _ =>
      (r.insert d (out.regs d), m)
    | .st a _ => (r, m.insert (st.regs a) (out.mem (st.regs a)))
    | .stw _ a _ => (r, m.insert (st.regs a / 8) (out.mem (st.regs a / 8)))
    | .fence => (r, m)
  | _ => (r, m)

private theorem update_eq (s : MSt) (r m : Cells) (i : Instr) (pc : Int) :
    view s (update s r m i).1 (update s r m i).2 = (stepI i pc (view s r m)).2.1 := by
  cases i with
  | basic b => cases b <;> simp [update, view, overlay_insert, execB, stepI, upd]
  | _ => rfl

private def fast (code : Array Instr) (N : Nat) (s : MSt) : Nat → Int → Cells → Cells → Bool
  | 0, pc, _, _ => (if 0 ≤ pc then code[pc.toNat]? else none).isNone
  | fuel + 1, pc, r, m =>
    match (if 0 ≤ pc then code[pc.toNat]? else none) with
    | none => true
    | some i =>
      let st := view s r m
      let writes := update s r m i
      @decide _ (safeDec N i st) && fast code N s fuel (stepI i pc st).1 writes.1 writes.2

private theorem fast_eq (C : List Instr) (N : Nat) (s : MSt) (fuel : Nat) (pc : Int) (r m : Cells) :
    fast C.toArray N s fuel pc r m = checkSafeRun C N fuel pc (view s r m) := by
  induction fuel generalizing pc r m with
  | zero => simp [fast, checkSafeRun, fetch]
  | succ fuel ih =>
    rw [fast, checkSafeRun]
    simp only [List.getElem?_toArray, fetch]
    split <;> simp only [ih, update_eq s r m _ pc]

/-- Efficient evaluation with exactly the same semantics as `checkSafeRun`. -/
def checkFast (C : List Instr) (N fuel : Nat) (pc : Int) (s : MSt) : Bool :=
  fast C.toArray N s fuel pc ∅ ∅

theorem checkFast_eq (C : List Instr) (N fuel : Nat) (pc : Int) (s : MSt) :
    checkFast C N fuel pc s = checkSafeRun C N fuel pc s := by
  rw [checkFast, fast_eq]
  have empty (f : Nat → Nat) : overlay f ∅ = f := by funext a; simp [overlay]
  simp [view,empty]

private def denseEntry (text : List Nat) : MSt :=
  let cells := (text ++ [0]).toArray
  ⟨fun _ => 0, fun a => if Front.TXT ≤ a then cells[a - Front.TXT]?.getD 0 else 0⟩

private theorem read_cell (xs : List Nat) (i : Nat) (h : i < xs.length) : xs[i]?.getD 0 = xs[i]! := by
  rw [List.getElem?_eq_getElem h, getElem!_pos xs i h]; rfl

private theorem denseEntry_eq (text : List Nat) : denseEntry text = initialForm text := by
  dsimp only [denseEntry, initialForm]
  congr 1
  funext a
  simp only [loadImg, List.getElem?_toArray]
  by_cases h : Front.TXT ≤ a
  · rw [ite_eq_left h]
    split
    · have hi : a - Front.TXT < (text ++ [0]).length := by omega
      exact read_cell _ _ hi
    · rw [List.getElem?_eq_none (by omega)]; rfl
  · rw [ite_eq_right h, ite_eq_right (by simp [h])]

/-- `#eval checkCold 5229597` tests the self build. Evaluation is diagnostic,
not a kernel proof of the Boolean premise below. -/
def checkCold (fuel : Nat) : Bool :=
  checkFast seedCode Resource.memoryEnd fuel 0 (denseEntry selfText)

theorem checkCold_sound {fuel} (h : checkCold fuel = true) :
    ReachableSafe seedCode Resource.memoryEnd 0 (initialForm selfText) := by
  rw [checkCold, denseEntry_eq, checkFast_eq] at h
  exact checkSafeRun_sound h

end FormLang.Stage2.NativeBootstrap
