import FormLang.Machine.ObjectFill
import FormLang.Machine.ObjectPins
import FormLang.Machine.ObjectSeen
import FormLang.Machine.ObjectSlots

/-! Allocation is total on the scalar object interface. No successful
allocation, existence of a free register, or trusted assignment is assumed. -/
namespace FormLang.Machine.ObjectAllocated
open Obj ObjectMap ObjectPlan Isa

/-- Source checks only. In particular a result must occur in the source;
paired results must be distinct argument registers. -/
def supported (C : List Instr) (o : Result) : Bool :=
  C.all (fun row => (reads row).all (· < 27)) &&
  o.regs.all (fun i => C.any (fun row => (reads row).contains i)) &&
  match o with
  | .pair a b => a != b && a < 6 && b < 6
  | _ => true

private theorem complete {m : Mode} (p : m.Good) : good m = true := by
  cases m with
  | spill => rfl
  | regs h =>
    change Valid h at p
    simp only [good,List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,beq_iff_eq,bne_iff_ne]
    intro i hi
    have u := (List.mem_filter.mp hi).2
    constructor
    · by_cases ge : i ≥ 6
      · exact .inl ge
      · exact .inr (p.abi i u (by omega))
    intro j hj
    by_cases eq : h i = h j
    · exact .inr (p.inj i j u (List.mem_filter.mp hj).2 eq)
    · exact .inl eq

variable {C : List Instr} {o : Result}

private theorem source (p : supported C o = true) :
    (∀ i, Mentioned C i → i < 27) ∧ (∀ i ∈ o.regs, Mentioned C i) := by
  simp only [supported, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.contains_iff_mem] at p
  exact ⟨fun i ⟨row,hr,hi⟩ => p.1.1 row hr i hi, p.1.2⟩

private theorem choice (p : supported C o = true) :
    6 ≤ result o.regs ∧ result o.regs < 27 := by
  obtain ⟨lo,vis⟩ := source p
  cases o with
  | void | pair => simp [Result.regs,result]
  | one r =>
    have := lo r (vis r (by simp [Result.regs]))
    simp [Result.regs, result]; split <;> omega

private theorem usable (p : supported C o = true) :
    let m := assign C o.regs
    m.Good ∧ (∀ i, Mentioned C i → m.has i = true) ∧
    (∀ h, m = .regs h → Mentioned C (result o.regs) → h (result o.regs) = 0) := by
  obtain ⟨bounds,_⟩ := source p
  let ss := slots pool (result o.regs)
  let a := pin (seen C) ss
  have order : Pool ss (result o.regs) := ObjectSlots.permuted (choice p).1 (choice p).2
  have start := ObjectPins.initial (v := seen C) order
  have visible := fun i hi => (ObjectSeen.visible (C := C) (i := i) (bounds i hi)).mpr hi
  dsimp only
  cases e : assign C o.regs with
  | spill => exact ⟨True.intro, fun i hi => decide_eq_true (bounds i hi), by simp⟩
  | regs h =>
    change fill a (pending (seen C) a) (vacant (seen C) ss) = .regs h at e
    have finish := ObjectFill.finished start.holds e
    refine ⟨finish.valid,fun i hi => finish.visible i
      (start.visible i (bounds i hi) (visible i hi)),?_⟩
    intro h' eq hr
    cases eq
    obtain ⟨u,v⟩ := start.fixed _ _ order.rax (visible _ hr)
    exact (finish.fixed _ u).trans v

theorem correct (p : supported C o = true) :
    let m := assign C o.regs
    good m = true ∧ legal m o = true ∧ ∀ i ∈ C, usedBy m i = true := by
  dsimp only
  obtain ⟨valid,has,pinned⟩ := usable p
  refine ⟨complete valid,?_,fun _ h => ObjectSeen.rows has h⟩
  have vis := (source p).2
  cases o with
  | void => rfl
  | one r =>
    have hr := vis r (by simp [Result.regs])
    have ready := has r hr
    cases e : assign C (Result.one r).regs with
    | spill => rw [e] at ready; simp [legal,ready]
    | regs h =>
      rw [e] at ready
      rw [legal,Bool.and_eq_true]
      refine ⟨ready,?_⟩
      by_cases lt : r < 6
      · simp [lt]
      have pick : result (Result.one r).regs = r := by simp [Result.regs,result,Nat.le_of_not_lt lt]
      have pin := pinned h e
      rw [pick] at pin
      simp [pin hr]
  | pair a b =>
    have shape := (Bool.and_eq_true _ _).mp p |>.2
    simpa only [legal,has a (vis a (by simp [Result.regs])),has b (vis b (by simp [Result.regs])),
      Bool.and_true] using shape

end FormLang.Machine.ObjectAllocated
