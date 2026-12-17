import FormLang.Architecture.ServiceResidentAdvanceRoute

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
open Sys.KReady.X64 (program addr)

variable {n : Nat} {xs ys : List XInstr}

theorem Block.append (a : Block n xs) (b : Block (n+xs.length) ys) : Block n (xs++ys) := by
  induction a with
  | nil => exact b
  | cons h _ ih =>
    apply Block.cons h
    apply ih
    simpa only [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm _ 1] using b

private theorem Block.atIndex (a : Block n xs) {i : Nat} {op} (h : xs[i]? = some op) :
    Rule (n+i) op := by
  induction a generalizing i with
  | nil => simp at h
  | @cons n _ _ r _ ih =>
    cases i with
    | zero => cases h; exact r
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      rw [show n+i.succ = n+1+i by omega]
      exact ih h

theorem Block.fetched (a : Block 0 program) {pc op}
    (f : fetchX program pc = some op) {x q} (g : Region x) (m : Mark pc.toNat x)
    (d : Backend.X64.next op pc x = some q) :
    Allowed op x ∧ Region (exec1 op x) ∧ Closed x (exec1 op x) ∧ Mark q.toNat (exec1 op x) := by
  unfold fetchX at f
  split at f
  · rename_i lo
    have rule : Rule (0+pc.toNat) op := a.atIndex f
    rw [Nat.zero_add] at rule
    obtain ⟨ok,r,c,t⟩ := rule g m
    exact ⟨ok,r,c,t (by rw [Int.toNat_of_nonneg lo]; exact d)⟩
  · contradiction

/-- The entire region argument is by induction over the actual steps,
not by enumerating masks, candidate owners, loop counts or path lengths. -/
theorem Block.walk (a : Block 0 program) {pc x e y} (path : XSteps program pc x e y n)
    (g : Region x) (m : Mark pc.toNat x) :
    Span n (.native pc x) (.native e y) ∧ Closed x y ∧ Region y ∧ Mark e.toNat y := by
  induction path with
  | refl => exact ⟨Span.zero _,fun _ _ _ => rfl,g,m⟩
  | @step p t i p' _ _ k f d _ ih =>
    obtain ⟨ok,r,c,tgt⟩ := a.fetched f g m d
    obtain ⟨more,frame,last,mark⟩ := ih r tgt
    have one : Span 1 (.native p t) (.native p' (exec1 i t)) := by
      refine Span.one ?_ ?_ c.keeps
      · intro j atPc
        cases Option.some.inj (atPc.symm.trans f)
        exact ok
      · simp only [step,f,d,bind,Option.bind]
    rw [Nat.add_comm k]
    exact ⟨one.join more,fun p off ne => (frame p off ne).trans (c p off ne),last,mark⟩

theorem region {site x p m} (e : Scheduler.Entered site x) (h : Scheduler.Table x p m) :
    Region (Scheduler.enter site x) ∧ Mark 0 (Scheduler.enter site x) := by
  have t := e.table h
  refine ⟨⟨fun a s w => e.stack a s.1 (by have := s.2; omega) w,e.gp,?_,?_⟩,e.sp,e.off⟩
  · obtain ⟨i,hi,eq⟩ := t.index
    exact ⟨i,hi,t.cursor.trans eq⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact ⟨_,Nat.mod_lt _ (by decide : 0 < 16),t.links i hi⟩

#print axioms Block.append
#print axioms Block.fetched
#print axioms Block.walk
#print axioms region

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
