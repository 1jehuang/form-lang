import FormLang.Stage2.ModuleGuestRun
import FormLang.Stage2.ModuleGuestContract

/-! Every Sys row is checked byte for byte, including whitespace and the
last byte before the terminator. The seen flag is monotone, and no other
memory changes. -/
namespace FormLang.Stage2.ModuleGuest.Root
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {s t : St} {xs : Cells} {c : Nat}

def SysChars (xs : Cells) := ∀ c ∈ xs, space c = true ∨ opcode c = true

private def tests (cs : List (Fin (2 ^ 64))) : Cursor :=
  cs.foldr (fun c tail => .branch ⟨.reg R.ch,.eq,.lit c⟩ Label.sys.bytes :: tail) (B.sys.drop 15)

private theorem check {letters : List (Fin (2 ^ 64))}
    (hit : s.regs R.ch ∈ letters.map Fin.val ∨ (48 ≤ s.regs R.ch ∧ s.regs R.ch ≤ 57)) :
    Run (tests letters) s B.sys s := by
  induction letters with
  | nil =>
    obtain ⟨lo,hi⟩ := hit.resolve_left (List.not_mem_nil)
    exact .no (decide_eq_false (Nat.not_lt.mpr lo))
      (.no (decide_eq_false (Nat.not_lt.mpr hi)) (.jump .refl))
  | cons c xs ih =>
    by_cases h : s.regs R.ch = c.val
    · exact .yes (decide_eq_true h) .refl
    · exact .no (decide_eq_false h) (ih (hit.imp_left fun m => (List.mem_cons.mp m).resolve_left h))

private theorem op_run (hit : opcode (s.regs R.ch) = true) : Run (B.sys.drop 5) s B.sys s := by
  apply check (letters := [65,70,73,76,77,80,82,83,84,87])
  change s.regs R.ch ∈ ascii "AFILMPRSTW" ∨ _
  simpa only [opcode,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem,or_comm] using hit

private theorem big (hit : opcode c = true) : 32 < c := by
  have eq : ascii "AFILMPRSTW" = [65,70,73,76,77,80,82,83,84,87] := rfl
  simp [opcode,eq] at hit; omega

private structure Step (c : Nat) (s t : St) : Prop where
  run : Run B.sys s B.sys t
  regs : ∀ i, i ≠ R.p → i ≠ R.ch → t.regs i = s.regs i
  p : t.regs R.p = s.regs R.p + 1
  frame : ∀ a, a ≠ 5001 → t.mem a = s.mem a
  seen : s.mem 5001 ≠ 0 ∨ opcode c = true → t.mem 5001 ≠ 0

private theorem one (live : s.regs R.p < s.regs R.stop) (hd : s.mem (s.regs R.p) = c)
    (valid : space c = true ∨ opcode c = true) : ∃ t, Step c s t := by
  subst c
  let u := setReg (setReg s R.ch (s.mem (s.regs R.p))) R.p (s.regs R.p + 1)
  have frame (i) (a : i ≠ R.p) (b : i ≠ R.ch) : u.regs i = s.regs i := by simp [u,setReg,a,b]
  rcases valid with white|op
  · have le := of_decide_eq_true white
    exact ⟨u,.no (decide_eq_false (Nat.not_le.mpr live))
      (.assign (.assign (.yes (decide_eq_true le) .refl))),frame,rfl,fun _ _ => rfl,
      fun h => h.resolve_right (fun eq => Nat.not_le.mpr (big eq) le)⟩
  · refine ⟨store u 5001 1,.no (decide_eq_false (Nat.not_le.mpr live))
      (.assign (.assign (.no (decide_eq_false (Nat.not_le.mpr (big op))) (.store (op_run op))))),
      frame,rfl,fun a ha => ?_,fun _ => ?_⟩
    · exact ite_eq_right ha
    · exact Nat.one_ne_zero

structure Checked (xs : Cells) (s t : St) : Prop where
  run : Run B.sys s B.next t
  regs : ∀ i, i ≠ R.p → i ≠ R.ch → t.regs i = s.regs i
  frame : ∀ a, a ≠ 5001 → t.mem a = s.mem a
  seen : s.mem 5001 ≠ 0 ∨ xs.any opcode = true → t.mem 5001 ≠ 0

theorem sys (lo : 5001 < s.regs R.p) (data : At s.mem (s.regs R.p) xs)
    (stop : s.regs R.p + xs.length = s.regs R.stop) (ok : SysChars xs) : ∃ t, Checked xs s t := by
  induction xs generalizing s with
  | nil =>
    exact ⟨s,.yes (decide_eq_true (Nat.le_of_eq stop.symm)) .refl,fun _ _ _ => rfl,
      fun _ _ => rfl,fun h => h.resolve_right (by decide)⟩
  | cons c xs ih =>
    obtain ⟨hd,tl⟩ := At_cons.mp data
    obtain ⟨valid,more⟩ := List.forall_mem_cons.mp ok
    rw [List.length_cons] at stop
    obtain ⟨u,step⟩ := one (s := s) (by omega) hd valid
    have bytes : At u.mem (u.regs R.p) xs := by
      rw [step.p]; exact At_frame tl (fun a l _ => step.frame a (by omega))
    obtain ⟨t,out⟩ := ih (by rw [step.p]; omega) bytes
      (by rw [step.p,step.regs _ (by decide) (by decide)]; omega) more
    refine ⟨t,step.run.trans out.run,fun i a b => (out.regs i a b).trans (step.regs i a b),
      fun a h => (out.frame a h).trans (step.frame a h),?_⟩
    rw [List.any_cons,Bool.or_eq_true,←or_assoc]
    exact fun h => out.seen (h.imp_left step.seen)

end FormLang.Stage2.ModuleGuest.Root
