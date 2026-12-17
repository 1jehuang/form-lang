import FormLang.Stage2.ModuleGuestMemory

/-! The eight nonempty, post-tested byte-copy loops in module.form. All
consume a real RAM slice. The term loop additionally checks every imported
character for `@`. Other loops do not acquire that restriction. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs SelfHost SelfHost.Stage1

inductive Copy where
  | name | text | job | payload | names | terms | goal | premise
  deriving DecidableEq

namespace Copy

def src : Copy → Fin 23
  | .premise => R.start
  | _ => R.p

def dst : Copy → Fin 23
  | .name => R.names
  | .text => R.terms
  | _ => R.out

def limit (c : Copy) (s : St) : Nat :=
  match c with
  | .name | .job => s.mem 5004
  | .text | .payload => s.regs R.stop
  | .names => s.regs R.names
  | .terms => s.regs R.terms
  | .goal => s.regs R.split
  | .premise => s.regs R.link

def first : Copy → Cursor
  | .name => B.copy_name
  | .text => B.copy_term
  | .job => B.job_name
  | .payload => B.payload
  | .names => B.emit_names
  | .terms => B.emit_text
  | .goal => B.copy_goal
  | .premise => B.premise

def last : Copy → Cursor
  | .name => B.term_text
  | .text => B.next
  | .job => B.job_nul
  | .payload => B.payload_end
  | .names => B.names_end
  | .terms => B.text_end
  | .goal => B.goal_end
  | .premise => B.premise_end

def next (c : Copy) (s : St) : St :=
  setReg (setReg (store s (s.regs c.dst) (s.mem (s.regs c.src))) c.dst (s.regs c.dst + 1))
    c.src (s.regs c.src + 1)

structure Done (c : Copy) (xs : Cells) (s t : St) : Prop where
  run : Run c.first s c.last t
  wrote : Wrote s t (s.regs c.dst) xs
  source : t.regs c.src = s.regs c.src + xs.length
  dest : t.regs c.dst = s.regs c.dst + xs.length
  regs : ∀ i, i ≠ c.src → i ≠ c.dst → t.regs i = s.regs i

variable {c : Copy} {s t : St} {xs : Cells}

private theorem checked (h : s.regs R.mode = 1 → s.mem (s.regs R.p) ≠ 64) :
    Run B.copy_term s B.copy_char s := by
  by_cases imp : s.regs R.mode = 1
  · exact .no (decide_eq_false (fun h : s.regs R.mode ≠ 1 => h imp)) (.no (decide_eq_false (h imp)) (.label .refl))
  · exact .yes (decide_eq_true imp) .refl

private theorem again (valid : c = .text → s.regs R.mode = 1 → s.mem (s.regs c.src) ≠ 64)
    (off : 5004 < s.regs c.dst) (lt : s.regs c.src + 1 < c.limit s) :
    Run c.first s c.first (c.next s) := by
  cases c with
  | text =>
    exact (checked (valid rfl)).trans
      (.store (.assign (.assign (.yes (decide_eq_true lt) .refl))))
  | name | job =>
    have eq : ∀ dst, 5004 < s.regs dst →
        Isa.upd s.mem (s.regs dst) (s.mem (s.regs R.p)) 5004 = s.mem 5004 := by
      intro d hd; rw [upd_apply,ite_eq_right (Nat.ne_of_lt hd)]
    refine .store (.assign (.assign (.yes ?_ .refl)))
    exact decide_eq_true (Nat.lt_of_lt_of_le lt (Nat.le_of_eq (eq _ off).symm))
  | payload | names | terms | goal | premise =>
    exact .store (.assign (.assign (.yes (decide_eq_true lt) .refl)))

private theorem leave (valid : c = .text → s.regs R.mode = 1 → s.mem (s.regs c.src) ≠ 64)
    (off : 5004 < s.regs c.dst) (eq : s.regs c.src + 1 = c.limit s) :
    Run c.first s c.last (c.next s) := by
  cases c with
  | text =>
    exact (checked (valid rfl)).trans
      (.store (.assign (.assign (.no (decide_eq_false (Nat.not_lt.mpr (Nat.le_of_eq eq.symm))) (.jump .refl)))))
  | name | job =>
    have same : ∀ dst, 5004 < s.regs dst →
        Isa.upd s.mem (s.regs dst) (s.mem (s.regs R.p)) 5004 = s.mem 5004 := by
      intro d hd; rw [upd_apply,ite_eq_right (Nat.ne_of_lt hd)]
    refine .store (.assign (.assign (.no ?_ .refl)))
    exact decide_eq_false (Nat.not_lt.mpr (Nat.le_of_eq ((same _ off).trans eq.symm)))
  | payload | names | terms | goal | premise =>
    exact .store (.assign (.assign (.no (decide_eq_false (Nat.not_lt.mpr (Nat.le_of_eq eq.symm))) .refl)))

private theorem advance (c : Copy) (s : St) (off : 5004 < s.regs c.dst) :
    c.limit (c.next s) = c.limit s := by
  cases c with
  | name | job => exact ite_eq_right (Nat.ne_of_lt off)
  | _ => rfl

private theorem dest_next (c : Copy) (s : St) : (c.next s).regs c.dst = s.regs c.dst + 1 := by
  cases c <;> rfl

private theorem regs_next (c : Copy) (s : St) (i : Fin 23) (a : i ≠ c.src) (b : i ≠ c.dst) :
    (c.next s).regs i = s.regs i := by simp [next,setReg,a,b,store]

/-- Destination below source, above the control cells. No destination
contents or initial zero terminators are assumed. -/
theorem run (c : Copy) (data : At s.mem (s.regs c.src) xs) (ne : xs ≠ [])
    (stop : s.regs c.src + xs.length = c.limit s) (lo : 5004 < s.regs c.dst)
    (sep : s.regs c.dst + xs.length ≤ s.regs c.src)
    (valid : c = .text → s.regs R.mode = 1 → 64 ∉ xs) : ∃ t, c.Done xs s t := by
  induction xs generalizing s with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨hd,tl⟩ := At_cons.mp data
    have ok : c = .text → s.regs R.mode = 1 → s.mem (s.regs c.src) ≠ 64 := by
      intro hc hm h
      exact valid hc hm (List.mem_cons.mpr (.inl (h.symm.trans hd)))
    have one : Wrote s (c.next s) (s.regs c.dst) [x] :=
      Wrote.one (by rw [←hd]; rfl)
    have inc : (c.next s).regs c.src = s.regs c.src + 1 := by simp [next,setReg]
    rw [List.length_cons] at stop sep
    by_cases empty : xs = []
    · subst xs
      exact ⟨_,leave ok lo stop,one,inc,dest_next c s,regs_next c s⟩
    have pos := List.length_pos_iff.mpr empty
    have data' : At (c.next s).mem ((c.next s).regs c.src) xs := by
      rw [inc]
      exact one.keep tl (.inr (by simp; omega))
    have mode : (c.next s).regs R.mode = s.regs R.mode := by cases c <;> rfl
    obtain ⟨t,out⟩ := ih data' empty (by rw [inc,advance c s lo]; omega)
      (by rw [dest_next]; omega) (by rw [dest_next,inc]; omega)
      (fun hc hm h => valid hc (mode.symm.trans hm) (.tail _ h))
    refine ⟨t,(again ok lo (by omega)).trans out.run,one.cons out.wrote (dest_next c s),?_,?_,?_⟩
    · rw [out.source,inc,List.length_cons]; omega
    · rw [out.dest,dest_next,List.length_cons]; omega
    · exact fun i a b => (out.regs i a b).trans (regs_next c s i a b)

end Copy
end FormLang.Stage2.ModuleGuest
