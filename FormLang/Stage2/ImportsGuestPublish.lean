import FormLang.Stage2.ImportsGuestRun
import FormLang.Stage2.ProofImports
import FormLang.Stage1.Run

/-! The slot 9 result ABI. `Written` names only an already emitted prefix.
The last delimiter, status, and size follow by executing the actual final
blocks, including the extra boundary when the root has no local text. -/
namespace FormLang.Stage2.ImportsGuest
open ProofJobs SelfHost SelfHost.Stage1

structure Written (s : St) (xs : Cells) : Prop where
  data : At s.mem 1048576 xs
  out : s.regs R.out = 1048576 + xs.length

structure Published (s : St) (code : Nat) (xs : Cells) : Prop where
  status : s.mem 524286 = code
  size : s.mem 524287 = xs.length
  data : At s.mem 1048576 xs

abbrev Result (s : St) (imports root : Cells) := Published s 0 (imports ++ 0 :: (root ++ [0]))

variable {s t : St} {xs ys imports root : Cells} {code : Nat}

theorem Result.size (out : Result s imports root) :
    s.mem 524287 = imports.length + root.length + 2 := by
  have h := Published.size out
  simp only [List.length_append,List.length_cons,List.length_nil] at h
  omega

theorem Written.frame (w : Written s xs) (out : t.regs R.out = s.regs R.out)
    (same : ∀ i, 1048576 ≤ i → i < s.regs R.out → t.mem i = s.mem i) : Written t xs :=
  ⟨At_frame w.data (fun i lo hi => same i lo (w.out.symm ▸ hi)),out.trans w.out⟩

theorem Written.append (w : Written s xs) (out : t.regs R.out = s.regs R.out + ys.length)
    (same : ∀ i, 1048576 ≤ i → i < s.regs R.out → t.mem i = s.mem i)
    (text : At t.mem (s.regs R.out) ys) : Written t (xs ++ ys) := by
  refine ⟨At_append.mpr ⟨At_frame w.data ?_,?_⟩,?_⟩
  · intro i lo hi; exact same i lo (w.out.symm ▸ hi)
  · rwa [w.out] at text
  · rw [out,w.out,List.length_append,Nat.add_assoc]

def putZero (s : St) : St := setReg (store s (s.regs R.out) 0) R.out (s.regs R.out + 1)

theorem Written.zero (w : Written s xs) : Written (putZero s) (xs ++ [0]) := by
  refine ⟨?_,?_⟩
  · change At (Isa.upd s.mem (s.regs R.out) 0) _ _
    rw [w.out]; exact At_snoc w.data 0
  · change s.regs R.out + 1 = _
    rw [w.out,List.length_append,List.length_singleton,Nat.add_assoc]

theorem publish (w : Written s xs) (status : s.mem 524286 = code) :
    ∃ t, Run B.publish s B.halt t ∧ Published t code xs := by
  let t := store s 524287 (s.regs R.out - 1048576)
  have run : Run B.publish s B.halt t := Run.store (Run.jump (l := .halt) Run.refl)
  refine ⟨t,run,status,?_,At_upd_out w.data (.inl (by decide))⟩
  change Isa.upd s.mem 524287 (s.regs R.out - 1048576) 524287 = _
  rw [Isa.upd,ite_eq_left rfl,w.out]
  omega

theorem success (w : Written s xs) : ∃ t, Run B.success s B.halt t ∧ Published t 0 (xs ++ [0]) := by
  let u := store (putZero s) 524286 0
  have path : Run B.success s B.publish u :=
    Run.store (Run.assign (Run.store (Run.jump (l := .publish) Run.refl)))
  have w' : Written u (xs ++ [0]) := ⟨At_upd_out w.zero.data (.inl (by decide)),w.zero.out⟩
  obtain ⟨t,tail,output⟩ := publish w' (code := 0) rfl
  exact ⟨t,path.trans tail,output⟩

theorem finish (noRequests : s.regs R.requests = 1850000) (empty : s.regs R.pending = 0 ↔ root = [])
    (w : Written s (imports ++ if root = [] then [] else 0 :: root)) :
    ∃ t, Run B.finish s B.halt t ∧ Result t imports root := by
  have enter : ∃ u, Run B.finish s B.success u ∧ Written u (imports ++ 0 :: root) := by
    by_cases nil : root = []
    · subst root
      rw [ite_eq_left rfl,List.append_nil] at w
      exact ⟨_,Run.no (decide_eq_false (fun ne => ne noRequests))
        (Run.no (decide_eq_false (fun ne => ne (empty.mpr rfl)))
          (Run.store (Run.assign (Run.label Run.refl)))),w.zero⟩
    · rw [ite_eq_right nil] at w
      exact ⟨s,Run.no (decide_eq_false (fun ne => ne noRequests))
        (Run.yes (l := .success) (decide_eq_true (mt empty.mp nil)) Run.refl),w⟩
  obtain ⟨u,first,ready⟩ := enter
  obtain ⟨t,tail,out⟩ := success ready
  rw [List.append_assoc,List.cons_append] at out
  exact ⟨t,first.trans tail,out⟩

end FormLang.Stage2.ImportsGuest
