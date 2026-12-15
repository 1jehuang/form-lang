import FormLang.Backend.X64Branch
import FormLang.Sys.KBootQuota

namespace FormLang.Backend.X64.Quota.FinishPrice
open Isa Sys Sys.KAdmission Sys.KBootQuota

-- Only tail guards may fail, and their failure arm returns zero immediately.
private def rejects : Stmt → Bool
  | .basic (.li 16 0) => true
  | _ => false

private def shaped : Stmt → Bool → Bool
  | .basic _, _ | .asm [], _ => true
  | .seq a b, tail => shaped a false && shaped b tail
  | .ifz _ a b, tail => rejects b && (tail && shaped a true)
  | _, _ => false

private def successCost : Stmt → Nat
  | .basic b => xLen (.basic b)
  | .seq a b => successCost a + successCost b
  | .ifz _ a _ => 2 + successCost a
  | _ => 0

private theorem success {p s u c} (ev : Eval p s u c) {tail : Bool}
    (shape : shaped p tail = true) (ok : tail = true → u.regs 16 = 1) :
    Branch.bill p s = (u, successCost p) := by
  induction p generalizing s u c tail with
  | basic => cases ev; rfl
  | seq a b ia ib =>
    simp only [shaped, Bool.and_eq_true] at shape
    cases ev with
    | seq ea eb => simp only [Branch.bill, ia ea shape.1 (by simp), ib eb shape.2 ok, successCost]
  | ifz r a b ia _ =>
    have hb : b = .basic (.li 16 0) ∧ tail = true ∧ shaped a true = true := by
      simp only [shaped, Bool.and_eq_true] at shape
      refine ⟨?_,shape.2⟩
      have h := shape.1
      unfold rejects at h
      split at h <;> simp_all
    obtain ⟨rfl, rfl, ha⟩ := hb
    cases ev with
    | ifz_z h e => simp only [Branch.bill, h, ite_true, ia e ha ok, successCost]
    | ifz_nz _ e => cases e; exact False.elim (Nat.zero_ne_one (ok rfl))
  | whilenz => simp [shaped] at shape
  | asm l =>
    cases l with
    | nil => obtain ⟨rfl, _⟩ := Eval.det ev (eval_skip s); rfl
    | cons => simp [shaped] at shape

def bodyPrice (_ : Op) : Nat := 127

private theorem successPrice {i op s u c}
    (ev : Eval (gen (transition (idOf i) false op)) s u c) (bit : u.regs 16 = 1) :
    (Branch.bill (gen (transition (idOf i) false op)) s).2 = bodyPrice op := by
  have shape : shaped (gen (transition (idOf i) false op)) true = true := by
    cases op <;> rfl
  have cost : successCost (gen (transition (idOf i) false op)) = bodyPrice op := by
    cases i <;> cases op <;> decide +kernel
  exact (congrArg Prod.snd (success ev shape (fun _ => bit))).trans cost

theorem launch {r m n i op} (call : Sys.KBootQuota.Call r i op m n 1) (scratch : Mem) :
    (Branch.bill (gen (transition (idOf i) false op))
      (args scratch (arena m) 0 (m (KBootQuota.saved i)))).2 = bodyPrice op := by
  obtain ⟨u,c,ev,_⟩ := transition_spec (idOf i) false op
    (args scratch (arena m) 0 (m (KBootQuota.saved i)))
  exact successPrice ev (call.exact scratch ev).1

theorem price {m i} (held : Held m i 1 false)
    (cur : m (base + Kernel.CUR) = Kernel.rec (idOf i).val) (scratch : Mem) :
    (Branch.bill (gen (transition (idOf i) false .finish))
      (args scratch (arena m) 0 (m (KBootQuota.saved i)))).2 = 127 := by
  let s := args scratch (arena m) 0 (m (KBootQuota.saved i))
  have h := held.2.2
  have allow : Allowed (idOf i) false .finish s := by
    refine ⟨cur,h.phase,h.epoch,by change 0 < maxWord; decide,?_,?_,?_,?_⟩
    · change 0 < m (KBootQuota.saved i); rw [held.1]; decide
    · change m (addr i) ≤ maxWord; rw [h.capacity]; decide
    · change m (KBootQuota.saved i) + m (addr i + 6) ≤ m (addr i)
      rw [held.1,h.spare.2.2,h.capacity]; decide
    · change m (addr i + 3) = m (KBootQuota.saved i); rw [held.1]; exact h.charge
  obtain ⟨u,c,ev,res⟩ := transition_spec (idOf i) false .finish s
  have bit := (res.resolve_right (fun bad => bad.1 allow)).2.1
  exact successPrice ev bit

end FormLang.Backend.X64.Quota.FinishPrice
