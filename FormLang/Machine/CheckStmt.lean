import FormLang.Machine.Window

namespace FormLang.Machine.CheckStmt
open Proc Spine Supervisor

def check (f : File) (top : Nat) (x : Out) (s : Site) : Bool :=
  match s.stmt with
  | .enter _ n => decide (floor + 8 + (frameSize n).toNat ≤ x.frame.sp.toNat)
  | .call .. => decide (floor + 8 ≤ x.frame.sp.toNat)
  | .store w r _ d => Window.clear f x.frame.bp.toNat top (r.get x.frame + d) w.bytes
  | _ => true

theorem exact_check {f : File} {top : Nat} {x : Out} {s : Site} :
    check f top x s = true ↔ Spine.Allowed f top x.frame s.stmt ∧ Guard.Protect x (.site s) := by
  rw [check, Guard.Protect]
  cases s.stmt <;> simp [Allowed, Footprint.Away, Window.clear_iff]
  constructor
  · intro h
    exact ⟨fun a ha => h a (.inl ha), fun a ha => h a (.inr ha)⟩
  · rintro ⟨h, g⟩ a (ha | ha)
    · exact h a ha
    · exact g a ha

end FormLang.Machine.CheckStmt
