import FormLang.Architecture.ServiceResidentRaw

/-! Preservation of the bank region in the resident projection only. -/
namespace FormLang.Architecture.ServiceResident.Charge
open Backend.X64 Sys.KResident ServiceResidentWitnessElf

def Same (v z : XSt) := ∀ a, 0x11b400 ≤ a → a < 0x11b900 → z.m.mem a = v.m.mem a

theorem Same.refl (v : XSt) : Same v v := fun _ _ _ => rfl

theorem Same.ret {v z w : XSt} {ok : Bool} (same : Same v z) (r : Return.Post z w ok) :
    Same v (Return.afterRet w) := by
  intro a lo hi
  rw [r.mem]
  exact same a lo hi

theorem Same.rows {v z : XSt} (same : Same v z) (i : Nat) (hi : i < 16) :
    Admission.account Admission.bankLayout z i = Admission.account Admission.bankLayout v i := by
  simp only [Admission.account, Admission.bankLayout]
  rw [same _ (by omega) (by omega), same _ (by omega) (by omega)]

private theorem ofFrame {v z : XSt} (mem : ∀ a, (a < 0x11afc8 ∨ 0x11afd0 ≤ a) →
    (a < 0x11c100 ∨ 0x11d1f0 ≤ a) → (a < 0x600000 ∨ 0x601000 ≤ a) →
    z.m.mem a = v.m.mem a) : Same v z := by
  intro a lo hi
  exact mem a (by omega) (by omega) (by omega)

theorem staged {h s b} (ok : Batch.Valid h s b) (v : XSt) (n : Nat) :
    Same v (Abort.staged v b n) :=
  ofFrame (Abort.staged_frame ok v n).2

theorem denied (v : XSt) (m n : Nat) : Same v (Abort.staged v ⟨m,[]⟩ n) :=
  ofFrame (Abort.staged_bounded ⟨m,[]⟩ (by simp) v n).2

theorem excessive {h m ps lane len} (bad : Raw.Oversize h m ps lane len) (v : XSt) (n : Nat) :
    Same v (Abort.excessive v m ps lane len n) := by
  refine ofFrame (Abort.excessive_frame v m ps lane len n bad.bounds.1 ?_).2
  intro q hq
  obtain ⟨tail, rows⟩ := bad.rows
  have id : q.1 ∈ owners m := by
    rw [rows]
    exact List.mem_append_left _ (List.mem_map_of_mem hq)
  exact ⟨List.mem_range.mp (List.mem_filter.mp id).1, bad.sizes q hq⟩

#print axioms Same.refl
#print axioms Same.ret
#print axioms Same.rows
#print axioms staged
#print axioms denied
#print axioms excessive
end FormLang.Architecture.ServiceResident.Charge
