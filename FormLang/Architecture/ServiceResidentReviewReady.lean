import FormLang.Architecture.ServiceResidentGrant

/-! First-ready receipts in the projected model only. -/
namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident ServiceResidentWitnessElf

def offered (input : Bytes) (tail : Nat → UInt8) (k : Nat) : UInt8 :=
  input[k]?.getD (tail k)

theorem offered_agrees (input : Bytes) (tail : Nat → UInt8) (ops : List Traffic.Op) :
    Agrees (offered input tail) input ops := by
  intro k hk _
  simp [offered, List.getElem?_eq_getElem hk]

theorem ready_receipt {mem x input output h bs entries u limit}
    (boot : Startup.Armed mem x) (s : Session input output h bs entries u)
    (more : bs.length < limit) (f : Controller.Inputs) (tail : Nat → UInt8) :
    Raw.Receipt mem x f (fun _ => 0x21) (offered input tail) limit
      (input.length + output.length) (Traffic.schedule h bs) .stopped := by
  obtain ⟨valid, offers⟩ := offers_iff.mpr ⟨_, _, _, _, s⟩
  refine (Raw.stopped_iff boot).mpr ⟨h, bs, valid, offers, more, rfl, ?_, Traffic.immediate s⟩
  rw [Raw.Follows, (Traffic.ordered s).rx]
  apply List.ext_getElem
  · rw [Raw.window_length]
  · intro k hk _
    simp [Raw.window, offered, List.getElem?_eq_getElem hk]

#print axioms offered_agrees
#print axioms ready_receipt
end FormLang.Architecture.ServiceResident.Grant
