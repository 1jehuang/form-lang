import FormLang.Architecture.ServiceResidentIssuePolicy
import FormLang.Architecture.ServiceResidentPacket

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Request Account)

/-- Admission charges in packet order, paired with the corresponding live states. -/
def bill : List Sys.KResident.Entry → List XSt → Nat
  | e::es, x::xs => charge (account bankLayout x e.frame.owner) e.frame.decode + bill es xs
  | _, _ => 0

private theorem slotBounds (a : Account) (r : Option Request) :
    2 ≤ charge a r ∧ charge a r ≤ 83 := by
  cases r with
  | none => simp [charge]
  | some q =>
    simp only [charge, cost]
    repeat' first | split | omega

private theorem slotMaximum (a : Account) (r : Option Request) :
    charge a r = 83 ↔ ∃ q, r = some q ∧ Admission.decideRow bankLayout a (some q) = .run q := by
  cases r with
  | none => simp [charge]
  | some q =>
    simp only [Option.some.injEq, exists_eq_left', charge, cost, Admission.decideRow, bankLayout]
    repeat' first | (solve | simp_all) | split

theorem bounds {P : XSt → Sys.KResident.Entry → Prop} {es xs} (p : Packet.Each P es xs) :
    2 * es.length ≤ bill es xs ∧ bill es xs ≤ 83 * es.length := by
  induction p with
  | nil => simp [bill]
  | @cons x xs e es _ _ ih =>
    have h := slotBounds (account bankLayout x e.frame.owner) e.frame.decode
    rw [bill, List.length_cons]
    omega

theorem maximum {P : XSt → Sys.KResident.Entry → Prop} {es xs} (p : Packet.Each P es xs) :
    bill es xs = 83 * es.length ↔ Packet.Each (fun x e => ∃ q, e.frame.decode = some q ∧
      Admission.decideRow bankLayout (account bankLayout x e.frame.owner) (some q) = .run q) es xs := by
  induction p with
  | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
  | @cons x xs e es _ tail ih =>
    have head := slotMaximum (account bankLayout x e.frame.owner) e.frame.decode
    rw [bill, List.length_cons]
    constructor
    · intro h
      have h₁ := (slotBounds (account bankLayout x e.frame.owner) e.frame.decode).2
      have h₂ := (bounds tail).2
      exact .cons (head.mp (by omega)) (ih.mp (by omega))
    · intro h
      cases h with
      | cons a b =>
        rw [head.mpr a, ih.mpr b]
        omega

#print axioms bounds
#print axioms maximum

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
