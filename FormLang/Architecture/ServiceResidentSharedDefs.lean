import FormLang.Architecture.ServiceResidentFrontView
import FormLang.Architecture.ServiceResidentBusFire

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open Backend.X64 (XSt)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes word)
open ServicePilotWirePoll (Status)

/-- The two table blocks belong to the walker. Safe slots are preserved by
checked external actions. Unaligned function keys do not represent slots. -/
instance safeDec (a : Nat) : Decidable (Safe a) := by
  unfold Safe ServiceResidentDma.reserved
  have dec (t : Sys.KBootPages.Tenant) : Decidable (ServicePilotDenied.TableByte t a) := by
    unfold ServicePilotDenied.TableByte
    infer_instance
  have either : (∀ t, ¬ServicePilotDenied.TableByte t a) ↔
      ¬ServicePilotDenied.TableByte .a a ∧ ¬ServicePilotDenied.TableByte .b a :=
    ⟨fun h => ⟨h _, h _⟩, fun h t => by cases t; exact h.1; exact h.2⟩
  letI : Decidable (∀ t, ¬ServicePilotDenied.TableByte t a) := decidable_of_iff' _ either
  infer_instance

def blend (c m : Bytes) : Bytes := fun a => if Safe a then c a else m a

def fill (m : Bytes) (p : Prime.Mem) : Prime.Mem := fun a =>
  if Safe a ∨ a % 8 ≠ 0 then p a else word m a

def setup (m : Bytes) (p : Prime.S) : Prime.S := {p with mem := fill m p.mem}

def backing (m : Bytes) (x : XSt) : XSt := {x with m := {x.m with mem := fill m x.m.mem}}

def input (m : Bytes) (s : S) : S := {s with base := backing m s.base}

def prior (m : Bytes) : Hello.State → Hello.State
  | .setup p => .setup (setup m p)
  | .serial p u => .serial (setup m p) u
  | .scrub p u w => .scrub (setup m p) u w

def install (m : Bytes) : State → State
  | .prior h => .prior (prior m h)
  | .intake p s => .intake (setup m p) (input m s)
  | .refusal p s w => .refusal (setup m p) (input m s) w

theorem fill_safe (m : Bytes) (p : Prime.Mem) (a : Nat) (h : Safe a) : fill m p a = p a :=
  ite_eq_left (.inl h)

theorem fill_upd (m : Bytes) (p : Prime.Mem) {a : Nat} (h : Safe a) (b : Nat) :
    fill m (X86.upd p a b) = X86.upd (fill m p) a b := by
  funext k
  by_cases key : k = a
  · subst k; rw [fill_safe _ _ _ h]; simp only [X86.upd,ite_true]
  · simp only [X86.upd, fill, ite_eq_right key]

#print axioms fill_safe
#print axioms fill_upd
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
