import FormLang.Architecture.ServiceResidentRawScript
import FormLang.Architecture.ServiceResidentRawApartHeader
import FormLang.Architecture.ServiceResidentRawApartSizes
import FormLang.Architecture.ServiceResidentRawApartMask
import FormLang.Architecture.ServiceResidentRawApartBatch
import FormLang.Architecture.ServiceResidentRawApartEcho

/-! Plans at the same command horizon either agree, including their end
tag, or first diverge on two alternative bytes of the same input operation. -/
namespace FormLang.Architecture.ServiceResident.Raw
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}
variable {raw wire bad : Bytes} {front ops : List Op} {d : Nat → UInt8} {pass : Bool}

variable {a z : List Op} {p q : Tag} {c : Batch} {limit : Nat}

private theorem right (f : Fork a z) (tail : List Op) : Fork a (z ++ tail) := by
  simpa only [List.append_nil] using f.suffix [] tail

private theorem turn (h : Header) (s : State) (f : Fork a (Traffic.intake b)) :
    Fork a (Traffic.turn h s b) := right (right f _) _

private theorem different (h : Header) (s : State)
    (f : Fork (Traffic.intake b) (Traffic.intake c)) :
    Fork (Traffic.turn h s b) (Traffic.turn h s c) := (f.suffix _ _).suffix _ _

private theorem mismatch {m : Nat} (fit : m < 2^16) (off : m &&& h.enabled ≠ m) :
    Fork (masked m) (Abort.drain s) := by
  have ne : m ≠ 0 := by rintro rfl; exact off (by simp)
  exact right (mask_apart fit (by decide : 0 < 2^16) ne) _

private theorem together (eq : a = z ∨ Fork a z) : Compare a p z p :=
  eq.imp (fun e => ⟨e,rfl⟩) id

/-- No terminal arm is an unnoticed prefix of a successful turn. -/
theorem Last.separate (last : Last h s a p) (ok : Batch.Valid h s b) :
    Fork a (Traffic.turn h s b) := by
  cases last with
  | stop => exact turn h s (right (stop_batch ok).symm _).symm
  | mask fit off => exact turn h s (mask_batch fit off ok)
  | size bad => exact turn h s (wide_batch bad ok)
  | echo valid w len =>
    rcases batch_apart valid ok with rfl | f
    · exact echo_turn valid w len
    · exact turn h s (right f.symm _).symm

theorem Last.compare (l : Last h s a p) (r : Last h s z q) : Compare a p z q := by
  cases l with
  | stop =>
    cases r with
    | stop => exact .inl ⟨rfl,rfl⟩
    | mask fit off => exact .inr (mismatch fit off).symm
    | size bad => exact .inr (right (mask_wide (by decide : 0 < 2^16) (.inl rfl) bad).symm _).symm
    | echo ok _ _ => exact .inr ((stop_batch ok).suffix _ _)
  | @mask m fit off =>
    cases r with
    | stop => exact .inr (mismatch fit off)
    | @mask n nf _ =>
      by_cases eq : m = n
      · exact .inl ⟨congrArg masked eq,rfl⟩
      · exact .inr (mask_apart fit nf eq)
    | size bad => exact .inr (mask_wide fit (.inr off) bad)
    | echo ok _ _ => exact .inr (right (mask_batch fit off ok) _)
  | size bad =>
    cases r with
    | stop => exact .inr (right (mask_wide (by decide : 0 < 2^16) (.inl rfl) bad).symm _)
    | mask fit off => exact .inr (mask_wide fit (.inr off) bad).symm
    | size other => exact together (wide_apart bad other)
    | echo ok _ _ => exact .inr (right (wide_batch bad ok) _)
  | echo ok w len =>
    cases r with
    | stop => exact .inr ((stop_batch ok).symm.suffix _ _)
    | mask fit off => exact .inr (right (mask_batch fit off ok) _).symm
    | size bad => exact .inr (right (wide_batch bad ok) _).symm
    | echo valid u n =>
      rcases batch_apart ok valid with rfl | f
      · exact together (echo_apart ok w len u n)
      · exact .inr (f.suffix _ _)

theorem Script.compare (l : Script h s limit a p) (r : Script h s limit z q) :
    Compare a p z q := by
  induction l generalizing z q with
  | horizon => cases r; exact .inl ⟨rfl,rfl⟩
  | last last =>
    cases r with
    | last other => exact last.compare other
    | next ok _ => exact .inr (right (last.separate ok) _)
  | next ok _ ih =>
    cases r with
    | last last => exact .inr (right (last.separate ok) _).symm
    | next valid more =>
      rcases batch_apart ok valid with rfl | f
      · exact (ih more).prepend _
      · exact .inr ((different h _ f).suffix _ _)

theorem Start.compare (l : Start limit a p) (r : Start limit z q) : Compare a p z q := by
  cases l with
  | bad fit =>
    cases r with
    | bad nf => exact together (short_apart fit nf)
    | good ok _ => exact .inr (right (short_good fit ok) _)
  | good ok t =>
    cases r with
    | bad fit => exact .inr (right (short_good fit ok) _).symm
    | good valid u =>
      rcases good_apart ok valid with rfl | f
      · exact (t.compare u).prepend _
      · exact .inr (f.suffix _ _)

#print axioms Last.separate
#print axioms Last.compare
#print axioms Script.compare
#print axioms Start.compare
end FormLang.Architecture.ServiceResident.Raw
