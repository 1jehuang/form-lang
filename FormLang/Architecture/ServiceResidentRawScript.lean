import FormLang.Architecture.ServiceResidentRawFork

/-! Possible resident traffic up to a command horizon. An unobserved suffix
can describe an offered field, never a completed transfer. The only legal
choice between different scripts must be an input byte. -/
namespace FormLang.Architecture.ServiceResident.Raw
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}
variable {raw wire bad : Bytes} {front ops : List Op} {d : Nat → UInt8} {pass : Bool}

inductive Last (h : Header) (s : State) : List Op → Tag → Prop where
  | stop : Last h s (Abort.drain s) .stopped
  | mask {m : Nat} (fit : m < 2^16) (off : m &&& h.enabled ≠ m) : Last h s (masked m) .rejected
  | size {m ps lane len : _} (bad : Oversize h m ps lane len) : Last h s (wide m ps len) .rejected
  | echo {b wire pre e post bad : _} (ok : Batch.Valid h s b)
      (w : Abort.Wire h s b wire pre e post bad) (len : 17 ≤ bad.length) :
      Last h s (Abort.ops h s b wire) .rejected

inductive Script (h : Header) : State → Nat → List Op → Tag → Prop where
  | horizon {s : State} : Script h s 0 [] .online
  | last {s n ops tag : _} (a : Last h s ops tag) : Script h s (n+1) ops tag
  | next {s n b ops tag : _} (ok : Batch.Valid h s b)
      (tail : Script h (play s b).after n ops tag) :
      Script h s (n+1) (Traffic.turn h s b ++ ops) tag

inductive Start (limit : Nat) : List Op → Tag → Prop where
  | bad {n : Nat} (fit : n < 2^64) : Start limit (greet n) .rejected
  | good {h ops tag : _} (ok : Header.Valid h) (a : Script h h.start limit ops tag) :
      Start limit (Traffic.startup h ++ ops) tag

theorem Script.fill (h : Header) (s : State) (n : Nat) : ∃ ops tag, Script h s n ops tag := by
  cases n
  · exact ⟨_,_,.horizon⟩
  · exact ⟨_,_,.last .stop⟩

/-- A quiet mask poll has no finite end sample. Its receipt ends at the
last successful byte before the wait, not at an invented timeout. -/
def See (status : Status) (ops : List Op) (intended : Tag) (j : Nat) (xs : List Op) (tag : Tag) : Prop :=
  (∃ pass, Walk status 0 ops j pass xs ∧ tag = (if pass then intended else Tag.rejected)) ∨
  (tag = .waiting ∧ Walk status 0 xs j true xs ∧ (∀ n, Traffic.Quiet status false j n) ∧
    ∃ a tail, ops = xs ++ .idle a :: tail)

#print axioms Script.fill
end FormLang.Architecture.ServiceResident.Raw
