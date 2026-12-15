import FormLang.Architecture.ServiceResidentRawProjection
import FormLang.Architecture.ServiceResidentRawSee
import FormLang.Architecture.ServiceResidentRawContinue

/-! The observed triplet is a function of the two input streams and horizon,
not the bootstrap state, the controller inputs or an untransferred proposal. -/
namespace FormLang.Architecture.ServiceResident.Raw
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}
variable {raw wire bad : Bytes} {front ops : List Op} {d : Nat → UInt8} {pass : Bool}

variable {limit next : Nat} {p q : Tag} {ys : List Op}
    {other : BootByteWalk.Bytes} {g : Controller.Inputs} {t : Status} {data : Nat → UInt8}

theorem Receipt.unique (l : Receipt ram x f status d limit j xs p)
    (r : Receipt other y g status d limit k ys q) : j = k ∧ xs = ys ∧ p = q := by
  obtain ⟨_,_,a,seen⟩ := l.result.planned
  obtain ⟨_,_,z,seen'⟩ := r.result.planned
  exact See.unique (a.compare z) l.input r.input seen seen'

/-- The status of a failing poll is consumed, its proposed RX byte is not.
A forever-quiet low mask cannot be inferred from a finite status prefix. -/
theorem Receipt.future (l : Receipt ram x f status d limit j xs p) (finite : p ≠ .waiting)
    (samples : ∀ n, n < j → t n = status n)
    (dataEq : ∀ n, n < (Traffic.stream false xs).length → data n = d n)
    (r : Receipt other y g t data limit k ys q) : j = k ∧ xs = ys ∧ p = q := by
  obtain ⟨_,_,a,seen⟩ := l.result.planned
  obtain ⟨_,_,z,seen'⟩ := r.result.planned
  exact See.unique (a.compare z) (l.unread dataEq).input r.input (seen.causal finite samples) seen'

/-- A stop, refusal or permanent wait is final regardless of how many more
attempts a client asks to observe. -/
theorem Receipt.final (l : Receipt ram x f status d limit j xs p) (endAt : p ≠ .online)
    (ge : limit ≤ next) : Receipt ram x f status d next j xs p := by
  refine ⟨l.input,?_⟩
  cases l.result with
  | opening bad => exact .opening bad
  | online => exact (endAt rfl).elim
  | waiting more c eq idle => exact .waiting (Nat.lt_of_lt_of_le more ge) c eq idle
  | failed more c eq loss => exact .failed (Nat.lt_of_lt_of_le more ge) c eq loss
  | stopped more done => exact .stopped (Nat.lt_of_lt_of_le more ge) done

/-- Every larger in-range observation retains the entire chronological
prefix. No eventual progress assumption on the device is needed. -/
theorem Receipt.prefix (l : Receipt ram x f status d limit j xs p)
    (r : Receipt other y g status d next k ys q) (ge : limit ≤ next) (fits : 16*next < 2^64) :
    j ≤ k ∧ (∃ tail, ys = xs ++ tail) ∧ (p ≠ .online → j = k ∧ xs = ys ∧ p = q) := by
  by_cases more : p = .online
  · subst p
    obtain ⟨_,tail,_,larger,le⟩ := l.more next ge fits
    obtain ⟨rfl,rfl,rfl⟩ := larger.unique r
    exact ⟨le,⟨tail,rfl⟩,fun bad => (bad rfl).elim⟩
  · have eq := (l.final more ge).unique r
    exact ⟨Nat.le_of_eq eq.1,⟨[],eq.2.1.symm.trans (List.append_nil _).symm⟩,fun _ => eq⟩

#print axioms Receipt.unique
#print axioms Receipt.future
#print axioms Receipt.final
#print axioms Receipt.prefix
end FormLang.Architecture.ServiceResident.Raw
