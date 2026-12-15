import FormLang.Architecture.ServiceResidentRawClock
import FormLang.Architecture.ServiceResidentRawIrreparable
import FormLang.Architecture.ServiceResidentRawNonzero

/-! Relate both terminal tags to the actual transferred bytes. A poll can fail
after the last input byte. In that case parser success would NOT establish
shutdown success. Only completed malformed fields rule out every suffix. -/
namespace FormLang.Architecture.ServiceResident.Raw
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}
variable {raw wire bad : Bytes} {front ops : List Op} {d : Nat → UInt8} {pass : Bool}

variable {limit : Nat} {tag : Tag}

/-- A comparison rejection follows a successful walk. For an interruption,
even the failed operation itself is absent from xs. -/
def Refused (x : XSt) (status : Status) (j : Nat) (xs : List Op) : Prop :=
  (∃ w, Abort.Rejected x w) ∧
  ((∃ ops, ResidentPoll.Refusal status 0 ops j xs) ∨
    (Walk status 0 xs j true xs ∧ ∀ tail, oracle (Traffic.stream false xs ++ tail) = none))

theorem Result.refused (r : Result ram x f status limit j xs .rejected) : Refused x status j xs := by
  cases r with
  | opening bad =>
    cases bad with
    | interrupted _ m early => exact ⟨⟨_,early.result⟩,.inl ⟨_,ResidentPoll.refusal m.run⟩⟩
    | @malformed n pass fit run full _ _ reject =>
      refine ⟨⟨_,reject⟩,?_⟩
      cases pass
      · exact .inl ⟨_,ResidentPoll.refusal run⟩
      obtain rfl := full rfl
      refine .inr ⟨run,fun tail => ?_⟩
      simp only [greet,Traffic.stream_append,Traffic.send_stream,Traffic.receive_stream,
        Bool.false_eq_true,↓reduceIte,List.nil_append,oracle,noHeader fit]
      rfl
  | failed _ c _ loss =>
    obtain ⟨ops,cap,pass,_,m,reason⟩ := loss
    obtain ⟨ret,bad⟩ := reason.closed
    refine ⟨ret,?_⟩
    cases pass
    · exact .inl ⟨_,ResidentPoll.refusal (c.moved.append m.run)⟩
    obtain rfl := m.full rfl
    exact .inr ⟨c.moved.append m.run,irreparable c reason.nonzero (bad rfl)⟩

/-- Success means the receiver can reconstruct the whole chronological
session from the consumed prefix alone, with the same physical endpoint. -/
theorem Result.stopped_at (r : Result ram x f status limit j xs .stopped) :
    oracle (Traffic.stream false xs) = some (Traffic.stream true xs) ∧
    (∀ tail, tail ≠ [] → oracle (Traffic.stream false xs ++ tail) = none) ∧
    ∃ h bs es s rs y k, bs.length < limit ∧ xs = Traffic.schedule h bs ∧
      Execution ram x f (Traffic.stream false xs) (Traffic.stream true xs) h bs es s rs y k ∧
      Shutdown x y xs status j := by
  cases r with
  | @stopped h bs _ more done =>
    obtain ⟨_,_,es,s,rs,y,k,_,_,_,_,_,_,run,final,_⟩ := done.endState
    have parsed := oracle_iff.mpr ⟨_,_,_,_,run.wire⟩
    rw [run.traffic.rx,run.traffic.tx]
    exact ⟨parsed,fun _ => no_trailing parsed,_,_,es,s,rs,y,k,more,rfl,run,final⟩

theorem Result.idle (r : Result ram x f status limit j xs .waiting) :
    (∀ n, Traffic.Quiet status false j n) ∧
    (∀ a rest k pass ys, ¬ Walk status 0 (xs ++ .idle a :: rest) k pass ys) ∧
    ∃ h bs es s y k, bs.length < limit ∧
      ResidentPoll.Cursor ram x f h status bs es s y k j xs ∧ Vacant ram y := by
  cases r with
  | waiting more c _ quiet => exact ⟨quiet,fun _ _ => Abort.blocked c.moved quiet,_,_,_,_,_,_,more,c,c.clean⟩

#print axioms Result.refused
#print axioms Result.stopped_at
#print axioms Result.idle
end FormLang.Architecture.ServiceResident.Raw
