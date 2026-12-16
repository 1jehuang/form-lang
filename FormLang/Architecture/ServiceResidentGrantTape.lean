import FormLang.Architecture.ServiceResidentGrantHorizon
import FormLang.Architecture.ServiceResidentGrantNoFork
import FormLang.Architecture.ServiceResidentGrantPrefix

/-! Only bytes that could have been read need to agree with the
supervisor. A theoretical completion of the predictor tape is not a
supply assumption. The actual transcript may stop at any poll. -/
namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KServiceRecovery (Job price)

open ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op)

private theorem seen_cut {status ops p j xs q} (step : Raw.See status ops p j xs q) :
    ∃ tail, ops = xs ++ tail := by
  rcases step with ⟨pass, walk, tag⟩ | ⟨_,_,_,_,_,rfl⟩
  · clear tag
    generalize (0 : Nat) = start at walk
    induction walk with
    | done => exact ⟨[],rfl⟩
    | stop => exact ⟨_,rfl⟩
    | move _ _ ih => obtain ⟨_,rfl⟩ := ih; exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

/-- Compare only the shared part. In particular there is no premise that
the guest stayed within the offered length. -/
def Agrees (d : Nat → UInt8) (input : Bytes) (xs : List Op) : Prop :=
  ∀ k, k < input.length → k < (Traffic.stream false xs).length → input[k]? = some (d k)

private theorem extend {d input xs} (same : Agrees d input xs) :
    ∃ tape : Nat → UInt8, input = Raw.window tape 0 input.length ∧
      ∀ k, k < (Traffic.stream false xs).length → tape k = d k := by
  let tape := fun k => input[k]?.getD (d k)
  refine ⟨tape,?_,?_⟩
  · apply List.ext_getElem
    · rw [Raw.window_length]
    · intro k hk _
      simp [Raw.window,tape,List.getElem?_eq_getElem hk]
  · intro k hk
    by_cases small : k < input.length
    · simp [tape,same k small hk]
    · simp [tape,List.getElem?_eq_none (Nat.le_of_not_gt small)]

/-- All fully transferred operations, including TX and idle reads, are an
ordered prefix of the original schedule, regardless of failure or horizon. -/
theorem trace {input output h bs es u mem x f status d limit j xs tag}
    (s : Session input output h bs es u) (r : Raw.Receipt mem x f status d limit j xs tag)
    (same : Agrees d input xs) : ∃ tail, Traffic.schedule h bs = xs ++ tail := by
  obtain ⟨valid,offers⟩ := offers_iff.mpr ⟨_,_,_,_,s⟩
  obtain ⟨ops,_,endOps,plan,sch⟩ := horizon valid offers limit
  obtain ⟨tape,bytes,unchanged⟩ := extend same
  have cover : Raw.Follows tape 0 ops := by
    apply Raw.follows (n := input.length) (tail := Traffic.stream false endOps)
    rw [← bytes,← Traffic.stream_append,← sch,(Traffic.ordered s).rx]
  obtain ⟨_,_,actual,observed⟩ := r.result.planned
  obtain ⟨left,rfl⟩ := follows_prefix (actual.compare plan) cover (r.unread unchanged).input (seen_cut observed)
  exact ⟨left ++ endOps,sch.trans (List.append_assoc ..)⟩

theorem directions {input output h bs es u xs} (s : Session input output h bs es u)
    (cut : ∃ tail, Traffic.schedule h bs = xs ++ tail) :
    (∃ tail, input = Traffic.stream false xs ++ tail) ∧
    (∃ tail, output = Traffic.stream true xs ++ tail) := by
  obtain ⟨tail,eq⟩ := cut
  obtain ⟨rx,tx,_⟩ := Traffic.ordered s
  rw [eq, Traffic.stream_append] at rx tx
  exact ⟨⟨_,rx.symm⟩,⟨_,tx.symm⟩⟩

#print axioms trace
#print axioms directions
end FormLang.Architecture.ServiceResident.Grant
