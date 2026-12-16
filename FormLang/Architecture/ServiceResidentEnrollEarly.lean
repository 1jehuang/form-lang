import FormLang.Architecture.ServiceResidentEnrollOutcome

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

theorem greeting_fail {x p st d j xs tag u} (e : Hello.Evidence x p st j false xs u)
    (bad : tag = ServiceResident.Raw.Tag.rejected) (empty : Traffic.stream false xs = [])
    (time : ∀ ie, Nonce.Timeline x ie st d (Hello.price st j false xs.length)
      (.prior (Hello.terminal x p u false))) : ∃ n t, Failure x st d j xs tag n t := by
  obtain ⟨_,_,hi,caller,wipe⟩ := e.failure rfl
  rw [(e.endAt.rejected rfl).1] at wipe
  refine ⟨_, .prior (.prior (Hello.terminal x p u false)), bad,
    Nat.le_trans hi (by decide), e.endAt.count, ?_, e.writes, ?_,
    Hello.returned x p u, rfl, caller, wipe⟩
  · rw [empty]; rfl
  · intro ie
    exact timeline (prior_run (time ie).actual) (time ie).done

private theorem moved_prefix {st i ops k ok ys} (w : Traffic.Walk st i ops k ok ys) :
    ∃ tail, ops = ys ++ tail := by
  induction w with
  | done => exact ⟨[],rfl⟩
  | stop => exact ⟨_,rfl⟩
  | move _ _ ih =>
    obtain ⟨tail,rfl⟩ := ih
    exact ⟨tail,rfl⟩

theorem nonce_fail {x p st d j xs tag i k n ok ys u r}
    (a : Nonce.Report x p st d j xs tag i k n ok ys u r) (bad : ok=false ∨ n=0) :
    ∃ n t, Failure x st d j xs tag n t := by
  obtain ⟨rfl,rfl,refused,_,hi,out⟩ := a.reject bad
  obtain ⟨tail,eq⟩ := moved_prefix a.walk
  have tx := Traffic.receive_stream true (putLE 8 n)
  rw [eq, Traffic.stream_append] at tx
  have silent : Traffic.stream true ys = [] := (List.append_eq_nil_iff.mp tx).1
  have len := Traffic.length ys
  rw [silent, List.length_nil, Nat.add_zero] at len
  have pc := (a.read.back bad).1
  refine ⟨_, .prior (Nonce.terminal x p r), refused, Nat.le_trans hi (by decide),
    ?_, ?_, ?_, ?_, Nonce.returned x p r, ?_, out.caller, out.scrub⟩
  · rw [Nonce.terminal, ite_eq_left pc]
    exact a.read.count.1
  · rw [Nonce.terminal, ite_eq_left pc, Traffic.stream_append, Traffic.send_stream]
    exact a.read.count.2.1.trans len
  · rw [Nonce.terminal, ite_eq_left pc, Traffic.stream_append, Traffic.send_stream, silent,
      List.append_nil]
    exact a.read.count.2.2
  · intro ie
    have h := prior_run (a.all ie).actual
    rw [Nonce.terminal, ite_eq_left pc] at h
    refine timeline ?_ (a.all ie).done
    rw [Nonce.terminal, ite_eq_left pc]
    exact h
  · rw [Nonce.terminal, ite_eq_left pc]; rfl

#print axioms greeting_fail
#print axioms nonce_fail

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
