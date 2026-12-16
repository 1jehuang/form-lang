import FormLang.Architecture.ServiceResidentHelloReceipt
import FormLang.Architecture.ServiceResidentHelloDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open ServiceResident.Raw Sys.KResident
open Traffic (Walk Op)

private theorem splitWalk {st i j pass xs} {a b : List Op}
    (w : Walk st i (a ++ b) j pass xs) :
    (pass = false ∧ Walk st i a j false xs) ∨
    ∃ k zs, Walk st i a k true a ∧ Walk st k b j pass zs ∧ xs = a ++ zs := by
  induction a generalizing i xs with
  | nil => exact .inr ⟨i, xs, .done _, w, rfl⟩
  | cons op a ih =>
    rw [List.cons_append] at w
    cases w with
    | stop bad => exact .inl ⟨rfl, .stop bad⟩
    | move poll next =>
      rcases ih next with ⟨rfl, fail⟩ | ⟨k, zs, front, later, rfl⟩
      · exact .inl ⟨rfl, .move poll fail⟩
      · exact .inr ⟨k, zs, .move poll front, later, rfl⟩

private theorem beforeIdle {pre rest xs : List Op} {a tail}
    (fixed : Traffic.idles pre = 0) (eq : pre ++ rest = xs ++ .idle a :: tail) :
    ∃ zs, xs = pre ++ zs ∧ rest = zs ++ .idle a :: tail := by
  induction pre generalizing xs with
  | nil => exact ⟨xs, rfl, eq⟩
  | cons op pre ih =>
    cases xs with
    | nil =>
      obtain rfl := (List.cons.inj eq).1
      simp [Traffic.idles, Op.waits] at fixed
    | cons x xs =>
      obtain ⟨rfl, e⟩ := List.cons.inj eq
      rw [← List.singleton_append, Traffic.idles_append] at fixed
      obtain ⟨zs, rfl, endEq⟩ := ih (by omega) e
      exact ⟨zs, rfl, endEq⟩

private abbrev hello := Traffic.send Hello.bytes
private abbrev nonceOps (n : Nat) := Traffic.receive (putLE 8 n)

private theorem plan {limit ops t} (start : Start limit ops t) :
    ∃ n rest, n < 2^64 ∧ ops = hello ++ (nonceOps n ++ rest) ∧
      (n = 0 → rest = [] ∧ t = .rejected) := by
  cases start with
  | @bad n fit =>
    by_cases z : n = 0
    · subst n
      exact ⟨0, [], fit, by simp [greet, short, hello, Hello.bytes, nonceOps], fun _ => ⟨rfl,rfl⟩⟩
    · refine ⟨n, Traffic.receive (putLE 2 0), fit, ?_, fun h => (z h).elim⟩
      simp [greet, short, z, hello, Hello.bytes, nonceOps, Traffic.receive]
  | @good h ops tag ok _ =>
    refine ⟨h.nonce, ?_, ok.nonceFits, ?_, fun z => (ok.nonce z).elim⟩
    rotate_left
    simp only [Traffic.startup, Header.bytes, Traffic.receive, List.map_append, List.append_assoc]
    rfl

private theorem inputPrefix {d xs ys zs} (input : Follows d 0 xs)
    (eq : xs = hello ++ ys ++ zs) : Follows d 0 ys := by
  apply follows (tail := Traffic.stream false zs) (n := (Traffic.stream false xs).length)
  rw [← input, eq, Traffic.stream_append, Traffic.stream_append, Traffic.send_stream]
  rfl

/-- The nonce is planned. Only the bytes actually moved are constrained by the input. -/
theorem receipt {ram x f st d limit j xs tag i}
    (r : Receipt ram x f st d limit j xs tag)
    (sent : Traffic.Walk st 0 (Traffic.send Hello.bytes) i true (Traffic.send Hello.bytes)) :
    ∃ n k pass ys, n < 2^64 ∧ Traffic.Walk st i (Traffic.receive (putLE 8 n)) k pass ys ∧
      k ≤ j ∧ Follows d 0 ys ∧
      ((pass = true ∧ n ≠ 0 ∧ ∃ zs, xs = Traffic.send Hello.bytes ++ ys ++ zs) ∨
       ((pass = false ∨ n = 0) ∧ j = k ∧ xs = Traffic.send Hello.bytes ++ ys ∧ tag = .rejected)) := by
  obtain ⟨ops, t, start, seen⟩ := r.result.planned
  obtain ⟨n, rest, fit, rfl, zero⟩ := plan start
  have observed : ∃ suffix pass, Walk st 0 (hello ++ (nonceOps n ++ suffix)) j pass xs ∧
      (pass = false → tag = .rejected) ∧ (n = 0 → suffix = [] ∧ tag = .rejected) := by
    rcases seen with ⟨pass, w, endTag⟩ | ⟨_, w, _, a, tail, eq⟩
    · refine ⟨rest, pass, w, by rintro rfl; exact endTag, fun z => ⟨(zero z).1, ?_⟩⟩
      rw [endTag, (zero z).2]; cases pass <;> rfl
    · rw [← List.append_assoc] at eq
      obtain ⟨zs, e, last⟩ := beforeIdle (by simp [Traffic.idles_append, hello, nonceOps,
        Traffic.send_fixed, Traffic.receive_fixed]) eq
      rw [List.append_assoc] at e
      refine ⟨zs, true, e ▸ w, by simp, fun z => ?_⟩
      rw [(zero z).1] at last
      simp at last
  obtain ⟨suffix, pass, w, reject, zEnd⟩ := observed
  rcases splitWalk w with ⟨_, fail⟩ | ⟨u, moved, front, next, eq⟩
  · exact Bool.noConfusion (sent.unique fail).2.1
  obtain rfl := (sent.unique front).1
  rcases splitWalk next with ⟨rfl, fail⟩ | ⟨k, zs, recv, later, e⟩
  · exact ⟨n, j, false, moved, fit, fail, Nat.le_refl _,
      inputPrefix (zs := []) r.input (by simpa using eq),
      .inr ⟨.inl rfl, rfl, eq, reject rfl⟩⟩
  · rw [e, ← List.append_assoc] at eq
    obtain ⟨_,_,_,time,_⟩ := ServiceResident.Abort.cost later
    refine ⟨n, k, true, _, fit, recv, by omega, inputPrefix r.input eq, ?_⟩
    by_cases z : n = 0
    · obtain ⟨rfl, rejected⟩ := zEnd z
      cases later
      exact .inr ⟨.inr z, rfl, by simpa using eq, rejected⟩
    · exact .inl ⟨rfl, z, zs, eq⟩

#print axioms receipt
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
