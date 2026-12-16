import FormLang.Architecture.ServiceResidentNonceReceipt
import FormLang.Architecture.ServiceResidentNonceInput

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open ServiceResident.Raw Traffic

def payload (h : Header) :=
  receive (putLE 2 h.enabled ++ h.accounts.flatMap (fun p => putAccount p.2)) ++
    (if h.enabled = 0 then [] else send ("READY".toUTF8.toList ++ putLE 8 h.nonce))

def good (h : Header) :=
  h.Valid ∨ (h.nonce ≠ 0 ∧ h.nonce < 2^64 ∧ h.enabled = 0 ∧ h.accounts = [])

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

private theorem observe {st t j xs tag} {pre tail : List Op}
    (fixed : idles pre = 0) (seen : See st (pre ++ tail) t j xs tag) :
    ∃ zs pass, Walk st 0 (pre ++ zs) j pass xs ∧ (pass = false → tag = .rejected) ∧
      (tail = [] → t = .rejected → zs = [] ∧ tag = .rejected) := by
  rcases seen with ⟨pass, w, endTag⟩ | ⟨_, w, _, a, rest, eq⟩
  · refine ⟨tail, pass, w, by rintro rfl; exact endTag, fun e et => ⟨e, ?_⟩⟩
    rw [endTag, et]; cases pass <;> rfl
  · obtain ⟨zs, e, last⟩ := beforeIdle fixed eq
    refine ⟨zs, true, e ▸ w, by simp, fun z => ?_⟩
    simp [z] at last

/-- Planned enrollment in the resident projection, even if polling stops early. -/
theorem route {ram x f st d limit j xs tag} (r : Receipt ram x f st d limit j xs tag) :
    ∃ n rest pass, n < 2^64 ∧ Walk st 0 (send Hello.bytes ++ (receive (putLE 8 n) ++ rest)) j pass xs ∧
      (pass = false → tag = .rejected) ∧ (n ≠ 0 → ∃ h zs, good h ∧ h.nonce = n ∧
        rest = payload h ++ zs ∧ (h.enabled = 0 → zs = [] ∧ tag = .rejected)) := by
  obtain ⟨ops, t, start, seen⟩ := r.result.planned
  cases start with
  | @bad n fit =>
    have fixed : idles (greet n) = 0 := by simp [greet, idles_append, send_fixed, receive_fixed]
    rw [← List.append_nil (greet n)] at seen
    obtain ⟨zs, pass, w, reject, last⟩ := observe fixed seen
    obtain ⟨rfl, endTag⟩ := last rfl rfl
    rw [List.append_nil] at w
    by_cases z : n = 0
    · subst n
      exact ⟨0, [], pass, fit, by simpa [greet, short, Hello.bytes] using w, reject, by simp⟩
    · refine ⟨n, receive (putLE 2 0), pass, fit, ?_, reject, fun _ =>
        ⟨⟨n, 0, []⟩, [], .inr ⟨z, fit, rfl, rfl⟩, rfl, by simp [payload], fun _ => ⟨rfl, endTag⟩⟩⟩
      simpa [greet, short, z, Hello.bytes, receive] using w
  | @good h ops t ok _ =>
    have fixed : idles (startup h) = 0 := by simp [startup, idles_append, send_fixed, receive_fixed]
    obtain ⟨zs, pass, w, reject, _⟩ := observe fixed seen
    refine ⟨h.nonce, payload h ++ zs, pass, ok.nonceFits, ?_, reject, fun _ =>
      ⟨h, zs, .inl ok, rfl, rfl, fun z => (ok.enabled z).elim⟩⟩
    simpa only [startup, Header.bytes, payload, ite_eq_right ok.enabled, Hello.bytes, receive,
      List.map_append, List.append_assoc] using w

#print axioms route
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
