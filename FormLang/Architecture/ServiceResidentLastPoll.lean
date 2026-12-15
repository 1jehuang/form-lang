import FormLang.Architecture.ServiceResidentTraffic
import FormLang.Architecture.ServiceResidentReturn

namespace FormLang.Architecture.ServiceResidentWitnessElf.Return
open Backend.X64 Sys.KResident
open ServicePilotLiveDecode (bytes)

/-- Project the final TX pointer and observed status, not reachability of this cut. -/
def sample (x : XSt) (status : UInt8) := (x.set 6 0x11b407).set 0 status.toNat

private theorem suffix {h st input output bs es u} (d : Dialogue h st input output bs es u) :
    ∃ pre, Traffic.rounds h st bs = pre ++ [.tx (UInt8.ofNat (u.count / 256^7))] := by
  induction d with
  | stop st =>
    have pack : putLE 8 st.count = putLE 7 st.count ++ [UInt8.ofNat (st.count / 256^7)] := by
      simp only [putLE, List.cons_append, List.nil_append, Nat.div_div_eq_div_mul]
      <;> rfl
    refine ⟨[.idle 0, .rx 0] ++ Traffic.send ("DONE".toUTF8.toList ++ putLE 7 st.count), ?_⟩
    simp [Traffic.rounds, Sys.KResident.done, pack, Traffic.send]
  | @turn st b _ _ _ _ _ _ _ ih =>
    obtain ⟨pre, eq⟩ := ih
    exact ⟨Traffic.turn h st b ++ pre, by rw [Traffic.rounds, eq, List.append_assoc]⟩

private theorem finalHit {s B D i j b} (pre : List Traffic.Op) (cap : B ≤ 1000000)
    (env : Traffic.Supply s B D i (pre ++ [.tx b]) j) :
    0 < j ∧ Traffic.Ready s true (j-1) ∧ ∃ k, Traffic.Walk s i pre k true pre ∧
      Traffic.Poll s k (.tx b) j true := by
  induction pre generalizing i with
  | nil =>
    cases env with
    | cons lt miss hit rest =>
      cases rest
      change _ < B at lt
      exact ⟨Nat.zero_lt_succ _, hit, _, .done _, Traffic.ready miss hit (fun _ => Nat.lt_of_lt_of_le lt cap)⟩
  | cons op ops ih =>
    cases env with
    | cons lt miss hit rest =>
      obtain ⟨pos, ok, k, walk, poll⟩ := ih rest
      refine ⟨pos, ok, k, .move (Traffic.ready miss hit ?_) walk, poll⟩
      intro fixed
      simp [Traffic.window, fixed] at lt
      exact Nat.lt_of_lt_of_le lt cap

theorem last_poll {input output h bs es u B s D j} {x : XSt}
    (wire : Sys.KResident.Session input output h bs es u) (cap : B ≤ 1000000)
    (supply : Traffic.Supply s B D 0 (Traffic.schedule h bs) j)
    (seq : x.m.mem 0x11b400 = u.count) :
    0 < j ∧ Ready (sample x (s (j-1))) ∧ ∃ pre,
      Traffic.schedule h bs = pre ++ [.tx (bytes x 0x11b407)] ∧
      ∃ k, Traffic.Walk s 0 pre k true pre ∧ Traffic.Poll s k (.tx (bytes x 0x11b407)) j true := by
  cases wire with
  | run _ d =>
    obtain ⟨pre, eq⟩ := suffix d
    have byte : bytes x 0x11b407 = UInt8.ofNat (u.count / 256^7) := by
      change UInt8.ofNat (x.m.mem 0x11b400 / 256^7 % 256) = _
      rw [seq]
      apply UInt8.toNat_inj.mp
      simp
    have split : Traffic.schedule h bs = (Traffic.startup h ++ pre) ++ [.tx (bytes x 0x11b407)] := by
      rw [Traffic.schedule, eq, byte, List.append_assoc]
    rw [split] at supply
    obtain ⟨pos, hit, cut⟩ := finalHit _ cap supply
    refine ⟨pos, ?_, _, split, cut⟩
    change s (j-1) &&& 0x1e = 0 ∧ s (j-1) &&& 0x20 ≠ 0 at hit
    rw [← UInt8.toNat_inj, Ne, ← UInt8.toNat_inj] at hit
    simpa [Ready, sample, UInt8.toNat_and] using hit

#print axioms last_poll
end FormLang.Architecture.ServiceResidentWitnessElf.Return
