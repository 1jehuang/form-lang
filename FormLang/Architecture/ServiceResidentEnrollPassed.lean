import FormLang.Architecture.ServiceResidentEnrollOutcome

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

/-- Successful enrollment up to the first batch fetch in the fixed 64-bit projection. -/
theorem passed {ram x p st d u r h i b j k v} (valid : Header.Valid h)
    (read : Nonce.Result (Prime.arrive x p) u st d i b true 8 h.nonce r)
    (low : 15 ≤ b) (high : b ≤ 15000000)
    (prior : ∀ ie, Nonce.Timeline x ie st d (1512 + 8*b) (.intake p r))
    (walk : Traffic.Walk st b (payload h) j true (payload h))
    (src : ServiceResident.Raw.Follows d 8 (payload h))
    (a : Result ram x p st d r h j true (payload h) k v) : Started ram x st d h v := by
  have installed := (a.success rfl valid.enabled).2.2.2
  have first := read.taken.symm
  rw [List.take_of_length_le (Nat.le_of_eq (putLE_length 8 h.nonce))] at first
  obtain ⟨rx, tx⟩ := exact_stream valid
  have g : good h := Or.inl valid
  obtain ⟨cost, cap⟩ := (a.charged (by rw [read.count.1]; exact high) g
    (by rw [read.count.1]; exact walk)).1 rfl valid.enabled
  rw [read.count.1] at cost cap
  have time : price v.reads h = 1512 + 8*b + k := by rw [price, a.count.1, cost]
  refine ⟨valid, installed, heard valid first src, ?_, ?_, ?_, time ▸ cap, ?_⟩
  · rw [a.count.2.1, rx, Traffic.header_length, ← Nat.add_assoc]
  · rw [a.count.2.2, tx]
  · have polls := (bounds g walk).1
    rw [(payload_size g).1, ite_eq_right valid.enabled] at polls
    rw [price, a.count.1]
    omega
  · intro ie
    rw [time]
    exact accepted (continued (prior ie) (read.next rfl valid.nonce).1 a.path) installed.pc

#print axioms passed

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
