import FormLang.Sys.KServiceFraming

/-!
# Packet accesses in the offline mailbox pilot

Index model of `dispatch` in `scripts/proof-witness/native/mailbox.c`, with
`data[268]` (bytes) and `arena[256]` (uint64_t words) from `mailbox.h`.
Assume a valid device/channel and stable private storage. `n` is the slot
length, `len` the inner little-endian length. We model branch outcomes, not
C execution, pointer validity, compiler output or accesses inside the external
invoke/reset calls. Footprints ignore order and repeated reads (notably p[8]).
-/
namespace FormLang.Sys.KServicePacketAccess
open KService KServiceFraming

structure Path where
  packet : Bool
  n : Nat
  len : Nat
  flag : UInt8
  epochOK : Bool  -- nonterminal and matches the account
  fuel : Nat

namespace Path
variable (p : Path)

def outer : Prop := p.packet = true ∧ 12 ≤ p.n ∧ p.n ≤ 268

def parsed : Prop := p.outer ∧ p.len = p.n - 12 ∧ p.flag ≤ 1

/-- Reaches the copy loop, even if it runs zero iterations or invocation fails. -/
def stages : Prop := p.parsed ∧ p.epochOK = true ∧ p.flag = 0 ∧ p.len ≤ p.fuel

/-- Header footprint including the short circuit before the first flag read.
The epoch loop reads k = 0,...,7. Input byte 9 is used only for invocation. -/
def headerRead (j : Nat) : Prop :=
  (p.outer ∧ (j = 10 ∨ j = 11)) ∨
  (p.outer ∧ p.len = p.n - 12 ∧ j = 8) ∨
  (p.parsed ∧ j < 8) ∨ (p.stages ∧ j = 9)

/-- Source byte j and destination word k of the same copy iteration. -/
def copy (j k : Nat) : Prop := p.stages ∧ k < p.len ∧ j = 12 + k

def reads (j : Nat) : Prop := p.headerRead j ∨ ∃ k, p.copy j k

def writes (k : Nat) : Prop := ∃ j, p.copy j k

/-- The post-reset check includes the first nonzero word, if any. -/
def scans (arena : Nat → UInt64) (k : Nat) : Prop :=
  p.stages ∧ k < 256 ∧ ∀ i < k, arena i = 0

theorem parsed_length (h : p.parsed) : p.n = 12 + p.len ∧ p.len ≤ 256 := by
  obtain ⟨⟨_, _, _⟩, _, _⟩ := h
  omega

theorem header_bounds {j} (h : p.headerRead j) : j < 12 ∧ j < p.n ∧ p.n ≤ 268 := by
  unfold headerRead stages parsed outer at h
  omega

theorem copy_exact (j k : Nat) : p.copy j k ↔ p.stages ∧ j = 12 + k ∧ j < p.n := by
  unfold copy
  by_cases h : p.stages
  · simp only [h, true_and]
    have := p.parsed_length h.1
    omega
  · simp [h]

theorem writes_exact (k : Nat) : p.writes k ↔ p.stages ∧ k < p.len := by
  simp [writes, copy]

theorem writes_bound {k} (h : p.writes k) : k < 256 := by
  obtain ⟨hs, hk⟩ := (p.writes_exact k).mp h
  exact Nat.lt_of_lt_of_le hk (p.parsed_length hs.1).2

theorem reads_bound {j} (h : p.reads j) : j < p.n ∧ p.n ≤ 268 := by
  rcases h with hh | ⟨k, hk⟩
  · exact (p.header_bounds hh).2
  · obtain ⟨hs, _, hj⟩ := (p.copy_exact j k).mp hk
    exact ⟨hj, hs.1.1.2.2⟩

/-- Not just a capacity bound: on this path every declared byte is read. -/
theorem reads_exact (h : p.stages) (j : Nat) : p.reads j ↔ j < p.n := by
  refine ⟨fun hr => (p.reads_bound hr).1, fun hj => ?_⟩
  by_cases small : j < 12
  · left
    simp only [headerRead, h, h.1, h.1.1, h.1.2.1, true_and]
    omega
  · exact Or.inr ⟨j - 12, (p.copy_exact ..).mpr ⟨h, by omega, hj⟩⟩

theorem zero_copy (h : p.len = 0) (j k : Nat) :
    ¬p.writes k ∧ (p.reads j ↔ p.headerRead j) := by
  simp [writes_exact, reads, copy, h]

theorem no_stage (h : ¬p.stages) (j k : Nat) (arena : Nat → UInt64) :
    ¬p.writes k ∧ ¬p.scans arena k ∧ (p.reads j ↔ p.headerRead j) := by
  simp [writes_exact, reads, copy, scans, h]

theorem invalid_outer (h : ¬p.outer) (j : Nat) : ¬p.reads j := by
  simp [reads, headerRead, copy, stages, parsed, h]

theorem mismatch (h : p.outer) (bad : p.len ≠ p.n - 12) (j : Nat) :
    p.reads j ↔ j = 10 ∨ j = 11 := by
  simp [reads, headerRead, copy, stages, parsed, h, bad]

theorem invalid_flag (h : p.outer) (eq : p.len = p.n - 12) (bad : 1 < p.flag) (j : Nat) :
    p.reads j ↔ (j = 10 ∨ j = 11) ∨ j = 8 := by
  have notValid : ¬p.flag ≤ 1 := fun hle => Nat.not_le.mpr bad hle
  simp [reads, headerRead, copy, stages, parsed, h, eq, notValid]

/-- Epoch rejection, cancellation and insufficient fuel all skip byte 9. -/
theorem parsed_no_stage (h : p.parsed) (stop : ¬p.stages) (j : Nat) :
    p.reads j ↔ j < 12 ∧ j ≠ 9 := by
  simp [reads, headerRead, copy, h, h.1, h.2.1, stop]
  omega

theorem scans_bound {arena k} (h : p.scans arena k) : k < 256 := h.2.1

theorem clean_scan (h : p.stages) {arena : Nat → UInt64} (clean : ∀ k < 256, arena k = 0)
    (k : Nat) : p.scans arena k ↔ k < 256 := by
  exact ⟨fun hs => hs.2.1, fun hk => ⟨h, hk, fun i hi => clean i (Nat.lt_trans hi hk)⟩⟩

end Path

/-- The actual bytes at offsets 10 and 11 of a decoded packet give the
copy count. Optional indexing keeps the statement independent of padding. -/
theorem decoded_length {owner bytes q} (ok : Wire.decode owner bytes = some q) :
    bytes.length = 12 + q.code.length ∧ bytes.length ≤ 268 ∧
    ∃ lo hi, bytes[10]? = some lo ∧ bytes[11]? = some hi ∧ size lo hi = q.code.length := by
  have bound := Wire.packet_bound ok
  obtain ⟨_, ⟨_, hc⟩, rfl⟩ := Wire.decode_iff.mp ok
  refine ⟨?_, bound, UInt8.ofNat q.code.length, UInt8.ofNat (q.code.length / 256),
    rfl, rfl, ?_⟩
  · change q.code.length + 12 = _
    exact Nat.add_comm ..
  · simp only [size, UInt8.toNat_ofNat']
    omega

/-- Instantiate the model with the slot length and the three bytes dispatch
uses to validate the header. Neither epoch acceptance nor fuel is assumed. -/
theorem decoded_path {owner bytes q} (ok : Wire.decode owner bytes = some q)
    {flag lo hi : UInt8} (hf : bytes[8]? = some flag) (hl : bytes[10]? = some lo)
    (hh : bytes[11]? = some hi) (epochOK : Bool) (fuel : Nat) :
    let p : Path := ⟨true, bytes.length, size lo hi, flag, epochOK, fuel⟩
    p.parsed ∧ p.len = q.code.length ∧
      ∀ k, p.writes k ↔ p.stages ∧ k < q.code.length := by
  obtain ⟨len, bound, l, h, el, eh, count⟩ := decoded_length ok
  rw [hl] at el
  rw [hh] at eh
  cases el
  cases eh
  have valid : flag ≤ 1 := by
    obtain ⟨_, _, rfl⟩ := Wire.decode_iff.mp ok
    change some (if q.cancel then (1 : UInt8) else 0) = some flag at hf
    rw [← Option.some.inj hf]
    cases q.cancel <;> decide
  dsimp only [Path.parsed, Path.outer]
  refine ⟨⟨⟨rfl, by omega, bound⟩, by omega, valid⟩, count, fun k => ?_⟩
  rw [Path.writes_exact]
  dsimp only
  rw [count]

end FormLang.Sys.KServicePacketAccess
