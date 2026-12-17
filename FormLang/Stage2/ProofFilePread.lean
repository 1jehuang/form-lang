import FormLang.Stage2.ProofFileJournal

/-!
# A byte observation of pread at the mapped host window

`Copied` is a condition on physical RAM at the syscall and its return, not
a claim that the OS performed the transfer. Only virtual addresses advance
consecutively. Even bytes of the same word may be scattered in physical RAM.
-/
namespace FormLang.Stage2.HostedFile.Journal
open Artifact (Bytes)
open Hardware.MemoryAccess (Ram check decode resolve_ok_iff)
open HostPort (Window Mapped view fullLength fullRead fullWrite)
open LinuxExec (State)
open LinuxPack (digit wire)
open LinuxSeed (hostWords)
open SimdGuest.Host (lower)

/-- Offset `i` is in bytes, while `base` is a host word index. The fallback
is unreachable for a mapped buffer, as shown by `physicalByte_checked`. -/
def physicalByte (w : Window) (ram : Ram) (base i : Nat) : UInt8 :=
  let ps := w.ps (lower (base + i/8))
  if h : i%8 < ps.length then ram ps[i%8] else 0

/-- The returned prefix and the untouched suffix, through the entire last
comparison word. For aligned sizes that word is wholly outside the request. -/
def Copied (w : Window) (input reply : State) (size : Nat) (bs : Bytes) : Prop :=
  ∀ i < (size/8 + 1)*8, physicalByte w reply.mem 12000000 i =
    if h : i < bs.length then bs[i] else physicalByte w input.mem 12000000 i

variable {w : Window} {ram : Ram} {m : Mem} {base n i : Nat}

/-- The same physical byte is checked for reads and writes at the literal
virtual address `lower base + i`, independently of RAM contents. -/
theorem physicalByte_checked (w : Window) (bound : base + i/8 < hostWords) :
    ∃ p, check w.env .read (lower base + i) = .ok p ∧
      check w.env .write (lower base + i) = .ok p ∧
      ∀ ram, physicalByte w ram base i = ram p := by
  have lane : i%8 < (w.ps (lower (base + i/8))).length := by rw [fullLength w bound]; omega
  have addr : lower base + i = lower (base + i/8) + i%8 := by unfold lower; omega
  rw [addr]
  exact ⟨_, ((resolve_ok_iff ..).mp (fullRead w bound)).2 _ lane,
    ((resolve_ok_iff ..).mp (fullWrite w bound)).2 _ lane,
    fun _ => dite_eq_left lane⟩

private theorem decode_digit (ram : Ram) (ps : List Nat) (j : Nat) (hj : j < ps.length) :
    digit (decode ram ps) j = ram ps[j] := by
  induction ps generalizing j with
  | nil => simp at hj
  | cons p ps ih =>
    cases j with
    | zero => simp [digit, Isa.getB, decode]
    | succ j =>
      rw [digit, Isa.getB, decode, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (ram p).toNat_lt, Nat.zero_add]
      exact ih j (by simpa using hj)

private theorem wire_at (ws : List Nat) (j k : Nat) (hj : j < ws.length) (hk : k < 8) :
    (wire 8 ws)[8*j+k]? = some (digit ws[j] k) := by
  induction ws generalizing j with
  | nil => simp at hj
  | cons v vs ih =>
    rw [LinuxPack.wire_cons]
    cases j with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by simpa using hk)]
      exact LinuxPack.le_at _ _ _ hk
    | succ j =>
      rw [List.getElem?_append_right (by rw [LinuxPack.le_length]; omega), LinuxPack.le_length,
        show 8*(j+1)+k-8 = 8*j+k by omega]
      exact ih j (by simpa using hj)

private theorem octets_physical (mapped : Mapped w ram m) (bound : base + n ≤ hostWords)
    (hi : i < 8*n) : (octets m base n)[i]? = some (physicalByte w ram base i) := by
  have word : base + i/8 < hostWords := by omega
  have lane : i%8 < (w.ps (lower (base + i/8))).length := by rw [fullLength w word]; omega
  have at_i := wire_at (HostPath.cells m base n) (i/8) (i%8)
    (by rw [cells_length]; omega) (by omega)
  simp only [Nat.div_add_mod, HostPath.cells, List.getElem_map, List.getElem_range] at at_i
  rw [octets, HostPath.cells, at_i, ← mapped _ word]
  simp only [physicalByte, dite_eq_left lane]
  exact congrArg some (decode_digit ram _ _ lane)

/-- Byte projection of any actual buffer within the mapped host arena. -/
theorem physicalByte_eq_bytes (mapped : Mapped w ram m) (bound : base + (n+7)/8 ≤ hostWords) :
    ∀ i, (hi : i < n) → physicalByte w ram base i = (bytes m base n)[i]'(by rwa [bytes_length]) := by
  intro i hi
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, bytes, List.getElem?_take_of_lt hi]
  exact (octets_physical mapped bound (by omega)).symm

variable {input reply stored : State} {size : Nat} {bs : Bytes}

/-- The logical request buffer is present at the syscall, not only at the
earlier dispatch entry. No information about the reply is needed. -/
theorem AtSyscall.physical_bytes {e : HostPort.Event} (live : AtSyscall w e input reply stored)
    (bound : base + (n+7)/8 ≤ hostWords) :
    ∀ i, (hi : i < n) → physicalByte w input.mem base i =
      (bytes e.before base n)[i]'(by rwa [bytes_length]) :=
  physicalByte_eq_bytes (w := w) (ram := input.mem) live.ram bound

private theorem view_mapped (w : Window) (x : State) : Mapped w x.mem (view w x).mem :=
  fun _ _ => rfl

/-- The wire image of all words touched by this prefix. Even the high
bytes of the final partial word come from the actual syscall input. -/
private theorem Copied.prefix (h : Copied w input reply size bs)
    (len : bs.length ≤ size) (cap : size ≤ 8388608) :
    let n := (bs.length+7)/8
    octets (view w reply).mem 12000000 n =
      bs ++ (octets (view w input).mem 12000000 n).drop bs.length := by
  let n := (bs.length+7)/8
  have bound : 12000000 + n ≤ hostWords := by unfold n hostWords; omega
  apply List.ext_getElem (by
    rw [octets_length, List.length_append, List.length_drop, octets_length]
    omega)
  intro i hi _
  rw [octets_length] at hi
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem,
    octets_physical (view_mapped w reply) bound hi, h i (by omega)]
  by_cases copied : i < bs.length
  · rw [dite_eq_left copied, List.getElem?_append_left copied, List.getElem?_eq_getElem copied]
  · rw [dite_eq_right copied, List.getElem?_append_right (by omega), List.getElem?_drop,
      Nat.add_sub_of_le (by omega), octets_physical (view_mapped w input) bound hi]

private theorem Copied.untouched (h : Copied w input reply size bs)
    (cap : size ≤ 8388608) (hi : i ≤ size/8) (after : (bs.length+7)/8 ≤ i) :
    (view w reply).mem (12000000+i) = (view w input).mem (12000000+i) := by
  apply HostPort.word_eq (w := w)
  intro p hp
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hp
  have lane : j < 8 := by
    rwa [fullLength w (by unfold hostWords; omega)] at hj
  have same := h (8*i+j) (by omega)
  simp only [dite_eq_right (show ¬8*i+j < bs.length by omega), physicalByte,
    show (8*i+j)/8 = i by omega, show (8*i+j)%8 = j by omega, dite_eq_left hj] at same
  exact same

/-- Reconstruct the inclusive comparison span, including short or empty
transfers. No zero padding, successful status, or other OS effect is assumed. -/
theorem Copied.words (h : Copied w input reply size bs) (len : bs.length ≤ size)
    (cap : size ≤ 8388608) : ∀ i ≤ size/8,
    (view w reply).mem (12000000+i) = putBytes (view w input).mem 12000000 bs (12000000+i) := by
  intro i hi
  let n := (bs.length+7)/8
  by_cases written : i < n
  · have packed : HostPacking.pack 8 (HostPath.cells (view w reply).mem 12000000 n) =
        some (bs ++ (octets (view w input).mem 12000000 n).drop bs.length) := by
      refine HostPacking.pack_exact.mpr ⟨by decide, ?_, (h.prefix len cap).symm⟩
      intro v hv
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      have inside := List.mem_range.mp hj
      exact (view_mapped w reply).bounded (12000000+j) (by omega)
    have recover := HostPacking.unpack_pack packed
    rw [cells_length] at recover
    rw [putBytes, recover, place_get (by rwa [cells_length])]
    simp only [HostPath.cells, List.getElem_map, List.getElem_range]
  · rw [putBytes_frame (.inr (by omega))]
    exact h.untouched cap hi (Nat.le_of_not_lt written)

end FormLang.Stage2.HostedFile.Journal
