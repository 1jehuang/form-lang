import FormLang.Backend.X64UserCopySafety
import FormLang.Hardware.PagedRam

/-! The user word view checks each virtual byte against the same frozen walk
state. Physical addresses need not be consecutive or distinct. -/
namespace FormLang.Backend.X64.UserLink
open Hardware Hardware.MemoryAccess

def snapshot (s : X86.MSt) (limit : Nat) (ram : Ram) : View :=
  fun a => (load (PagedRam.env s limit) ram a 8).toOption

variable {s : X86.MSt} {limit a v : Nat} {ram : Ram}

private theorem decode_bound (ram : Ram) (ps : List Nat) :
    MemoryAccess.decode ram ps < 256^ps.length := by
  induction ps with
  | nil => exact Nat.zero_lt_succ 0
  | cons p ps ih =>
    rw [MemoryAccess.decode, List.length_cons, Nat.pow_succ']
    have := (ram p).toNat_lt
    omega

private theorem snapshot_resolved :
    snapshot s limit ram a = some v ↔ ∃ ps : List Nat,
      resolve (PagedRam.env s limit) .read a 8 = .ok ps ∧
      MemoryAccess.decode ram ps = v ∧ v < W64 := by
  rw [snapshot, load]
  constructor
  · intro h
    cases hr : resolve (PagedRam.env s limit) .read a 8 with
    | error err => rw [hr] at h; cases h
    | ok ps =>
      rw [hr] at h
      have value : MemoryAccess.decode ram ps = v := Option.some.inj h
      have bound := decode_bound ram ps
      rw [((resolve_ok_iff ..).mp hr).1, value] at bound
      exact ⟨ps, rfl, value, bound⟩
  · rintro ⟨ps, hr, rfl, _⟩
    rw [hr]
    rfl

/-- A word is present exactly when all eight byte reads succeed and their
little-endian decoding gives that word. -/
theorem snapshot_some_iff :
    snapshot s limit ram a = some v ↔ ∃ ps : List Nat, ps.length = 8 ∧
      (∀ i (hi : i < ps.length), check (PagedRam.env s limit) .read (a+i) = .ok ps[i]) ∧
      MemoryAccess.decode ram ps = v ∧ v < W64 := by
  simp only [snapshot_resolved, resolve_ok_iff, and_assoc]

/-- On misses each translation starts from the original state, not the state
returned by the previous byte's translation. -/
theorem snapshot_some_iff_xlate (low : ∀ i < 8, a+i < X86.KBASE)
    (miss : ∀ i < 8, X86.hitOk s (a+i) false = false) :
    snapshot s limit ram a = some v ↔ ∃ ps : List Nat, ps.length = 8 ∧
      (∀ i (hi : i < ps.length), (X86.xlate s (a+i) false).1 = some ps[i] ∧ ps[i] < limit) ∧
      MemoryAccess.decode ram ps = v ∧ v < W64 := by
  simp only [snapshot_resolved, PagedRam.resolve_ok_iff_xlate s limit a 8 .read _ low miss,
    PagedRam.writing, and_assoc]

private theorem first_of_error {e : MemoryAccess.Env} {n : Nat} {err : MemoryAccess.Error}
    (failed : resolve e .read a n = .error err) :
    ∃ i < n, (∀ j < i, ∃ p, check e .read (a+j) = .ok p) ∧
      check e .read (a+i) = .error err := by
  induction n generalizing a with
  | zero => cases failed
  | succ n ih =>
    rw [resolve] at failed
    cases hc : check e .read a with
    | error err' =>
      rw [hc] at failed
      cases failed
      exact ⟨0, Nat.zero_lt_succ _, by simp, hc⟩
    | ok p =>
      rw [hc] at failed
      cases ht : resolve e .read (a+1) n with
      | ok ps => rw [ht] at failed; cases failed
      | error err' =>
        rw [ht] at failed
        cases failed
        obtain ⟨i, hi, before, bad⟩ := ih ht
        refine ⟨i+1, Nat.succ_lt_succ hi, ?_, ?_⟩
        · intro j hj
          cases j with
          | zero => exact ⟨p, hc⟩
          | succ j =>
            simpa [Nat.add_assoc, Nat.add_comm 1] using before j (Nat.lt_of_succ_lt_succ hj)
        · simpa [Nat.add_assoc, Nat.add_comm 1] using bad

/-- A missing word has a first failing byte. No checks after this byte are required. -/
theorem snapshot_none_iff :
    snapshot s limit ram a = none ↔ ∃ i < 8, ∃ err,
      (∀ j < i, ∃ p, check (PagedRam.env s limit) .read (a+j) = .ok p) ∧
      check (PagedRam.env s limit) .read (a+i) = .error err := by
  rw [snapshot, load]
  constructor
  · intro h
    cases hr : resolve (PagedRam.env s limit) .read a 8 with
    | ok ps => rw [hr] at h; cases h
    | error err =>
      obtain ⟨i, hi, before, bad⟩ := first_of_error hr
      exact ⟨i, hi, err, before, bad⟩
  · rintro ⟨i, hi, err, before, bad⟩
    have hr := first_failure _ _ _ i (8-(i+1)) err before bad
    rw [show i+1+(8-(i+1)) = 8 by omega] at hr
    rw [hr]
    rfl

end FormLang.Backend.X64.UserLink
