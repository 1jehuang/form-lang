import Std

/-! Sequential ordinary RAM, with a fixed translation and permission environment
throughout one operation. No MMIO, atomicity against other agents, page-table
walks or hardware exception priority is implied. Bounds are exclusive. -/
namespace FormLang.Hardware.MemoryAccess

inductive Access | read | write deriving DecidableEq, Repr
inductive Region | ram | device deriving DecidableEq, Repr
structure Mapping where
  physical : Nat
  readable : Bool
  writable : Bool
  region : Region
  deriving Repr
structure Env where
  virtualLimit : Nat
  physicalLimit : Nat
  translate : Nat → Option Mapping

inductive Fault | virtualBounds | unmapped | permission | physicalBounds deriving DecidableEq, Repr
inductive Error | fault (kind : Fault) (address : Nat) | unsupportedDevice (address : Nat)
  deriving DecidableEq, Repr
abbrev Ram := Nat → UInt8

def check (e : Env) (k : Access) (a : Nat) : Except Error Nat := do
  if a ≥ e.virtualLimit then throw (.fault .virtualBounds a)
  let some m := e.translate a | throw (.fault .unmapped a)
  if !(match k with | .read => m.readable | .write => m.writable) then throw (.fault .permission a)
  if m.physical ≥ e.physicalLimit then throw (.fault .physicalBounds a)
  if m.region != .ram then throw (.unsupportedDevice a)
  return m.physical

/-- Check consecutive virtual bytes, never assuming consecutive physical bytes. -/
def resolve (e : Env) (k : Access) (a : Nat) : Nat → Except Error (List Nat)
  | 0 => .ok []
  | n+1 => do return (← check e k a) :: (← resolve e k (a+1) n)

theorem resolve_ok_iff (e : Env) (k : Access) (a n : Nat) (ps : List Nat) :
    resolve e k a n = .ok ps ↔ ps.length = n ∧
      ∀ i (h : i < ps.length), check e k (a+i) = .ok ps[i] := by
  induction n generalizing a ps with
  | zero => cases ps <;> simp [resolve]
  | succ n ih =>
    cases ps with
    | nil => cases hc : check e k a <;> cases hr : resolve e k (a+1) n <;> simp [resolve, hc, hr, Bind.bind, Pure.pure, Except.bind, Except.pure]
    | cons p ps =>
      have step : resolve e k a (n+1) = .ok (p::ps) ↔ check e k a = .ok p ∧ resolve e k (a+1) n = .ok ps := by
        cases hc : check e k a <;> cases hr : resolve e k (a+1) n <;> simp [resolve, hc, hr, Bind.bind, Pure.pure, Except.bind, Except.pure]
      rw [step, ih]; simp only [List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨hp, hl, ht⟩; refine ⟨hl, ?_⟩; intro i hi
        cases i with
        | zero => simpa using hp
        | succ j => simpa [Nat.add_assoc, Nat.add_comm 1] using ht j (by omega)
      · rintro ⟨hl, ht⟩; exact ⟨by simpa using ht 0 (by omega), hl, fun j hj => by
          have h := ht (Nat.succ j) (by omega)
          change check e k (a+(j+1)) = .ok ps[j] at h
          simpa [Nat.add_assoc, Nat.add_comm 1] using h⟩

/-- First failing byte determines the error. -/
theorem first_failure (e : Env) (k : Access) (a offset tail : Nat) (err : Error)
    (before : ∀ i < offset, ∃ p, check e k (a+i) = .ok p)
    (bad : check e k (a+offset) = .error err) :
    resolve e k a (offset+1+tail) = .error err := by
  induction offset generalizing a with
  | zero => simp at bad; simp [resolve, Nat.add_comm 1 tail, bad, Bind.bind, Except.bind]
  | succ i ih =>
    obtain ⟨p, hp⟩ := before 0 (by omega); simp at hp
    have h := ih (a+1) (fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1] using before (j+1) (by omega)) (by simpa [Nat.add_assoc, Nat.add_comm 1] using bad)
    rw [show i+1+1+tail = (i+1+tail)+1 by omega]; simp [resolve, hp, h, Bind.bind, Except.bind]

def decode (mem : Ram) : List Nat → Nat
  | [] => 0
  | p::ps => (mem p).toNat + 256 * decode mem ps

def encode (mem : Ram) (v : Nat) : List Nat → Ram
  | [] => mem
  | p::ps => encode (fun q => if q = p then UInt8.ofNat v else mem q) (v/256) ps

def load (e : Env) (mem : Ram) (a n : Nat) : Except Error Nat := do
  return decode mem (← resolve e .read a n)

def store (e : Env) (mem : Ram) (a n v : Nat) : Except Error Ram := do
  return encode mem v (← resolve e .write a n)

theorem encode_frame (ps : List Nat) (mem : Ram) (v q : Nat) (outside : q ∉ ps) :
    encode mem v ps q = mem q := by
  induction ps generalizing mem v with
  | nil => rfl
  | cons p ps ih => simp at outside; simp [encode, ih _ _ outside.2, outside.1]

/-- On nonaliasing translations, every stored byte has the specified value. -/
theorem encode_byte (ps : List Nat) (unique : ps.Nodup) (mem : Ram) (v i : Nat) (hi : i < ps.length) :
    encode mem v ps ps[i] = UInt8.ofNat (v / 256^i) := by
  induction ps generalizing mem v i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero => simp [encode, encode_frame _ _ _ _ (List.nodup_cons.mp unique).1]
    | succ i => simpa [encode, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm] using ih (List.nodup_cons.mp unique).2 (fun q => if q = p then UInt8.ofNat v else mem q) (v/256) i (by simpa using hi)

end FormLang.Hardware.MemoryAccess
