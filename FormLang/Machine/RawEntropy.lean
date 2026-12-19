import FormLang.Machine.Proc

namespace FormLang.Machine.RawEntropy
open Proc

/- Specialized x86-64 blocks through entry to RET. Assume stable fetch, valid
flat RAM and stack, permitted I/O, no faults or interference. Observe RAX,
RAM and port events, not flags or scratch registers. No randomness or clock
accuracy assumption. The release text segment starts at VA 1 MiB, file 4096. -/
def code : Array UInt8 := #[
  0x48,0x85,0xf6,0x74,0x38,0x53,0xb8,1,0,0,0,0x0f,0xa2,0x5b,
  0xf7,0xc1,0,0,0,0x40,0x74,0x0d,
  0xb9,10,0,0,0,0x48,0x0f,0xc7,0xf0,0x72,5,0xe2,0xf8,0x31,0xc0,0xc3,
  0xb9,8,0,0,0,0x88,7,0x48,0xff,0xc7,0x48,0xff,0xce,0x74,8,
  0x48,0xc1,0xe8,8,0xe2,0xf0,0xeb,0xd9,0xb8,1,0,0,0,0xc3,
  0x89,0xf8,0xe6,0x70,0xe4,0x71,0xc3]

def accept (f : Array UInt8) (base : Nat) : Bool :=
  let off := base - 0xff000
  decide (0x100000 ≤ base) && f.extract off (off + 74) == code

theorem admitted {f base} (h : accept f base = true) :
    f.extract (base - 0xff000) (base - 0xff000 + 74) = code := by
  simp [accept] at h
  exact h.2

/-- Word number, attempt number (both zero based). None means CF clear. -/
abbrev CPU := Nat → Nat → Option Word

def retry (r : Nat → Option Word) (i : Nat) : Nat → Option Word
  | 0 => none
  | k+1 => match r i with
    | some x => some x
    | none => retry r (i+1) k

structure Result where
  ax : Word
  bytes : List UInt8

def emit (x : Word) : Nat → List UInt8
  | 0 => []
  | n+1 => x.toUInt8 :: emit (x >>> 8) n

/-- RSI as a natural. Collapse each eight-iteration AL store loop, stopping
immediately on DEC RSI reaching zero. A failed series preserves prior stores. -/
def fill (cpu : CPU) (j : Nat) : Nat → Result
  | 0 => ⟨1, []⟩
  | n+1 => match retry (cpu j) 0 10 with
    | none => ⟨0, []⟩
    | some x =>
      let rest := fill cpu (j+1) (n-7)
      ⟨rest.ax, emit x (min 8 (n+1)) ++ rest.bytes⟩
termination_by n => n

def stores (m : RAM) (d : Word) : List UInt8 → RAM
  | [] => m
  | b::bs => stores (fun a => if a = d then b else m a) (d+1) bs

/-- PUSH RBX before CPUID. POP restores RBX but leaves the saved bytes. -/
def saved (m : RAM) (sp bx len : Word) :=
  if len = 0 then m else writeLE m (sp-8) bx 8

def getEntropy (leaf1ECX : UInt32) (cpu : CPU) (len : Word) : Result :=
  if len = 0 then ⟨1, []⟩ else if leaf1ECX &&& 0x40000000 = 0 then ⟨0, []⟩
  else fill cpu 0 len.toNat

def memory (m : RAM) (sp bx d len : Word) (ecx : UInt32) (cpu : CPU) :=
  stores (saved m sp bx len) d (getEntropy ecx cpu len).bytes

structure RTC (State : Type) where
  outPort : State → UInt16 → UInt8 → State
  inPort : State → UInt16 → UInt8 × State

def wallRead {S} (io : RTC S) (s : S) (di : Word) : Word × S :=
  let ax := di.toUInt32.toUInt64
  let p := io.inPort (io.outPort s 0x70 ax.toUInt8) 0x71
  ((ax &&& 0xffffff00) ||| p.1.toUInt64, p.2)

theorem bounded {r : Nat → Option Word} {x : Word} (k i : Nat)
    (h : retry r i k = some x) : ∃ a, i ≤ a ∧ a < i+k ∧ r a = some x := by
  induction k generalizing i with
  | zero => simp [retry] at h
  | succ k ih =>
    rw [retry] at h
    split at h
    · exact ⟨i, Nat.le_refl _, by omega, by simp_all⟩
    · obtain ⟨a,l,u,e⟩ := ih _ h
      exact ⟨a, by omega, by omega, e⟩

theorem emit_length (n : Nat) (x : Word) : (emit x n).length = n := by
  induction n generalizing x <;> simp_all [emit]

theorem shape (cpu : CPU) (n j : Nat) :
    ((fill cpu j n).ax = 1 ∧ (fill cpu j n).bytes.length = n) ∨
    ((fill cpu j n).ax = 0 ∧ (fill cpu j n).bytes.length < n) := by
  induction n using Nat.strongRecOn generalizing j with
  | ind n ih =>
    cases n with
    | zero => simp [fill]
    | succ n =>
      rw [fill]
      split
      · simp
      · simp only [List.length_append, emit_length]
        rcases ih (n-7) (by omega) (j+1) with ⟨a,b⟩|⟨a,b⟩
        · exact .inl ⟨a, by omega⟩
        · exact .inr ⟨a, by omega⟩

theorem contract (ecx : UInt32) (cpu : CPU) (len : Word) :
    let r := getEntropy ecx cpu len
    (r.ax = 1 ∧ r.bytes.length = len.toNat) ∨
    (r.ax = 0 ∧ r.bytes.length < len.toNat) := by
  dsimp [getEntropy]
  split
  · subst len; simp
  · split
    · right
      refine ⟨rfl, Nat.pos_of_ne_zero ?_⟩
      intro h
      have z : len = 0 := UInt64.toNat_inj.mp h
      contradiction
    · exact shape cpu _ _

theorem exact_length {ecx cpu len} (ok : (getEntropy ecx cpu len).ax = 1) :
    (getEntropy ecx cpu len).bytes.length = len.toNat := by
  rcases contract ecx cpu len with h|h
  · exact h.2
  · simp [ok] at h

theorem required (cpu : CPU) (n j k : Nat) (need : 8*k < n)
    (ok : (fill cpu j n).ax = 1) : ∃ a < 10, ∃ x, cpu (j+k) a = some x := by
  induction k generalizing n j with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [fill] at ok
      split at ok
      · contradiction
      · rename_i x h
        obtain ⟨a,_,u,e⟩ := bounded 10 0 h
        exact ⟨a,u,x,e⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [fill] at ok
      split at ok
      · contradiction
      · simpa [Nat.add_assoc, Nat.add_comm 1] using ih (n-7) (j+1) (by omega) ok

theorem no_fallback {ecx cpu len k} (need : 8*k < UInt64.toNat len)
    (bad : ∀ a < 10, cpu k a = none) (ok : (getEntropy ecx cpu len).ax = 1) : False := by
  unfold getEntropy at ok
  split at ok
  · subst len; simp at need
  · split at ok
    · contradiction
    · obtain ⟨a,u,x,e⟩ := required cpu _ 0 k need ok
      simp [bad a u] at e

theorem frame (bs : List UInt8) (m : RAM) (d a : Word)
    (out : ∀ i < bs.length, a ≠ d + UInt64.ofNat i) : stores m d bs a = m a := by
  induction bs generalizing m d with
  | nil => rfl
  | cons b bs ih =>
    rw [stores, ih]
    · simpa using (show (if a = d then b else m a) = m a from ite_eq_right (by simpa using out 0 (by simp)))
    · intro i hi
      simpa [UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm 1] using out (i+1) (by simpa)

theorem prefix_frame (m : RAM) (sp bx d len a : Word) (ecx : UInt32) (cpu : CPU)
    (out : ∀ i < (getEntropy ecx cpu len).bytes.length, a ≠ d + UInt64.ofNat i) :
    memory m sp bx d len ecx cpu a = saved m sp bx len a := frame _ _ _ _ out

theorem extraction {S} (io : RTC S) (s : S) (di : Word) :
    (wallRead io s di).1.toUInt8 = (io.inPort (io.outPort s 0x70 di.toUInt8) 0x71).1 := by
  have e : di.toUInt32.toUInt64.toUInt8 = di.toUInt8 := by apply UInt8.toNat_inj.mp; simp <;> omega
  dsimp only [wallRead]
  rw [e]
  generalize (io.inPort (io.outPort s 0x70 di.toUInt8) 0x71).1 = b
  apply UInt8.toNat_inj.mp; simp <;> omega

end FormLang.Machine.RawEntropy
