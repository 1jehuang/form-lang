import FormLang.Sys.KBootPages
import FormLang.Backend.X64Proof

/-! Pilot terminal wipe. Project successful forward REP STOSQ and REPE
SCASQ to byte ranges under ordinary identity-mapped RAM, uninterrupted
execution and no concurrent writes. No claim about reset, CPU residues,
faults in the wipe, physical persistence, or delivery of the exit port. -/
namespace FormLang.Architecture.ServicePilotWipe
open Sys.KBootPages (le)

def bytes : ByteArray := ⟨#[
  0xfa,0xfc,0x31,0xc0,0xbf,0,0x70,0x10,0,0xb9,0,0x0c,0,0,0xf3,0x48,
  0xab,0xbf,0,0x10,0x11,0,0xb9,0xc0,0x16,0,0,0xf3,0x48,0xab,0xbf,0,
  0x70,0x10,0,0xb9,0,0x0c,0,0,0xf3,0x48,0xaf,0x75,0x27,0xbf,0,0x10,
  0x11,0,0xb9,0xc0,0x16,0,0,0xf3,0x48,0xaf,0x75,0x18,0x85,0xdb,0x75,0x19,
  0xbc,0x20,0xb0,0x11,0,0xbe,0xd1,7,0x10,0,0xbb,0x11,0,0,0,0xe9,
  0xdf,0x35,0xfe,0xff,0xbb,0x12,0,0,0]⟩

def regBytes : List UInt8 := [0x48,0x89,0xd8,0x48,0xbc,0x20,0xb0,0x11,0,0,0,0,0,
  0x31,0xc9,0x31,0xd2,0x31,0xdb,0x31,0xed,0x31,0xf6,0x31,0xff,
  0x45,0x31,0xc0,0x45,0x31,0xc9,0x45,0x31,0xd2,0x45,0x31,0xdb,
  0x45,0x31,0xe4,0x45,0x31,0xed,0x45,0x31,0xf6,0x45,0x31,0xff]

def tailBytes : ByteArray := ⟨(regBytes ++ [0xe7,0xf4,0xfa,0xf4,0xeb,0xfd]).toArray⟩

def code (b : ByteArray) := b.extract 0x18000 0x18059

def check (b : ByteArray) :=
  b.extract 0x1629 0x1630 == (⟨#[0x31,0xdb,0xe9,0xd0,0xc9,1,0]⟩ : ByteArray) &&
  b.extract 0x1664 0x1669 == (⟨#[0xe9,0x97,0xc9,1,0]⟩ : ByteArray) &&
  b.extract 0x18059 0x18090 == tailBytes && code b == bytes

theorem linked {b : ByteArray} (ok : check b) :
    0x100630 + le (b.extract 0x1629 0x1630) 3 4 = 0x11d000 ∧
    0x100669 + le (b.extract 0x1664 0x1669) 1 4 = 0x11d000 ∧
    0x11d02d + le (code b) 44 1 = 0x11d054 ∧ 0x11d03c + le (code b) 59 1 = 0x11d054 ∧
    le (code b) 85 4 = 0x12 := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  rw [ok.1.1.1,ok.1.1.2,ok.2]; decide +kernel

def span (b : ByteArray) (i a : Nat) : Bool :=
  let base := le (code b) (i+1) 4
  decide (base ≤ a ∧ a < base + 8*le (code b) (i+6) 4)

def wipe (b : ByteArray) (m : Nat → UInt8) (a : Nat) :=
  if span b 4 a || span b 17 a then 0 else m a

def Verified (b : ByteArray) (m : Nat → UInt8) : Prop :=
  ∀ a, (span b 30 a || span b 45 a) → m a = 0

theorem exact {b : ByteArray} (ok : check b) (m : Nat → UInt8) (a : Nat) :
    wipe b m a = (if (0x107000 ≤ a ∧ a < 0x10d000) ∨ (0x111000 ≤ a ∧ a < 0x11c600)
      then 0 else m a) := by
  have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
  simp only [wipe,span,eq,Bool.or_eq_true,decide_eq_true_eq]
  rfl

theorem verified {b : ByteArray} (ok : check b) (m : Nat → UInt8) : Verified b (wipe b m) := by
  intro a h
  have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
  simp only [span,eq,Bool.or_eq_true,decide_eq_true_eq] at h
  rw [exact ok]; apply ite_eq_left; exact h

/-- An independently observed nonzero byte anywhere in the terminal ranges
cannot satisfy both scans, even if the corresponding store was omitted. -/
theorem refuse {b : ByteArray} (ok : check b) {m : Nat → UInt8} {a : Nat}
    (inside : (0x107000 ≤ a ∧ a < 0x10d000) ∨ (0x111000 ≤ a ∧ a < 0x11c600))
    (dirty : m a ≠ 0) : ¬ Verified b m := by
  intro pass
  apply dirty
  apply pass a
  have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
  simp only [span,eq,Bool.or_eq_true,decide_eq_true_eq]
  exact inside

open Backend.X64 (XInstr XSt execL exec1 encodeAll)

def cleared : List Nat := [1,2,3,5,6,7,8,9,10,11,12,13,14,15]

def exitOps : List XInstr := [.movR 0 3,.movI 4 0x11b020] ++ cleared.map .zero

theorem encoded {b : ByteArray} (ok : check b) :
    encodeAll exitOps = .ok ((b.extract 0x18059 0x18090).extract 0 49) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  rw [ok.1.2]
  have e : Backend.X64.encFrom exitOps 0 exitOps = .ok regBytes := by rfl
  rw [show tailBytes.extract 0 49 = (⟨regBytes.toArray⟩ : ByteArray) by decide +kernel]
  unfold encodeAll
  rw [e]
  rfl

private theorem zeroes (rs : List Nat) (x : XSt) (q : Nat) :
    (execL (rs.map .zero) x).r q = if q ∈ rs then 0 else x.r q := by
  induction rs generalizing x with
  | nil => simp [execL]
  | cons r rs ih =>
    simp only [List.map_cons,execL,List.foldl_cons]
    rw [← execL,ih]
    by_cases e : q = r <;> simp [exec1,XSt.set,XSt.r,X86.upd,e]

/-- Just before debug exit. RBX is the caller-supplied status, not assumed
secret-free here. The result does not depend on any other incoming GPR. -/
theorem registers (x : XSt) (q : Nat) (bound : q < 16) :
    (execL exitOps x).r q = if q = 0 then x.r 3 else if q = 4 then 0x11b020 else 0 := by
  let t := exec1 (.movI 4 0x11b020) (exec1 (.movR 0 3) x)
  change (execL (cleared.map .zero) t).r q = _
  rw [zeroes]
  by_cases a : q = 0
  · subst q; rfl
  by_cases d : q = 4
  · subst q; rfl
  have member : q ∈ cleared := by simp [cleared]; omega
  simp [member,a,d]

end FormLang.Architecture.ServicePilotWipe
