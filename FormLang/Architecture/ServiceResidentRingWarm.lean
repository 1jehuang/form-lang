import FormLang.Architecture.ServiceResidentRingCode
import FormLang.Architecture.ServiceResidentStageInput

/-! The scheduler's data-translation boundary. Supply a supervisor context
under tenant A's root with two dirty 4 KiB TLB pieces, not a replacement
memory or register file. This is not execution of a CR3 load, CLD, page
walks or their A/D writes. Instruction fetch is outside this boundary. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Scheduler
open Backend.X64
open Dispatch.Low (Hit)
open Sys.KBootPages (root)

/-- The supervisor leaf for a cached VPN, with the directory entry address
in the word-indexed `X86.walk` view. The GP mapping has XD set. -/
def dataLeaf (v : Nat) : X86.Leaf :=
  ⟨v*4096, true, false, false, (root .a + 2)*4096 + X86.idx (v*4096) 1,
    decide (0x400 ≤ v), 0⟩

/-- Start with just the controller-stack and GP translations at PCID zero. -/
def prime (x : XSt) : XSt :=
  { x with df := false, m := { x.m with
      cr3 := root .a * 4096, cpl := 0, psc := fun _ _ _ => none
      tlb := fun q v => if q = 0 ∧ (v = 0x11a ∨ v = 0x600)
        then some (X86.enc (dataLeaf v) true) else none } }

structure Warm (x : XSt) : Prop where
  regs : (prime x).r = x.r
  mem : (prime x).m.mem = x.m.mem
  df : (prime x).df = false
  stack : ∀ a, 0x11af58 ≤ a → a < 0x11af90 → ∀ w, Hit (prime x).m a w
  gp : ∀ a, 0x600000 ≤ a → a < 0x601000 → ∀ w, Hit (prime x).m a w

theorem data_lookup (x : XSt) (a : Nat) (page : X86.vpn a = 0x11a ∨ X86.vpn a = 0x600) :
    X86.look (prime x).m.tlb (X86.pcid (prime x).m) (X86.vpn a) =
      some (X86.enc (dataLeaf (X86.vpn a)) true) := by
  simp [X86.pcid, prime, X86.look, page]

private theorem data_hit (x : XSt) (a : Nat) (page : X86.vpn a = 0x11a ∨ X86.vpn a = 0x600)
    (w : Bool) : Hit (prime x).m a w := by
  have perm : X86.allowed (prime x).m w true false 0 = true := by
    simp [X86.allowed, show (prime x).m.cpl = 0 from rfl]
  have frame : X86.fr (X86.enc (dataLeaf (X86.vpn a)) true) = X86.vpn a * 4096 := by
    rcases page with h | h <;> rw [h] <;> rfl
  refine ⟨?_, _, data_lookup x a page, ?_, ?_, ?_⟩
  · unfold X86.vpn at page
    change a < 2^47
    omega
  · rcases page with h | h <;> rw [h] <;> cases w <;> rfl
  · rcases page with h | h <;> rw [h] <;> exact perm
  · rw [frame, X86.vpn]
    omega

theorem warm (x : XSt) : Warm x := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro a lo hi
    exact data_hit x a (.inl (by unfold X86.vpn; omega))
  · intro a lo hi
    exact data_hit x a (.inr (by unfold X86.vpn; omega))

#print axioms warm

end FormLang.Architecture.ServiceResidentWitnessElf.Scheduler
