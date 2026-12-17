import FormLang.Architecture.ServiceResidentReclaimDrive
import FormLang.Architecture.ServiceResidentReclaimBody

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
open Scrub (reset)
open ServicePlatformInitPC (rip)

/-- Permissions before a step. The checked backend RET also carries
the actual return address and the translation of its stack read. -/
def Access (x : XSt) (s : S) : Prop :=
  Safe s ∨ ∃ p i, s.pc = rip 0x1006c0 reset p ∧ Boundary x p s.cpu ∧
    fetchX reset p = some i ∧ (i = .ret → AtRet x s.cpu)

def Frame (x y : XSt) : Prop := ∀ a, ¬Written (x.r RSP) a → y.m.mem a = x.m.mem a

/-- Every cut, including the last, retains the same memory outside
the save slots and staging range. Only nonterminal states must step. -/
def Path (x : XSt) : Nat → S → S → Prop
  | 0, s, t => s = t ∧ Frame x s.cpu
  | n+1, s, t => Frame x s.cpu ∧ Access x s ∧ ∃ v, advance s = some v ∧ Path x n v t

variable {x : XSt} {s t v : S} {m n : Nat}

theorem Path.frame (a : Path x n s t) : Frame x s.cpu := by
  cases n with
  | zero => exact a.2
  | succ => exact a.1

theorem Path.join (a : Path x n s t) (b : Path x m t v) : Path x (n+m) s v := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,a.1]; exact b
  | succ n ih =>
    obtain ⟨f,r,u,h,q⟩ := a
    rw [Nat.succ_add]
    exact ⟨f,r,u,h,ih q⟩

theorem Path.drive (a : Path x n s t) : Reclaim.drive n s = some t := by
  induction n generalizing s with
  | zero => exact congrArg some a.1
  | succ n ih =>
    obtain ⟨_,_,v,h,b⟩ := a
    rw [Reclaim.drive,h]
    exact ih b

#print axioms Path.join
#print axioms Path.drive

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
