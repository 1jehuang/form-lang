import FormLang.Architecture.ServiceResidentPacketPrice
import FormLang.Architecture.ServiceResidentPacketFrame
import FormLang.Architecture.ServiceResidentPacketBranch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)
/-- The register inputs to the epoch loop are recovered from the same
memory without re-reading a hypothetical packet. R9 belongs to the caller. -/
structure Loaded (x y : XSt) (i : Nat) : Prop where
  pointer : y.r 1 = data i
  owner : y.r 2 = i
  tag : y.r 6 = 1
  flag : y.r 8 = mode x i
  saved : y.r 10 = size x i
  length : y.r 11 = size x i

structure Result (x y : XSt) (i : Nat) : Prop where
  path : Trail i (ticks x i) (entry x) ⟨target x i,y⟩
  loaded : target x i = 0x11e63a → Loaded x y i

theorem Result.cut {x y i} (r : Result x y i) (k : Nat) :
    (run k (entry x) ≠ none ↔ k ≤ ticks x i) ∧
    ((∃ v, run k (entry x) = some v ∧ exit v.pc) ↔ k = ticks x i) ∧
    ∀ v, run k (entry x) = some v → Frame x v.cpu ∧ Trail i k (entry x) v ∧
        Trail i (ticks x i-k) v ⟨target x i,y⟩ := by
  obtain ⟨a,b,c⟩ := r.path.first (terminal x i) k
  exact ⟨a,b,fun v h => ⟨(c v h).1.frame,c v h⟩⟩

theorem Frame.fields {x y} (a : Frame x y) (i : Nat) :
    tag y i = tag x i ∧ count y i = count x i ∧ size y i = size x i ∧ mode y i = mode x i := by
  simp only [tag,count,size,mode,outer,inner,byte_eq a.mem,and_self]

theorem Frame.text {x y} (a : Frame x y) (t : Text x.m.mem) : Text y.m.mem := by
  rw [a.mem]; exact t

theorem Result.reject {x y i n} (h : ticks x i = n) (a : target x i = 0x11e805)
    (path : Trail i n (entry x) ⟨0x11e805,y⟩) : Result x y i := by
  refine ⟨?_,?_⟩
  · rw [h,a]; exact path
  · rw [a]; intro bad; contradiction

#print axioms Result.cut
#print axioms Frame.fields
#print axioms Frame.text
#print axioms Result.reject

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
