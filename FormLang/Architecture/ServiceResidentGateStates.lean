import FormLang.Architecture.ServiceResidentGateRun
import FormLang.Architecture.ServiceResidentGateArithmetic

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)

def branch (yes : Prop) [Decidable yes] (pc : Nat) (x : XSt) : S :=
  ⟨if yes then pc else 0x11e77c,x⟩

def InTable (x : XSt) := 64 ≤ row x ∧ row x < 128
instance (x : XSt) : Decidable (InTable x) := by unfold InTable; infer_instance

def Aligned (x : XSt) := row x % 4 = 0
instance (x : XSt) : Decidable (Aligned x) := by unfold Aligned; infer_instance

def Selected (x : XSt) := (x.r 13).testBit (Scheduler.owner x) = true
instance (x : XSt) : Decidable (Selected x) := by unfold Selected; infer_instance


end FormLang.Architecture.ServiceResidentWitnessElf.Gate
