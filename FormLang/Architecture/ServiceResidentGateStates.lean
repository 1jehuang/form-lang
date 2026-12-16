import FormLang.Architecture.ServiceResidentGateRun
import FormLang.Architecture.ServiceResidentGateArithmetic

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)
/-- Closed forms of the CPU *after* each compare/branch pair and its
preceding operand setup. They are used to state, not define, the walk. -/
def tested (x : XSt) := cmp x (x.r 0) 1

def ranged (x : XSt) :=
  let v := touch (tested x) (addr CUR)
  let a := offset (row x)
  cmp ((v.set 0 (row x)).set 5 a) a 63

def checked (x : XSt) :=
  let a := row x % 4
  { (ranged x).set 9 a with cf := false, zf := decide (a = 0) }

def chosen (x : XSt) :=
  let i := Scheduler.owner x
  { ((checked x).set 5 i).set 2 (x.r 13 % 2^16) with
    cf := (x.r 13).testBit i, zf := decide (i = 0) }

def compared (x : XSt) :=
  let t := (chosen x).set 2 (row x + 64)
  cmp (touch t (flag x)) (x.m.mem (flag x)) 1

def taken (x : XSt) := (touch (compared x) (flag x)).setM (flag x) 0

def branch (yes : Prop) [Decidable yes] (pc : Nat) (x : XSt) : S :=
  ⟨if yes then pc else 0x11e77c,x⟩

def InTable (x : XSt) := 64 ≤ row x ∧ row x < 128
instance (x : XSt) : Decidable (InTable x) := by unfold InTable; infer_instance

def Aligned (x : XSt) := row x % 4 = 0
instance (x : XSt) : Decidable (Aligned x) := by unfold Aligned; infer_instance

def Selected (x : XSt) := (x.r 13).testBit (Scheduler.owner x) = true
instance (x : XSt) : Decidable (Selected x) := by unfold Selected; infer_instance

#print axioms taken

end FormLang.Architecture.ServiceResidentWitnessElf.Gate
