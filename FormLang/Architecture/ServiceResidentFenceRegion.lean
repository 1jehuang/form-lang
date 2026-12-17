import FormLang.Architecture.ServiceResidentFulfill

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fence
open Backend.X64
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Sys.KService (Bank)
open Sys.KServiceSession (Frame)
open ServicePilotWirePoll (Status)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServiceResidentBus (Pulse ticks)
open ServiceResidentWipe
open Circulate (Row End Boundary BatchRun Attempt Chain)
open Roundtrip (Port Turn Session Leg Result Admit Arrive)
open Repeat (Channels)
open Resume (Work Report)
variable {ram : BootByteWalk.Bytes} {cpu origin x y z : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s t v w : S} {i j k l m n r nonce : Nat}
variable {f : Controller.Inputs} {bank : Bank} {e : Entry} {es : List Entry} {a : Report}
variable {rows : List Row} {out : End} {io : Channels} {first : Bool}
variable {xs : List Leg} {dst : Result} {p : Port} {u : Scrub.S}

/-- Agreement on every word indexed outside [0x100000,0x800000),
including unaligned keys in the projected RAM function. -/
def Outside (x y : XSt) := ∀ p, ¬ reserved p → y.m.mem p = x.m.mem p

def Alike (m n : BootByteWalk.Bytes) := ∀ p, ¬ reserved p → n p = m p

theorem Outside.refl (x : XSt) : Outside x x := fun _ _ => rfl

theorem Outside.trans (a : Outside x y) (b : Outside y z) : Outside x z :=
  fun p o => (b p o).trans (a p o)

theorem Outside.same (a : y.m.mem = x.m.mem) : Outside x y := fun p _ => congrFun a p

theorem Alike.trans {m n l} (a : Alike m n) (b : Alike n l) : Alike m l :=
  fun p o => (b p o).trans (a p o)

theorem Outside.byte (a : Outside x y) : Alike (bytes x) (bytes y) := by
  intro p off
  unfold reserved at off
  unfold bytes Scrub.Low.byte
  rw [a _ (by unfold reserved cell; omega)]

/-- A stopped or parked CPU is distinct from a scrub overlay. At OUT
this projection is the input to the scrub, not a claim about live RAM. -/
def atEnd : Result → XSt
  | .next p => p.cpu
  | .quiet s => machine s
  | .parked _ _ t => machine t
  | .exit _ s _ => machine s

def reply (x : XSt) : Refusal.State → Prop
  | .ack t => Outside x (Echo.machine t)
  | .post (.scrub s _) => Outside x (machine s)
  | _ => False

def endOf (x : XSt) : End → Prop
  | .next _ y _ => Outside x y
  | .full _ _ s => Outside x (machine s)
  | .refused t => reply x t

#print axioms Outside.trans
#print axioms Outside.byte
#print axioms atEnd
#print axioms reply
#print axioms endOf

end FormLang.Architecture.ServiceResidentWitnessElf.Fence
