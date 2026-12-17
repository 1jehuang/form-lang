import FormLang.Architecture.ServiceResidentRefusal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
open Dispatch.Low (touch)
open Gate (S)

/-- Both callers of form_ready and the short idle check following RET.
Only the linked immediate/displacement forms are supported. -/
inductive Op where
  | offset | size | spill | call (delta : Nat) | reload | test | jne (back : Nat)
  deriving DecidableEq, Repr

def decode : List UInt8 → Option (Op × Nat)
  | 0xbe::0x40::0::0::0::_ => some (.offset,5)
  | 0xbf::0x10::0::0::0::_ => some (.size,5)
  | 0x44::0x89::0x74::0x24::8::_ => some (.spill,5)
  | 0xe8::0xf0::6::0::0::_ => some (.call 0x6f0,5)
  | 0xe8::0x27::1::0::0::_ => some (.call 0x127,5)
  | 0x8b::0x4c::0x24::8::_ => some (.reload,4)
  | 0x48::0x85::0xc0::_ => some (.test,3)
  | 0x0f::0x85::0x2a::0xf9::0xff::0xff::_ => some (.jne 0x6d6,6)
  | _ => none

def fetch (m : Prime.Mem) (pc : Nat) := decode (ServiceLoader.block (Prime.image m) pc 12)

/-- The selector is the existing XSteps program. Check its whole linked
object on the current image at CALL; RET takes its PC from the stack. -/
def body (m : Prime.Mem) := ServiceLoader.block (Prime.image m) 0x11ec40 175

def linked (m : Prime.Mem) : Bool := body m == (resident.extract 0x18c40 0x18cef).data.toList

inductive State where
  | caller (s : S)
  | native (pc : Int) (x : XSt)
  | gate (s : S)

def State.cpu : State → XSt
  | .caller s | .gate s => s.cpu
  | .native _ x => x

def start (z : Echo.S) : State := .caller ⟨z.pc, Echo.machine z⟩

def resume (pc : Nat) (x : XSt) : State :=
  if pc = 0x11e550 then .gate ⟨pc,x⟩ else .caller ⟨pc,x⟩

def slot (x : XSt) := (x.r RSP + 8) % 2^64

def save (x : XSt) :=
  let a := slot x
  (touch x a).setM a (x.m.mem a / 2^32 * 2^32 + x.r 14 % 2^32)

def reload (x : XSt) := (touch x (slot x)).set 1 (x.m.mem (slot x) % 2^32)

/-- The scheduler's cache/translation projection is made explicit at
CALL. The spill and reload touch the actual low dword's covering cell. -/
def act (op : Op) (k : Nat) (s : S) : Option State :=
  let p := s.pc+k
  let x := s.cpu
  match op with
  | .offset => some (.caller ⟨p,x.set 6 64⟩)
  | .size => some (.caller ⟨p,x.set 7 16⟩)
  | .spill => some (.caller ⟨p,save x⟩)
  | .call d => if p+d = 0x11ec40 ∧ linked x.m.mem then
      some (.native 0 (BootCallSite.call (Scheduler.prime x) p)) else none
  | .reload => some (.caller ⟨p,reload x⟩)
  | .test => some (.caller ⟨p,{x with cf := false, zf := x.r 0 % 2^64 == 0}⟩)
  | .jne d => some (.caller ⟨if x.zf then p else p-d,x⟩)

def exit (p : Nat) := p = 0x11eb26 ∨ p = 0x11e450
instance (p : Nat) : Decidable (exit p) := by unfold exit; infer_instance

def step : State → Option State
  | .caller s => do
    if exit s.pc then none else
      let (op,k) ← fetch s.cpu.m.mem s.pc
      act op k s
  | .native pc x => do
    let i ← fetchX Sys.KReady.X64.program pc
    match Backend.X64.next i pc x with
    | some p => some (.native p (exec1 i x))
    | none => some (resume (x.m.mem (x.r RSP) % 2^64) (exec1 i x))
  | .gate s => (Gate.step s).map State.gate

def run : Nat → State → Option State
  | 0,s => some s
  | n+1,s => do run n (← step s)

def Terminal : State → Prop
  | .caller s => exit s.pc
  | .gate s => Gate.exit s.pc
  | .native _ _ => False

theorem run_add (n k : Nat) (s : State) : run (n+k) s = (run n s).bind (run k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,run]; rfl
  | succ n ih =>
    rw [Nat.succ_add,run,run]
    cases step s with
    | none => rfl
    | some u => exact ih u

theorem join {n k s t u} (a : run n s = some t) (b : run k t = some u) :
    run (n+k) s = some u := by rw [run_add,a]; exact b

#print axioms step
#print axioms run_add
#print axioms join

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
