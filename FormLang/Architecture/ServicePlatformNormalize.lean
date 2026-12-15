import FormLang.Architecture.ServicePlatformNormalizeDecode
import FormLang.Architecture.ServicePlatformNormalizePush
import FormLang.Architecture.ServicePlatformNormalizeWalk

/-! Walk and retire the paired INT 128/129 software entry instructions. -/
namespace FormLang.Architecture.ServicePlatformNormalize
open BootByteWalk Sys.X86Trap ServicePlatformNormalizeDecode
open ServicePlatformNormalizePush (push)
open Sys.KBootPages (Tenant)
open ServicePlatformStepRead (gather)

/-- The same instruction updates the slot stack and the live byte image.
The code window was gathered after hardware delivery, before software PUSH. -/
structure State where
  cpu : St
  ram : Bytes

def act (op : Op) (n : Nat) (s : State) : State :=
  match op with
  | .push v =>
    let p := push v n s.cpu s.ram
    ⟨p.1,p.2⟩
  | .jump d => {s with cpu := {s.cpu with rip := s.cpu.rip+n+d}}

def step (base : Nat) (code : List UInt8) (s : State) : Option State := do
  guard (base ≤ s.cpu.rip)
  let (op,n) ← decode (code.drop (s.cpu.rip-base))
  return act op n s

def run (base : Nat) (code : List UInt8) : Nat → State → Option State
  | 0, s => some s
  | k+1, s => (step base code s).bind (run base code k)

def entry (exit : Bool) := if exit then 0x100232 else 0x100229
def cost (exit : Bool) := if exit then 2 else 3

def code (exit : Bool) : List UInt8 :=
  if exit then [0x6a,0,0x68,0x81,0,0,0,0xfc] else [0x6a,0,0x68,0x80,0,0,0,0xeb,7]

/-- Accept only the two supported synchronous stubs. Exit checks the CLD
byte but leaves that instruction for the common prologue. -/
def execute (exit : Bool) (t : Tenant) (hw : St) (m : Bytes) (fuel : Nat) : Option State := do
  guard (hw.rip = entry exit)
  let (xs,post) ← gather t hw.rip m (code exit).length
  guard (xs = code exit)
  let z ← run hw.rip xs fuel ⟨hw,post⟩
  guard (z.cpu.rip = 0x100239)
  return z

def finish (exit : Bool) (hw : St) (post : Bytes) : State :=
  let vec := if exit then 129 else 128
  ⟨{BootGate.push vec (BootGate.push 0 hw) with rip := 0x100239},
    ServicePlatformIntFrame.stub post (8*hw.rsp0) vec⟩

private theorem atPC {pc : Nat} {xs : List UInt8} {s : State} {j op n}
    (a : s.cpu.rip = pc+j) (b : decode (xs.drop j) = some (op,n)) :
    step pc xs s = some (act op n s) := by
  simp [step,a,b,guard]

private theorem firstTwo (exit : Bool) (hw : St) (post : Bytes) (k : Nat)
    (pc : hw.rip = entry exit) :
    let a := push 0 2 hw post
    let b := push (if exit then 129 else 128) 5 a.1 a.2
    run (entry exit) (code exit) (k+2) ⟨hw,post⟩ =
      run (entry exit) (code exit) k ⟨b.1,b.2⟩ := by
  have one : step (entry exit) (code exit) ⟨hw,post⟩ =
      some (act (.push 0) 2 ⟨hw,post⟩) :=
    atPC (j := 0) pc (by cases exit <;> rfl)
  have two : step (entry exit) (code exit) (act (.push 0) 2 ⟨hw,post⟩) =
      some (act (.push (if exit then 129 else 128)) 5 (act (.push 0) 2 ⟨hw,post⟩)) :=
    atPC (j := 2) (congrArg (· + 2) pc) (by cases exit <;> rfl)
  rw [run,one,Option.bind_some,run,two,Option.bind_some]
  rfl

theorem path (exit : Bool) (gf : Nat → Nat) (u : St) (post : Bytes) :
    let hw := deliver (entry exit) gf u
    run (entry exit) (code exit) (cost exit) ⟨hw,post⟩ = some (finish exit hw post) := by
  let hw := deliver (entry exit) gf u
  let v := if exit then 129 else 128
  let a := push 0 2 hw post
  let b := push v 5 a.1 a.2
  have paired : b = ({BootGate.push v (BootGate.push 0 hw) with rip := entry exit+7},
      ServicePlatformIntFrame.stub post (8*u.rsp0) v) :=
    ServicePlatformNormalizePush.pair (entry exit) gf u post v
  have two := firstTwo exit hw post (if exit then 0 else 1) rfl
  cases exit
  · refine two.trans ?_
    have j : step (entry false) (code false) ⟨b.1,b.2⟩ = some (act (.jump 7) 2 ⟨b.1,b.2⟩) :=
      atPC (j := 7) rfl rfl
    change run (entry false) (code false) 1 ⟨b.1,b.2⟩ = _
    rw [run,j,Option.bind_some,run]
    exact congrArg (fun c => some (act (.jump 7) 2 ⟨c.1,c.2⟩)) paired
  · refine two.trans ?_
    change some (State.mk b.1 b.2) = _
    exact congrArg (fun c => some (State.mk c.1 c.2)) paired

theorem complete {exit : Bool} {t : Tenant} {gf : Nat → Nat} {u : St} {m post : Bytes}
    (walk : gather t (entry exit) m (code exit).length = some (code exit, post)) :
    let hw := deliver (entry exit) gf u
    execute exit t hw m (cost exit) = some (finish exit hw post) := by
  have pc : (deliver (entry exit) gf u).rip = entry exit := rfl
  simp only [execute,pc,walk,guard,↓reduceIte,Option.bind_eq_bind,pure,Option.bind_some,
    path exit gf u post]
  rfl

#print axioms path
#print axioms complete
end FormLang.Architecture.ServicePlatformNormalize
