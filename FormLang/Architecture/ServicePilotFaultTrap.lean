import FormLang.Architecture.ServicePilotFaultVector
import FormLang.Architecture.BootGate
import FormLang.Architecture.ServicePilotDenied

namespace FormLang.Architecture.ServicePilotFaultTrap
open Backend.X64 BootPair BootInterrupt
open Sys.X86Trap (St deliver)
open ServicePilotWitnessElf (pilot)
open ServicePilotFaultVector (site selected stub)

def trap (v : St) (err : Nat) (gf : Nat → Nat) : Trap :=
  ⟨14,err,v.rip,v.rflags,8*v.rsp,v.ss,v.gpr,decide (gf v.rflags / 1024 % 2 = 1)⟩

/-- Given successful hardware delivery, the CPU adds the error word.
Only the vector push and jump come from the linked stub. -/
private def run (b : ByteArray) (s : XSt) (v : St) (err : Nat) (gf : Nat → Nat) : Option XSt := do
  let pc ← ServicePilotIDT.target b 14 false
  let hw := BootGate.push err (deliver pc gf (BootGate.prior s false v))
  let (vec, dst) ← ServicePilotFaultVector.decode b pc
  return BootGate.project s {BootGate.push vec hw with rip := dst}

set_option maxRecDepth 4096 in
private theorem run_eq {b : ByteArray} (sel : ServicePilotIDT.target b 14 false = some site)
    (st : ServicePilotFaultVector.decode b site = some (14, 0x100239))
    {v : St} (cs : v.cs = 0x23) (top : 8*v.rsp0 = 0x10d000)
    (s : XSt) (err : Nat) (gf : Nat → Nat) :
    run b s v err gf = some (install s false (trap v err gf)) := by
  simp only [run, sel, Option.bind_some, Option.bind_eq_bind, st]
  exact congrArg some (BootGate.normalized_error (i := false) cs top s site 14 err gf)

def invoke (s : XSt) (v : St) (err : Nat) (gf : Nat → Nat) : Option XSt := do
  run pilot s v err gf

theorem normalized {v : St} (cs : v.cs = 0x23) (top : 8*v.rsp0 = 0x10d000)
    (s : XSt) (err : Nat) (gf : Nat → Nat) :
    invoke s v err gf = some (install s false (trap v err gf)) :=
  run_eq selected stub cs top s err gf

structure Frame (v : St) (err : Nat) (y : XSt) : Prop where
  vector : y.m.mem (frame false + 120) = 14
  error : y.m.mem (frame false + 128) = err
  ip : y.m.mem (frame false + 136) = v.rip
  cs : y.m.mem (frame false + 144) = v.cs
  flags : y.m.mem (frame false + 152) = v.rflags
  sp : y.m.mem (frame false + 160) = 8*v.rsp
  ss : y.m.mem (frame false + 168) = v.ss
  gprs : ∀ (k : Nat) (hk : k < regs.length),
    y.m.mem (frame false + 120 - 8*(k+1)) = v.gpr regs[k]

theorem saved {v : St} {s y : XSt} {err : Nat} {gf : Nat → Nat} (cs : v.cs = 0x23)
    (h : Saved (install s false (trap v err gf)) y false) : Frame v err y := by
  have f := h.fields
  simp only [install, trap, XSt.r, X86.upd, current, ServicePilotDenied.frame_val,
    ↓reduceIte] at f
  constructor <;> rw [ServicePilotDenied.frame_val]
  · simpa using f 0
  · simpa using f 8
  · simpa using f 16
  · simpa [cs] using f 24
  · simpa using f 32
  · simpa using f 40
  · simpa using f 48
  · intro k hk
    have ne : regs[k] ≠ RSP := (by decide : ∀ r ∈ regs, r ≠ RSP) _ (List.getElem_mem hk)
    exact (h.pushed k hk).trans (ite_eq_right ne)

end FormLang.Architecture.ServicePilotFaultTrap
