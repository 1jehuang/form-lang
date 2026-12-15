import FormLang.Architecture.BootInterrupt

/-! Connect the paired no-error-code stubs to Sys.X86Trap.deliver (Intel SDM
325462 rev. 084, Vol. 3A §6.14). The environment selects an interrupt gate
from CPL3, no IST, with the paired aligned TSS stack. The model uses slot
addresses for RSP and byte addresses for RIP. Neither IDT lookup nor a
fault during delivery is modeled. -/
namespace FormLang.Architecture.BootGate
open Backend.X64 Backend.X64.Dispatch BootPair BootWrapped BootInterrupt
open Sys.X86Trap (St deliver)

inductive Gate where | timer | yield | exit deriving DecidableEq

def vector : Gate → Nat | .timer => 32 | .yield => 128 | .exit => 129
def offset : Gate → Nat | .timer => 0 | .yield => 6 | .exit => 15

def base := 0x100223

/-- Only immediate pushes of nonnegative constants and forward short jumps
are required by these stubs. Exit falls through directly to CLD. -/
def decode (bytes : ByteArray) (pc : Nat) : Option (Nat × Nat) := do
  guard (base ≤ pc)
  let off := pc - base
  guard (bytes[off]? == some 0x6a && bytes[off+1]? == some 0)
  let (v,n) ← match bytes[off+2]? with
    | some 0x6a => do
        let v ← bytes[off+3]?
        guard (v.toNat < 128)
        pure (v.toNat,4)
    | some 0x68 => do
        guard (off+7 ≤ bytes.size)
        let v := Sys.KBootPages.le bytes (off+3) 4
        guard (v < 2^31)
        pure (v,7)
    | _ => none
  match bytes[off+n]? with
  | some 0xfc => pure (v,pc+n)
  | some 0xeb => do
    let d ← bytes[off+n+1]?
    guard (d.toNat < 128)
    pure (v,pc+n+2+d.toNat)
  | _ => none

theorem linked {b : ByteArray} (cert : PairedImage.accept b = true) (g : Gate) :
    decode (b.extract 0x1223 0x1310) (base+offset g) = some (vector g,0x100239) := by
  rw [PairedImage.interrupt_site cert]; cases g <;> decide +kernel

/-- The current job word is installed by resume, not written by the gate. -/
def prior (s : XSt) (i : Bool) (u : St) : St :=
  {u with mem := fun j => if 8*j = current then token i else s.m.mem (8*j)}

def push (v : Nat) (u : St) : St :=
  {u with rsp := u.rsp - 1, mem := Sys.X86Trap.upd u.mem (u.rsp-1) v}

def enter (s : XSt) (i : Bool) (g : Gate) (u : St) (gf : Nat → Nat) : St :=
  let hw := deliver (base+offset g) gf (prior s i u)
  {push (vector g) (push 0 hw) with rip := 0x100239}

def trap (g : Gate) (u : St) (gf : Nat → Nat) : Trap :=
  ⟨vector g,0,u.rip,u.rflags,8*u.rsp,u.ss,u.gpr,decide (gf u.rflags / 1024 % 2 = 1)⟩

/-- Projection back to aligned byte-addressed machine words. Preserve the
non-slot addresses from the initial machine rather than pretending they are
additional independent trap slots. -/
def project (s : XSt) (u : St) : XSt :=
  {s with df := decide (u.rflags / 1024 % 2 = 1), m := {s.m with
    reg := X86.upd u.gpr RSP (8*u.rsp)
    mem := fun a => if a % 8 = 0 then
      if a = 8*(u.rsp+5) then 8*u.mem (a/8) else u.mem (a/8)
      else s.m.mem a}}

private theorem layout {i : Bool} {u : St} (top : 8*u.rsp0 = token i+16384) :
    8*(u.rsp0-7) = frame i + 120 ∧ 7 ≤ u.rsp0 ∧ current < frame i := by
  have size : frame i + 176 = token i + 16384 := by cases i <;> decide
  have low : current < frame i := by cases i <;> decide
  omega

private theorem offsets {a f topSlot : Nat} (ha : a % 8 = 0)
    (pos : 8*(topSlot-7) = f+120) (room : 7 ≤ topSlot) :
    (a/8 = topSlot-5-1-1 ↔ a = f+120) ∧ (a/8 = topSlot-5-1 ↔ a = f+120+8) ∧
    (a/8 = topSlot-5 ↔ a = f+120+16) ∧ (a/8 = topSlot-5+1 ↔ a = f+120+24) ∧
    (a/8 = topSlot-5+2 ↔ a = f+120+32) ∧ (a/8 = topSlot-5+3 ↔ a = f+120+40) ∧
    (a/8 = topSlot-5+4 ↔ a = f+120+48) := by
  have atSlot (k j : Nat) (e : 8*k = j) : a/8 = k ↔ a = j := by omega
  exact ⟨atSlot _ _ (by omega),atSlot _ _ (by omega),atSlot _ _ (by omega),
    atSlot _ _ (by omega),atSlot _ _ (by omega),atSlot _ _ (by omega),atSlot _ _ (by omega)⟩

private theorem memory {i : Bool} {u : St} (cs : u.cs = 0x23)
    (top : 8*u.rsp0 = token i+16384) (s : XSt) (pc vec err : Nat) (gf : Nat → Nat) (a : Nat) :
    (project s {push vec (push err (deliver pc gf (prior s i u))) with rip := 0x100239}).m.mem a =
      (install s i ⟨vec,err,u.rip,u.rflags,8*u.rsp,u.ss,u.gpr,decide (gf u.rflags / 1024 % 2 = 1)⟩).m.mem a := by
  obtain ⟨pos,room,low⟩ := layout top
  clear top
  have aligned : current % 8 = 0 := by decide
  simp only [project,push,deliver,prior,Sys.X86Trap.upd,Sys.X86Trap.frameMem,
    install,cs]
  generalize frame i = f at pos low ⊢
  generalize u.rsp0 = topSlot at pos room ⊢
  have topWord : 8*(topSlot-5-1-1+5) = f+120+40 := by omega
  rw [topWord]
  clear topWord
  by_cases ha : a % 8 = 0
  · rw [ite_eq_left ha,show 8*(a/8) = a by omega]
    obtain ⟨v,errSlot,ip,cs',fl,sp,ss⟩ := offsets ha pos room
    simp only [v,errSlot,ip,cs',fl,sp,ss]
    by_cases same : a = current
    · have ne (d : Nat) : a ≠ f+120+d := by omega
      simp only [ne,show a ≠ f+120 by omega,ite_eq_left same,ite_false]
    · simp only [ite_eq_right same]
      split
      · next e => subst a; simp
      · next e => simp only
  · rw [ite_eq_right ha]
    have ne (d : Nat) : a ≠ f+120+8*d := by omega
    simp only [show a ≠ current by omega,show a ≠ f+120 by omega,
      show a ≠ f+120+8 from ne 1,show a ≠ f+120+16 from ne 2,
      show a ≠ f+120+24 from ne 3,show a ≠ f+120+32 from ne 4,
      show a ≠ f+120+40 from ne 5,show a ≠ f+120+48 from ne 6,ite_false]

/-- Normalize a delivered frame given an explicit error word and vector. -/
theorem normalized_error {i : Bool} {u : St} (cs : u.cs = 0x23)
    (top : 8*u.rsp0 = token i+16384) (s : XSt) (pc vec err : Nat) (gf : Nat → Nat) :
    project s {push vec (push err (deliver pc gf (prior s i u))) with rip := 0x100239} =
      install s i ⟨vec,err,u.rip,u.rflags,8*u.rsp,u.ss,u.gpr,decide (gf u.rflags / 1024 % 2 = 1)⟩ := by
  let z : St := {push vec (push err (deliver pc gf (prior s i u))) with rip := 0x100239}
  have ptr : 8*z.rsp = frame i + 120 := by
    change 8*(u.rsp0-5-1-1) = _
    have := (layout top).1; omega
  have mem := funext (memory cs top s pc vec err gf)
  change project s z = _
  unfold project
  rw [ptr]
  exact congrArg (fun m => {s with df := decide (gf u.rflags / 1024 % 2 = 1), m := {s.m with
    mem := m, reg := X86.upd u.gpr RSP (frame i+120)}}) mem

/-- Normalize a delivered frame after pushing a synthetic zero error and a vector.
The delivery PC and vector need not belong to the paired image. -/
theorem normalized_no_error {i : Bool} {u : St} (cs : u.cs = 0x23)
    (top : 8*u.rsp0 = token i+16384) (s : XSt) (pc vec : Nat) (gf : Nat → Nat) :
    project s {push vec (push 0 (deliver pc gf (prior s i u))) with rip := 0x100239} =
      install s i ⟨vec,0,u.rip,u.rflags,8*u.rsp,u.ss,u.gpr,decide (gf u.rflags / 1024 % 2 = 1)⟩ := by
  exact normalized_error cs top s pc vec 0 gf

/-- At the common interrupt label the projected machine agrees on every
register and word, not just on the fields that the classifier reads. -/
theorem normalized {i : Bool} {u : St} (cs : u.cs = 0x23)
    (top : 8*u.rsp0 = token i+16384) (s : XSt) (g : Gate) (gf : Nat → Nat) :
    Sys.X86Trap.cpl u = 3 ∧ Sys.X86Trap.cpl (enter s i g u gf) = 0 ∧
    (enter s i g u gf).rip = 0x100239 ∧
    project s (enter s i g u gf) = install s i (trap g u gf) := by
  refine ⟨by rw [Sys.X86Trap.cpl,cs],by change Sys.X86Trap.KCS % 4 = 0; decide,rfl,?_⟩
  exact normalized_no_error cs top s (base+offset g) (vector g) gf

/-- Execute the decoded pushes and jump from the actual delivery PC. -/
def runGate (b : ByteArray) (s : XSt) (i : Bool) (g : Gate) (u : St)
    (gf : Nat → Nat) : Option XSt := do
  let hw := deliver (base+offset g) gf (prior s i u)
  let (v,pc) ← decode (b.extract 0x1223 0x1310) hw.rip
  guard (pc == 0x100239)
  return project s {push v (push 0 hw) with rip := pc}

theorem run_correct {b : ByteArray} (cert : PairedImage.accept b = true)
    {i : Bool} {u : St} (cs : u.cs = 0x23) (top : 8*u.rsp0 = token i+16384)
    (s : XSt) (g : Gate) (gf : Nat → Nat) :
    runGate b s i g u gf = some (install s i (trap g u gf)) := by
  unfold runGate
  have pc : (deliver (base+offset g) gf (prior s i u)).rip = base+offset g := rfl
  simp only [pc,linked cert]
  exact congrArg some (normalized cs top s g gf).2.2.2

/-- Delivery and stub normalization up to the native dispatcher entry.
No independent hypothesis about the saved registers or generated arguments. -/
theorem first {b : ByteArray} (cert : PairedImage.accept b = true)
    (g : Gate) (u : St) (cs : u.cs = 0x23) (top : 8*u.rsp0 = token false+16384)
    (gf : Nat → Nat) (trace service : Hook) :
    let s := BootImageEntry.prepare b
    let k := keep (vector g) (s.m.mem (token false+40)) (valid u.ss (8*u.rsp) u.rip)
    ∃ x y, runGate b s false g u gf = some x ∧ handler trace service x = some y ∧
      let a := BootCallSite.issue BootCallSite.service y
      abi (Low.view a) false k ∧ Low.WrappedEntry a ∧
      Hardware.SysVLeaf.entry (proj a (UInt64.ofNat BootCallSite.service.callee)) ∧
      ∀ j, (Low.view a).mem (slot j) = token j := by
  intro s k
  obtain ⟨y,ok,post⟩ := BootInterrupt.first cert (trap g u gf) trace service
  exact ⟨_,y,run_correct cert cs top s g gf,ok,post⟩

end FormLang.Architecture.BootGate
