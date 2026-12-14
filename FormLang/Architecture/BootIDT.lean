import FormLang.Architecture.BootGate

/-! Paired SERVICE IDT projection. Intel SDM 325462 rev. 084, Vol. 3A
§6.12 and §6.14. The fixed instruction templates are pinned by admission.
Model the successful gate-writer calls in order, not instruction fetch or
paging during startup. The environment supplies a valid kernel code segment,
TR and aligned RSP0 and does not modify the IDT after installation. -/
namespace FormLang.Architecture.BootIDT
open BootGate BootPair BootInterrupt Backend.X64 Backend.X64.Dispatch
open Sys.KBootPages (le)

structure Descriptor where
  low : Nat
  selector : Nat
  attributes : Nat
  middle : Nat
  high : Nat
  deriving DecidableEq

abbrev Table := Nat → Descriptor

/-- Four MOVW stores at +0, +2, +4, +6, preserving the high eight bytes. -/
def write (m : Table) (p addr flags : Nat) : Table := fun a =>
  if a = p then ⟨addr % 65536,8,flags % 65536,addr / 65536 % 65536,(m a).high⟩ else m a

/-- LODSL obtains addresses from the vector table. The LOOP counter is the
number of exception gates before IRQ0. Each CALL increments RDI by 16. -/
def exceptions (src : Nat → Nat) (flags : Nat) (start : Nat) (m : Table) : Nat → Table
  | 0 => m
  | n+1 => write (exceptions src flags start m n) (start+16*n) (src n) flags

private theorem outside (src : Nat → Nat) (flags start : Nat) (m : Table) (n p : Nat)
    (lo : start + 16*n ≤ p) : exceptions src flags start m n p = m p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [exceptions,write,ite_eq_right (show p ≠ start+16*n by omega)]
    exact ih (by omega)

private def installLast (setup : ByteArray) (m : Table) : Table :=
  let timer := le setup 1 4 + 16 * le setup 11 4
  let user := le setup 39 4
  let m := write m timer (le setup 29 4) (le setup 17 4)
  let m := write m user (le setup 44 4) (le setup 49 4)
  write m (user+16) (le setup 59 4) (le setup 49 4)

/-- Only the supported no-IST, present interrupt gates, including the two
privilege levels emitted here. Hardware interrupts ignore gate DPL. -/
def select (idtr : ByteArray) (m : Table) (v : Nat) (software : Bool) : Option Nat := do
  guard (16*v+15 ≤ le idtr 0 2)
  let d := m (le idtr 2 8 + 16*v)
  guard (d.selector == 8 && d.high == 0)
  guard (d.attributes == 0xee00 || (!software && d.attributes == 0x8e00))
  return d.low + 65536*d.middle

def userInt : Gate → Bool | .timer => false | _ => true

private def initial (b : ByteArray) : Table := fun p =>
  let high := b.extract (p-0x100000+0x1008) (p-0x100000+0x1010)
  ⟨0,0,0,0,le high 0 8⟩

def built (b setup : ByteArray) : Table :=
  let src := fun j => le b (le setup 6 4 - 0x100000 + 0x1000 + 4*j) 4
  let m := exceptions src (le setup 17 4) (le setup 1 4) (initial b) (le setup 11 4)
  installLast setup m

/-- Require the exact gate writer and LIDT setup before interpreting immediates.
Do not interpret an attacker-selected loop count from an unauthenticated image. -/
def lookup (b : ByteArray) (v : Nat) (software : Bool) : Option Nat := do
  let setup := b.extract 0x107d 0x10c9
  guard (setup == PairedImage.idtSetup && b.extract 0x1125 0x113e == PairedImage.gateWriter)
  select (b.extract 0x20ae 0x20b8) (built b setup) v software

/-- Relocating the exception source does not change the three gates beyond
it. The caller separately checks the instruction template and gate writer. -/
theorem desc_of_sites {b : ByteArray} (setup : ByteArray)
    (start : le setup 1 4 = 0x102000) (count : le setup 11 4 = 32)
    (timer : le setup 29 4 = 0x100223) (flags : le setup 17 4 = 0x8e00)
    (user : le setup 39 4 = 0x102800) (yieldPC : le setup 44 4 = 0x100229)
    (userFlags : le setup 49 4 = 0xee00) (exitPC : le setup 59 4 = 0x100232)
    (t : b.extract 0x3208 0x3210 = PairedImage.zeroHigh)
    (y : b.extract 0x3808 0x3810 = PairedImage.zeroHigh)
    (e : b.extract 0x3818 0x3820 = PairedImage.zeroHigh) (g : Gate) :
    built b setup (0x102000+16*vector g) =
      ⟨(base+offset g)%65536,8,if userInt g then 0xee00 else 0x8e00,16,0⟩ := by
  let p := 0x102000+16*vector g
  have zero : (initial b p).high = 0 := by
    have eq : b.extract (p-0x100000+0x1008) (p-0x100000+0x1010) = PairedImage.zeroHigh := by
      unfold p; cases g
      · exact t
      · exact y
      · exact e
    unfold initial; rw [eq]; rfl
  have lo : le setup 1 4 + 16 * le setup 11 4 ≤ p := by
    rw [start,count]; unfold p; cases g <;> decide
  unfold built installLast
  generalize (fun j => le b (le setup 6 4 - 0x100000 + 0x1000 + 4*j) 4) = src
  have keep := outside src (le setup 17 4) _ (initial b) _ p lo
  simp only [write]
  unfold p at keep zero
  rw [keep,zero]
  have clear : initial b (0x102000+16*vector g) = ⟨0,0,0,0,0⟩ := by
    change Descriptor.mk 0 0 0 0 (initial b (0x102000+16*vector g)).high = _
    rw [zero]
  rw [clear,start,count,timer,flags,user,yieldPC,userFlags,exitPC]
  cases g <;> decide +kernel

theorem selected {b : ByteArray} (cert : PairedImage.accept b = true) (g : Gate) (sw : Bool) :
    lookup b (vector g) sw = if sw && !userInt g then none else some (base+offset g) := by
  obtain ⟨s,w,idtr,t,y,e⟩ := PairedImage.idt_sites cert
  simp only [lookup,s,w,beq_self_eq_true,Bool.and_self,idtr]
  change select PairedImage.idtr (built b PairedImage.idtSetup) (vector g) sw = _
  unfold select
  have desc := desc_of_sites PairedImage.idtSetup (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) t y e g
  rw [show le PairedImage.idtr 2 8 = 0x102000 by decide +kernel,desc]
  cases sw <;> cases g <;> decide +kernel

/-- Feed the installed target to delivery, not the expected address of a
stub. Reject unrecognized branch destinations and do not deliver on failure. -/
def invoke (b : ByteArray) (v : Nat) (software : Bool) (s : XSt) (i : Bool)
    (u : Sys.X86Trap.St) (gf : Nat → Nat) : Option XSt := do
  let pc ← lookup b v software
  let hw := Sys.X86Trap.deliver pc gf (prior s i u)
  let (vec,next) ← decode (b.extract 0x1223 0x1310) hw.rip
  guard (next == 0x100239)
  return project s {push vec (push 0 hw) with rip := next}

theorem deny_timer_int {b : ByteArray} (cert : PairedImage.accept b = true)
    (s : XSt) (i : Bool) (u : Sys.X86Trap.St) (gf : Nat → Nat) :
    invoke b 32 true s i u gf = none := by
  unfold invoke
  rw [show lookup b 32 true = none from selected cert .timer true]; rfl

theorem delivers {b : ByteArray} (cert : PairedImage.accept b = true)
    (g : Gate) (s : XSt) (i : Bool) (u : Sys.X86Trap.St) (gf : Nat → Nat) :
    invoke b (vector g) (userInt g) s i u gf = runGate b s i g u gf := by
  unfold invoke
  rw [selected cert,ite_eq_right (show ¬ (userInt g && !userInt g) = true by cases g <;> decide)]
  rfl

theorem first {b : ByteArray} (cert : PairedImage.accept b = true)
    (g : Gate) (u : Sys.X86Trap.St) (cs : u.cs = 0x23) (top : 8*u.rsp0 = token false+16384)
    (gf : Nat → Nat) (trace service : Hook) :
    let s := BootImageEntry.prepare b
    let k := keep (vector g) (s.m.mem (token false+40)) (valid u.ss (8*u.rsp) u.rip)
    ∃ x y, invoke b (vector g) (userInt g) s false u gf = some x ∧ handler trace service x = some y ∧
      let a := BootCallSite.issue BootCallSite.service y
      abi (Low.view a) false k ∧ Low.WrappedEntry a ∧
      Hardware.SysVLeaf.entry (proj a (UInt64.ofNat BootCallSite.service.callee)) ∧
      ∀ j, (Low.view a).mem (slot j) = token j := by
  intro s k
  rw [delivers cert]
  exact BootGate.first cert g u cs top gf trace service

end FormLang.Architecture.BootIDT
