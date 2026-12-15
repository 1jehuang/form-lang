import FormLang.Architecture.ServicePilotIDT

/-! The resident temporarily replaces the timer entry, not the IDTR. As in
`BootIDT`, project the successful four MOVW stores of `gate` (Intel SDM
325462 rev. 084, Vol. 3A §6.12, §6.14). Assume the linked ELF load at the
specified addresses, the installed IDT, one CPU and no competing writes.
This checks the transfer sites, not whether C reaches either CALL. -/
namespace FormLang.Architecture.ServiceResidentIdle
open BootIDT
open Sys.KBootPages (le)

/-- `resident_idle` at 0x1005f9. Both branches are backwards, to `gate`. -/
def idleBytes : ByteArray := ⟨#[
  0xbf,0,0x22,0x10,0, 0xb8,0x3d,6,0x10,0, 0xba,0,0x8e,0,0, 0xe8,0x18,0xfb,0xff,0xff,
  0xfb,0xf4,0xfa,
  0xbf,0,0x22,0x10,0, 0xb8,0x23,2,0x10,0, 0xba,0,0x8e,0,0, 0xe9,1,0xfb,0xff,0xff]⟩

def tickBytes : ByteArray := ⟨#[0xb0,0x20,0xe6,0x20,0x48,0xcf]⟩

def check (b : ByteArray) : Bool :=
  b.extract 0x15f9 0x1624 == idleBytes && b.extract 0x163d 0x1643 == tickBytes &&
  b.extract 0x18124 0x18129 == (⟨#[0xe8,0xd0,0x24,0xfe,0xff]⟩ : ByteArray) &&
  b.extract 0x1847f 0x18484 == (⟨#[0xe8,0x75,0x21,0xfe,0xff]⟩ : ByteArray)

/-- Relative transfer at offset `i` in a pinned fragment loaded at `pc`. -/
def rel32 (c : ByteArray) (pc i : Nat) : Nat :=
  let d := le c (i+1) 4
  if d < 2^31 then pc+i+5+d else pc+i+5+d-2^32

structure Site where
  slot : Nat
  handler : Nat
  flags : Nat
  target : Nat
  ret : Option Nat
  deriving DecidableEq

/-- MOV EDI / EAX / EDX followed by CALL or tail JMP. The exact template
is checked before using this projection. Only CALL pushes the next PC. -/
def site (b : ByteArray) (i : Nat) : Site :=
  let c := b.extract 0x15f9 0x1624
  ⟨le c (i+1) 4, le c (i+6) 4, le c (i+11) 4, rel32 c 0x1005f9 (i+15),
    if c[i+15]? == some 0xe8 then some (0x1005f9+i+20) else none⟩

def Site.apply (s : Site) (m : Table) := write m s.slot s.handler s.flags

def installed (b : ByteArray) := built b (b.extract 0x107d 0x10c9)
def asleep (b : ByteArray) := (site b 0).apply (installed b)
def restored (b : ByteArray) := (site b 23).apply (asleep b)
def route (b : ByteArray) := select (b.extract 0x20ae 0x20b8)

structure Linked (b : ByteArray) : Prop where
  reader : rel32 (b.extract 0x18124 0x18129) 0x11e124 0 = 0x1005f9
  main : rel32 (b.extract 0x1847f 0x18484) 0x11e47f 0 = 0x1005f9
  writer : b.extract 0x1125 0x113e = PairedImage.gateWriter
  arm : site b 0 = ⟨0x102200,0x10063d,0x8e00,0x100125,some 0x10060d⟩
  wait : (b.extract 0x15f9 0x1624).extract 20 23 = (⟨#[0xfb,0xf4,0xfa]⟩ : ByteArray)
  disarm : site b 23 = ⟨0x102200,0x100223,0x8e00,0x100125,none⟩
  tick : b.extract 0x163d 0x1643 = tickBytes

variable {b : ByteArray}

theorem linked (ok : check b) (idt : ServicePilotIDT.check b) : Linked b := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  simp only [ServicePilotIDT.check,Bool.and_eq_true,beq_iff_eq] at idt
  obtain ⟨⟨⟨body,tick⟩,reader⟩,main⟩ := ok
  refine ⟨?_,?_,idt.1.1.1.1.1.2,?_,?_,?_,tick⟩
  all_goals simp only [site,body,reader,main]; decide +kernel

private theorem boot (idt : ServicePilotIDT.check b) :
    b.extract 0x20ae 0x20b8 = PairedImage.idtr ∧
    installed b 0x102200 = ⟨0x223,8,0x8e00,16,0⟩ := by
  simp only [ServicePilotIDT.check,Bool.and_eq_true,beq_iff_eq] at idt
  obtain ⟨⟨⟨⟨⟨⟨setup,_⟩,idtr⟩,t⟩,y⟩,e⟩,_⟩ := idt
  refine ⟨idtr,?_⟩
  unfold installed
  rw [setup]
  exact desc_of_sites ServicePilotIDT.setup (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) t y e .timer

private theorem guarded (test : Bool) (h : test) (answer : Option Nat) :
    answer = (do guard test; answer) := by rw [h]; rfl

structure Swap (b : ByteArray) : Prop where
  links : Linked b
  only : ∀ p, p ≠ 0x102200 → asleep b p = installed b p
  idleGate : asleep b 0x102200 = ⟨0x63d,8,0x8e00,16,0⟩
  idleTimer : route b (asleep b) 32 false = some 0x10063d
  idleDeny : route b (asleep b) 32 true = none
  same : restored b = installed b
  original : ∀ v sw, route b (restored b) v sw = ServicePilotIDT.target b v sw
  userTimer : route b (restored b) 32 false = some 0x100223
  userDeny : route b (restored b) 32 true = none

/-- Equality of whole tables, including unknown entries. At neither point
can a ring-3 software INT 32 select the hardware-only interrupt gate. -/
theorem swap (ok : check b) (idt : ServicePilotIDT.check b) : Swap b := by
  have l := linked ok idt
  obtain ⟨idtr,d⟩ := boot idt
  have arm : asleep b = write (installed b) 0x102200 0x10063d 0x8e00 := by
    unfold asleep; rw [l.arm]; rfl
  have only (p : Nat) (ne : p ≠ 0x102200) : asleep b p = installed b p := by
    rw [arm,write,ite_eq_right ne]
  have gate : asleep b 0x102200 = ⟨0x63d,8,0x8e00,16,0⟩ := by
    rw [arm,write,ite_eq_left rfl,d]
  have idle (sw : Bool) : route b (asleep b) 32 sw = if sw then none else some 0x10063d := by
    unfold route select
    rw [idtr,show le PairedImage.idtr 2 8 + 16*32 = 0x102200 by decide +kernel,gate]
    cases sw <;> decide +kernel
  have same : restored b = installed b := by
    unfold restored
    rw [l.disarm]
    funext p
    change write (asleep b) 0x102200 0x100223 0x8e00 p = _
    by_cases h : p = 0x102200
    · subst p; rw [write,ite_eq_left rfl,gate,d]
    · rw [write,ite_eq_right h,only p h]
  have orig (v : Nat) (sw : Bool) : route b (restored b) v sw = ServicePilotIDT.target b v sw := by
    rw [same]
    exact guarded _ idt (route b (installed b) v sw)
  refine ⟨l,only,gate,idle false,idle true,same,orig,?_,?_⟩
  · rw [orig]; exact ServicePilotIDT.selected idt .timer false
  · rw [orig]; exact ServicePilotIDT.selected idt .timer true

#print axioms linked
#print axioms swap

end FormLang.Architecture.ServiceResidentIdle
