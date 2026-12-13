import FormLang.Backend.X64GuestLow

/-!
# Two output stores at the paired user return site

A deliberately narrow decoder for the two MOVs and the exit interrupt.
An effective-address temporary models disp8 and is removed immediately.
Assume a dirty writable user translation for this data page. An interrupt
between stores, the IDT, UART and supervisor execution are not modeled here.
-/
namespace FormLang.Backend.X64.Guest.Exit
open Sys.KBootPages Placement

def tail : List UInt8 := [0x49,0x89,4,0x24,0x49,0x89,0x54,0x24,8,0xcd,0x81]

def check (b : ByteArray) : Bool := (b.extract 0x19039 0x19044).data.toList == tail

inductive Op where
  | store (src disp : Nat)
  | interrupt (vector : Nat)
  deriving DecidableEq

def decode : List UInt8 → Option (Op × Nat)
  | 0x49 :: 0x89 :: 0x04 :: 0x24 :: _ => some (.store 0 0,4)
  | 0x49 :: 0x89 :: 0x54 :: 0x24 :: 8 :: _ => some (.store 2 8,5)
  | 0xcd :: 0x81 :: _ => some (.interrupt 129,2)
  | _ => none

theorem decoded {b} (ok : check b) :
    let code := (b.extract 0x19039 0x19044).data.toList
    decode code = some (.store 0 0,4) ∧ decode (code.drop 4) = some (.store 2 8,5) ∧
    decode (code.drop 9) = some (.interrupt 129,2) := by
  intro code
  rw [show code = tail from eq_of_beq ok]
  exact ⟨rfl,rfl,rfl⟩

def Writable (t : Tenant) (m : X86.MSt) : Prop :=
  m.cpl = 3 ∧ ∃ f, X86.look m.tlb (X86.pcid m) (X86.vpn (dataVA t)) = some f ∧
    X86.dBit f = true ∧ X86.allowed m true (X86.wBit f) (X86.uBit f) (X86.pkOf f) = true ∧
    X86.fr f = dataPA t

theorem translate {t m} (w : Writable t m) {i : Nat} (hi : i < 4096) :
    X86.xlate m (dataVA t + i) true = (some (dataPA t + i),m.tlb,0,m.mem) := by
  obtain ⟨_,f,look,d,ok,fr⟩ := w
  have bound : dataVA t + i < X86.KBASE := by cases t <;> simp [dataVA,slot,X86.KBASE] <;> omega
  have vpn : X86.vpn (dataVA t+i) = X86.vpn (dataVA t) := by
    cases t <;> simp [X86.vpn,dataVA,slot] <;> omega
  have off : (dataVA t+i)%4096 = i := by cases t <;> simp [dataVA,slot] <;> omega
  simp [X86.xlate,X86.hitOk,Nat.not_le.mpr bound,vpn,look,d,ok,fr,off]

def store (x : XSt) (src off : Nat) : XSt :=
  let u := exec1 (.st 16 src) (x.set 16 (x.r 12 + off))
  {u with m := {u.m with reg := x.m.reg}}

private theorem effect {t x} (w : Writable t (XSt.m x)) (ptr : x.r 12 = dataVA t)
    {src off} (reg : src ≠ 16) (small : off < 4096) :
    Writable t (store x src off).m ∧ (store x src off).m.mem =
      X86.upd x.m.mem (dataPA t + off) (x.r src) := by
  let a := x.set 16 (x.r 12 + off)
  have eq : a.m.reg 16 = dataVA t + off := by change a.r 16 = _; simp [a,ptr]
  have val : a.m.reg src = x.r src := by change a.r src = _; simp [a,reg]
  have tr := translate (m := a.m) (t := t) w small
  change Writable t { (x86 (.st 16 src) a).m with reg := x.m.reg } ∧
    (x86 (.st 16 src) a).m.mem = _
  simp only [x86,X86.step,eq,tr,val]
  exact ⟨w,rfl⟩

def publish (x : XSt) := store (store x 0 0) 2 8

theorem output {t x} (w : Writable t (XSt.m x)) (ptr : x.r 12 = dataVA t) :
    (publish x).m.mem (dataPA t) = x.r 0 ∧
    (publish x).m.mem (dataPA t+8) = x.r 2 ∧
    ∀ a, a ≠ dataPA t → a ≠ dataPA t+8 → (publish x).m.mem a = x.m.mem a := by
  obtain ⟨w',e⟩ := effect w ptr (src := 0) (off := 0) (by decide) (by decide)
  have second := (effect (x := store x 0 0) w' ptr (src := 2) (off := 8) (by decide) (by decide)).2
  have r : (store x 0 0).r 2 = x.r 2 := rfl
  unfold publish
  rw [second,e,r]
  simp [X86.upd]
  intro a h k; simp [h,k]

theorem peer_frame {t x} (w : Writable t (XSt.m x)) (ptr : x.r 12 = dataVA t)
    (a : Nat) (other : privateByte (peer t) a) : (publish x).m.mem a = x.m.mem a := by
  apply (output w ptr).2.2
  all_goals cases t <;> simp [privateByte,peer,root,dataPA] at * <;> omega

end FormLang.Backend.X64.Guest.Exit
