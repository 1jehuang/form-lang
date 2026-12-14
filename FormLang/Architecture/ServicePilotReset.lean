import FormLang.Architecture.BootCallSite
import FormLang.Backend.X64ResetLow

/-! Pilot terminal path from 0x10057b to the reset RET. Assume the preceding
checks passed, identity-mapped operand reads and successful sequential fetch.
Project MOV, SUB and SHR to arguments and preserved registers. CALL and the
reset through its final POP use the low-address backend. The stack is the
suspended supervisor's, not the job stack used by the paired proof. -/
namespace FormLang.Architecture.ServicePilotReset
open Backend.X64 Backend.X64.Scrub Backend.X64.Scrub.Low
open Dispatch.Low (Hit)

def setup : ByteArray := ⟨#[
  0x4c,0x8b,0x64,0x24,0x78,0x4c,0x8b,0x6c,0x24,0x60,
  0x48,0x8b,0x24,0x25,0x10,0x70,0x11,0,0x48,0x83,0xec,8,
  0xbf,0,0x70,0x10,0,0x48,0xc1,0xef,3,0xbe,0,4,0,0,0xe8,0x1c,1,0,0]⟩

def check (b : ByteArray) := b.extract 0x157b 0x15a4 == setup &&
  b.extract 0x16c0 0x1724 == (⟨resetBytes.toArray⟩ : ByteArray)

theorem linked {b : ByteArray} (ok : check b) :
    0x1005a4 + Sys.KBootPages.le (b.extract 0x157b 0x15a4) 37 4 = 0x1006c0 ∧
    encodeAll reset = .ok (b.extract 0x16c0 0x1724) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  rw [ok.1,ok.2]; exact ⟨by decide +kernel,reset_encodeAll⟩

def suspended (x : XSt) := x.m.mem 0x117010

def args (x : XSt) :=
  let a := (x.set 12 (x.m.mem (x.r RSP+120))).set 13 (x.m.mem (x.r RSP+96))
  ((a.set RSP (suspended x-8)).set 7 (0x107000/8)).set 6 1024

def enter (x : XSt) := BootCallSite.call (args x) 0x1005a4

structure Ready (x : XSt) : Prop where
  service : x.r RSP = 0x10cf48
  room : 0x117020 + 64 ≤ suspended x
  limit : suspended x + 56 ≤ 0x11b020
  align : suspended x % 16 = 8
  data : ∀ i, i < 1024 → Hit x.m (0x107000 + 8*i) true
  slots : ∀ a, suspended x-64 ≤ a → a ≤ suspended x-16 → ∀ w, Hit x.m a w

/-- The CALL word and all six reset saves fit below the suspended caller. -/
theorem enter_stack {x : XSt} (h : Ready x) :
    StackCall (suspended x-16) .a (enter x) ∧
    (enter x).m.mem = X86.upd x.m.mem (suspended x-16) 0x1005a4 ∧
    (enter x).r 12 = x.m.mem (0x10cf50+112) ∧ (enter x).r 13 = x.m.mem (0x10cf50+88) ∧
    Dispatch.Low.Stable x (enter x) ∧ (enter x).df = x.df := by
  have sp : (args x).r RSP - 8 = suspended x-16 := by
    change suspended x-8-8 = _; omega
  have hit : Hit (args x).m ((args x).r RSP-8) true := by
    rw [sp]; exact h.slots _ (by omega) (by omega) _
  obtain ⟨ptr,regs,df,mem,stable⟩ := BootCallSite.call_step (args x) 0x1005a4 hit
  rw [sp] at ptr mem
  unfold enter
  refine ⟨⟨(regs 7 (by decide)).trans rfl,(regs 6 (by decide)).trans rfl,ptr,?_,?_⟩,mem,?_,?_,⟨stable.tlb,stable.cr3,stable.cpl,stable.smap,stable.ac,stable.pkru⟩,df⟩
  · intro i hi
    apply stable.hit
    rw [show 8*(first .a+i) = 0x107000+8*i by rw [Nat.mul_add]; rfl]
    exact h.data i hi
  · intro a lo hi w
    exact stable.hit (h.slots _ (by omega) (by omega) w)
  · rw [regs 12 (by decide)]
    change x.m.mem (x.r RSP+120) = _; rw [h.service]
  · rw [regs 13 (by decide)]
    change x.m.mem (x.r RSP+96) = _; rw [h.service]

private theorem cleared_bytes {x y : XSt} {top : Nat} (r : StackResult top .a x y)
    (a : Nat) (lo : 0x107000 ≤ a) (hi : a < 0x109000) : byte y a = 0 := by
  have base : first .a = 0x107000/8 := rfl
  have e := r.clear (a/8-first .a) (by omega)
  rw [show 8*(first .a+(a/8-first .a)) = cell a by unfold cell; omega] at e
  simp [byte,e,Isa.getB]

/-- Every arena byte is zero. The reset RET still points to the scan, the
result pair survives, and the caller continuation above the saves is intact. -/
theorem execute {b : ByteArray} (ok : check b) {x : XSt} (h : Ready x) :
    encodeAll reset = .ok (b.extract 0x16c0 0x1724) ∧
    ∃ y, XSteps reset 0 (enter x) 28 y 11283 ∧ fetchX reset 28 = some .ret ∧
      y.r RSP = suspended x-16 ∧ y.m.mem (y.r RSP) = 0x1005a4 ∧
      y.r 12 = x.m.mem (0x10cf50+112) ∧ y.r 13 = x.m.mem (0x10cf50+88) ∧
      (∀ a, 0x107000 ≤ a → a < 0x109000 → byte y a = 0) ∧
      (∀ a, suspended x ≤ a → y.m.mem a = x.m.mem a) ∧
      StackResult (suspended x-16) .a (enter x) y := by
  obtain ⟨c,mem,r12,r13,_,_⟩ := enter_stack h
  have room := h.room
  have sep : 8*(first .a+1024) ≤ suspended x-16-48 := by
    change 0x109000 ≤ _; omega
  have big : 48 ≤ suspended x-16 := by clear c mem r12 r13 sep; omega
  obtain ⟨y,run,ret,r⟩ := wrapped_at c big sep
  refine ⟨(linked ok).2,y,run,ret,r.sp,?_,(r.savedRegs 12 (by decide)).trans r12,
    (r.savedRegs 13 (by decide)).trans r13,?_,?_,r⟩
  · rw [r.sp,r.frame _ (.inr (Nat.le_refl _)) (by intro i hi; omega),mem]
    simp [X86.upd]
  · exact cleared_bytes r
  · intro a ha
    rw [r.frame a (.inr (Nat.le_trans (Nat.sub_le _ _) ha)) (by intro i hi; omega),mem]
    exact ite_eq_right (by omega)

open Sys.KBootPages (le)

def initialCheck (b : ByteArray) :=
  b.extract 0x1116 0x111b == (⟨#[0xe8,0x68,2,0,0]⟩ : ByteArray) &&
  b.extract 0x1383 0x13a7 == (⟨#[
    0xbc,0x20,0xb0,0x11,0,0x48,0xc7,4,0x25,0,0x30,0x11,0,0,0,0,0,
    0xbf,0,0x70,0x10,0,0x48,0xc1,0xef,3,0xbe,0,4,0,0,0xe8,0x19,3,0,0]⟩ : ByteArray)

theorem initial_sites {b : ByteArray} (ok : initialCheck b) :
    let c := b.extract 0x1383 0x13a7
    0x10011b + le (b.extract 0x1116 0x111b) 1 4 = 0x100383 ∧
    le c 1 4 = 0x11b020 ∧ le c 9 4 = 0x113000 ∧ le c 13 4 = 0 ∧
    le c 18 4 / 2^(le c 25 1) = first .a ∧ le c 27 4 = 1024 ∧
    0x1003a7 + le c 32 4 = 0x1006c0 := by
  simp only [initialCheck,Bool.and_eq_true,beq_iff_eq] at ok
  simp only [ok.1,ok.2]; decide +kernel

/-- Projection at entry to start_service. The previous CALL has already
written its return word on the boot stack. The pilot never returns to it.
Model the successful job-B token store and fresh fixed stack explicitly. -/
def initialArgs (x : XSt) : XSt :=
  let y := ((x.set RSP 0x11b020).set 7 (0x107000/8)).set 6 1024
  { y with m := { y.m with mem := X86.upd x.m.mem 0x113000 0 }, cf := false, zf := false }

def initialCall (x : XSt) := BootCallSite.call (initialArgs x) 0x1003a7

theorem initial_reset {b : ByteArray} (ok : check b) (start : initialCheck b) (x : XSt)
    (data : ∀ i, i < 1024 → Hit x.m (0x107000 + 8*i) true)
    (slots : ∀ a, 0x11afe8 ≤ a → a ≤ 0x11b018 → ∀ w, Hit x.m a w) :
    0x1003a7 + le (b.extract 0x1383 0x13a7) 32 4 = 0x1006c0 ∧
    encodeAll reset = .ok (b.extract 0x16c0 0x1724) ∧
    ∃ y, XSteps reset 0 (initialCall x) 28 y 11283 ∧ fetchX reset 28 = some .ret ∧
      y.r RSP = 0x11b018 ∧ y.m.mem (y.r RSP) = 0x1003a7 ∧ y.m.mem 0x113000 = 0 ∧
      (∀ a, 0x107000 ≤ a → a < 0x109000 → byte y a = 0) ∧
      (∀ a, 0x11b020 ≤ a → y.m.mem a = x.m.mem a) := by
  obtain ⟨ptr,regs,_,mem,stable⟩ := BootCallSite.call_step (initialArgs x) 0x1003a7
    (slots 0x11b018 (by decide) (by decide) true)
  have c : StackCall 0x11b018 .a (initialCall x) := by
    refine ⟨(regs 7 (by decide)).trans rfl,(regs 6 (by decide)).trans rfl,ptr,?_,?_⟩
    · intro i hi
      apply stable.hit
      rw [show 8*(first .a+i) = 0x107000+8*i by rw [Nat.mul_add]; rfl]
      exact data i hi
    · intro a lo hi w
      exact stable.hit (slots a lo (Nat.le_of_lt hi) w)
  obtain ⟨y,run,ret,r⟩ := wrapped_at c (by decide) (by decide)
  change (initialCall x).m.mem = X86.upd (X86.upd x.m.mem 0x113000 0) 0x11b018 0x1003a7 at mem
  have base : first .a = 0x107000/8 := rfl
  refine ⟨(initial_sites start).2.2.2.2.2.2,(linked ok).2,y,run,ret,r.sp,?_,?_,?_,?_⟩
  · rw [r.sp,r.frame _ (.inr (Nat.le_refl _)) (by intro i hi; omega),mem]; rfl
  · rw [r.frame _ (.inl (by decide)) (by intro i hi; omega),mem]; rfl
  · exact cleared_bytes r
  · intro a ha
    rw [r.frame a (.inr (by omega)) (by intro i hi; omega),mem]
    simp [X86.upd,show a ≠ 0x11b018 by omega,show a ≠ 0x113000 by omega]

end FormLang.Architecture.ServicePilotReset
