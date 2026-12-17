import FormLang.Stage2.HostPortGuestSave

/-! Select the guest base and limit, allocate the fresh 216-byte bank,
set RBP to its twelfth index, and initialize REP's three operands. -/
namespace FormLang.Stage2.HostPort.Invoke
open Artifact (Bytes)
open LinuxExec (State bank)
open LinuxSeed (verify address imageBase guestBase guestWords)

/-- At the REP instruction after i writes, or at CALL once i = 27. -/
structure Clearing {w : Window} (d : Deep w 248) (x : State) (start : Nat) (z : State) (i : Nat) : Prop where
  sp : (z.reg .rsp).toNat = w.sp-256+8
  bp : (z.reg .rbp).toNat = w.sp-256+8+96
  base : (z.reg .r15).toNat = guestBase
  limit : (z.reg .r14).toNat = guestWords
  df : z.df = false
  addr : (z.reg .rbx).toNat = imageBase+start
  keep12 : z.reg .r12 = x.reg .r12
  keep13 : z.reg .r13 = x.reg .r13
  saved : Saved d x z.mem
  zero : z.reg .rax = 0
  count : (z.reg .rcx).toNat = 27-i
  di : (z.reg .rdi).toNat = bank (w.sp-256) i
  cleared : ∀ r, r < i → d.window.word z.mem (bank (w.sp-256) r) = 0

variable {bs : Bytes} {w : Window} {x y : State} {start : Nat}

private def shifted (x : State) := alloc
  (((x.setFlags true false).set .r15 (UInt64.ofNat guestBase)).set .r14 (UInt64.ofNat guestWords)) 216

private theorem shift (ok : verify bs = true) (small : (x.reg .rdx).toNat < 20)
    (d : Deep w 248) (sp : (x.reg .rsp).toNat = w.sp-32) :
    Steps bs w.env 0x310 x 0x328 (shifted x) 5 ∧ ((shifted x).reg .rsp).toNat = w.sp-256+8 := by
  let a := x.setFlags true false
  let b := a.set .r15 (UInt64.ofNat guestBase)
  let c := b.set .r14 (UInt64.ofNat guestWords)
  constructor
  · refine .step (op := .cmp 32 20) (len := 3) (next := 0x313) (y := a) (fetched ok rfl) ?_ ?_
    · rw [tick,Dispatch.tick,Nat.mod_eq_of_lt (by omega : (x.reg .rdx).toNat < 2^32),
        decide_eq_true small,decide_eq_false (Nat.ne_of_lt small)]
    refine .step (op := .jae 12) (len := 2) (next := 0x315) (y := a) (fetched ok rfl) rfl ?_
    refine .step (op := .mov .r15 guestBase) (len := 6) (next := 0x31b) (y := b) (fetched ok rfl) rfl ?_
    refine .step (op := .mov .r14 guestWords) (len := 6) (next := 0x321) (y := c) (fetched ok rfl) rfl ?_
    exact one (op := .alloc 216) (len := 7) ok rfl rfl
  · have room := d.space
    have enough : (216 : UInt64) ≤ x.reg .rsp := by change 216 ≤ (x.reg .rsp).toNat; omega
    change (x.reg .rsp - 216).toNat = _
    rw [UInt64.toNat_sub_of_le _ _ enough,sp]
    change w.sp-32-216 = _; omega

private def primed (x : State) :=
  let a := x.set .rbp (x.reg .rsp + 96)
  let b := a.set .rdi (x.reg .rsp)
  ((b.set .rax 0).setFlags false true).set .rcx 27

private theorem prime (ok : verify bs = true) (x : State) (w : Window) :
    Steps bs w.env 0x328 x 0x337 (primed x) 4 := by
  let a := x.set .rbp (x.reg .rsp + 96)
  let b := a.set .rdi (x.reg .rsp)
  let c := (b.set .rax 0).setFlags false true
  refine .step (op := .leaBP 96) (len := 5) (next := 0x32d) (y := a) (fetched ok rfl) rfl ?_
  refine .step (op := .copySP) (len := 3) (next := 0x330) (y := b) (fetched ok rfl) rfl ?_
  refine .step (op := .zeroA) (len := 2) (next := 0x332) (y := c) (fetched ok rfl) rfl ?_
  exact one (op := .mov .rcx 27) (len := 5) ok rfl rfl

def route (x : State) := x.setFlags false (decide ((x.reg .rdx).toNat = 7))

theorem prologue (ok : verify bs = true) (d : Deep w 248) (sp : (x.reg .rsp).toNat = w.sp-8)
    (df : x.df = false) (hi : (x.reg .rdx).toNat < 20)
    (slot : address bs (x.reg .rdx).toNat = some (imageBase+start)) (fits : imageBase+start < 2^64) :
    ∃ z, Steps bs w.env 0x2f0 (route x) 0x337 z 17 ∧ Clearing d x start z 0 := by
  let a := (((route x).set .rbx (UInt64.ofNat (imageBase+start))).setFlags false false)
  have path : Steps bs w.env 0x2f0 (route x) 0x30b a 5 := select ok rfl hi slot fits
  obtain ⟨y,pushes,top,keep,dir,saved⟩ := save (x := a) ok d sp
  have small : (y.reg .rdx).toNat < 20 := by rw [keep .rdx (by decide)]; exact hi
  obtain ⟨lowered,bankSP⟩ := shift ok small d top
  have target : (y.reg .rbx).toNat = imageBase+start := by
    rw [keep .rbx (by decide)]; exact Nat.mod_eq_of_lt fits
  have base : ((shifted y).reg .rsp + 96).toNat = w.sp-256+8+96 := by
    rw [UInt64.toNat_add,bankSP]
    have := w.canonical
    exact Nat.mod_eq_of_lt (by omega : w.sp-256+8+96 < 2^64)
  exact ⟨_,path.trans (pushes.trans (lowered.trans (prime ok _ w))),bankSP,base,rfl,rfl,
    dir.trans df,target,keep .r12 (by decide),keep .r13 (by decide),
    ⟨saved.frame,saved.bp,saved.base,saved.limit⟩,rfl,rfl,bankSP,fun _ h => (Nat.not_lt_zero _ h).elim⟩

end FormLang.Stage2.HostPort.Invoke
