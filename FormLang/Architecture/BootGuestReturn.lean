import FormLang.Architecture.BootInterference
import FormLang.Backend.X64GuestResume

/-! A pause in the paired guest body. Register and flag preservation follow
from the linked interrupt save and POP/IRET sequence. The resumed user address
space and guest payload are separate obligations, not implied by a CPU frame. -/
namespace FormLang.Architecture.BootGuestReturn
open Backend.X64 Guest Guest.Resume BootInterrupt BootRestore Sys.X86Trap

/-- Model PC p follows the seven wrapped prologue instructions in form_invoke.
Use the linked guest VA, not the ELF offset or a fixed instruction width. -/
def address (p : Nat) := 0x200050 + bpos Invoke.program (7+p)

def AtPC (u : St) (x : XSt) (p : Nat) : Prop :=
  u.rip = address p ∧ u.cs = 0x23 ∧ p < guestProgram.dropLast.length ∧ 8*u.rsp = x.r RSP ∧
  (∀ r ∈ regs, u.gpr r = x.r r) ∧
  decide (u.rflags % 2 = 1) = x.cf ∧ decide (u.rflags / 64 % 2 = 1) = x.zf

/-- Use the returned GPRs and status bits, never those left by the handler. -/
def resume (v : St) (m : X86.MSt) : XSt :=
  {m := {m with reg := X86.upd v.gpr RSP (8*v.rsp)},
   cf := decide (v.rflags % 2 = 1), zf := decide (v.rflags / 64 % 2 = 1),
   df := decide (v.rflags / 1024 % 2 = 1)}

private theorem live_saved (p : Nat) (hp : p < 68) : ∀ r ∈ live (Int.ofNat p), r ∈ regs := by
  have check : ∀ k : Fin 68, ∀ r ∈ live (Int.ofNat k.val), r ∈ regs := by decide +kernel
  exact check ⟨p,hp⟩

private theorem pc_bound (p : Nat) : canonical (address p) := by
  have small : (Invoke.program.map blen).sum < 4096 := by decide +kernel
  have le : bpos Invoke.program (7+p) ≤ (Invoke.program.map blen).sum := by
    have h := List.take_append_drop (7+p) Invoke.program
    have sum := congrArg (fun l => (l.map blen).sum) h
    simp only [List.map_append,List.sum_append] at sum
    unfold bpos; omega
  left; unfold address; omega

/-- The standalone guest has a sentinel RET. Exclude that sentinel: the
linked function continues with the two-register return sequence instead. -/
theorem instruction {b : ByteArray} (cert : PairedImage.accept b = true)
    (p : Nat) (hp : p < guestProgram.dropLast.length) :
    ∃ i, fetchX guestProgram p = some i ∧
      dec (((b.extract 0x19050 (0x19050+370)).data.toList.map UInt8.toNat).drop
        (address p - 0x200050)) = some (withRel (relAt Invoke.program (7+p) i) i,blen i) := by
  have size : 7+p < Invoke.program.length := by
    change p < 68 at hp
    change 7+p < 84
    omega
  have idx : Invoke.program[7+p] = guestProgram.dropLast[p] := by
    have all : Invoke.program = pro 0 ++ (guestProgram.dropLast ++ (Invoke.suffix ++ [.ret])) := rfl
    simp only [all,List.getElem_append_right (show (pro 0).length ≤ 7+p from Nat.le_add_right 7 p),
      show (pro 0).length = 7 from rfl,Nat.add_sub_cancel_left,List.getElem_append_left hp]
  refine ⟨Invoke.program[7+p],?_,?_⟩
  · rw [idx]
    have len : p < guestProgram.length := by rw [List.length_dropLast] at hp; omega
    simp [fetchX,List.getElem?_eq_getElem len,List.getElem_dropLast]
  · rw [(PairedService.linked cert).1,address,Nat.add_sub_cancel_left]
    simpa only [List.toList_toArray] using (Invoke.decoded.2 _ size).1

private theorem restored {u v : St} {x : XSt} {p : Nat} (start : AtPC u x p)
    (gr : ∀ r ∈ regs, v.gpr r = u.gpr r) (ip : v.rip = u.rip)
    (fl : v.rflags = u.rflags) (sp : v.rsp = u.rsp) (m : X86.MSt) :
    v.rip = address p ∧ (resume v m).r RSP = x.r RSP ∧ Frame p x (resume v m) := by
  obtain ⟨rip,_,hp,rsp,reg,cf,zf⟩ := start
  refine ⟨ip.trans rip,?_,?_,?_,?_⟩
  · change 8*v.rsp = _; rw [sp,rsp]
  · intro r hr
    have saved := live_saved p hp r hr
    have ne : r ≠ RSP := (by decide : ∀ j ∈ regs, j ≠ RSP) r saved
    exact (reg r saved).symm.trans ((gr r saved).symm.trans (ite_eq_right ne).symm)
  · intro _; simp only [resume,fl,cf]
  · intro _; simp only [resume,fl,zf]

/-- For an admitted first job, any finite interval covered by the supervisor
interference relation yields an actual guest pause at the original byte RIP.
This includes polling branches that depend on saved ZF and CMOVB on saved CF. -/
theorem pause {b : ByteArray} (cert : PairedImage.accept b = true)
    {u : St} {x : XSt} {p : Nat} (start : AtPC u x p) (gf : Nat → Nat) :
    let s := BootImageEntry.prepare b
    ∃ r irq, BootTSS.launch b = some r ∧
      BootIDT.invoke b 32 false s false (BootTSS.setStack r u) gf = some irq ∧
      ∀ z, Interval false (save irq) z → ∀ scratch,
      ∃ v, execute b (view z false scratch) = some v ∧ v.rip = address p ∧ cpl v = 3 ∧
        ∀ m, (resume v m).r RSP = x.r RSP ∧ Frame p x (resume v m) := by
  have ip : canonical u.rip := start.1.symm ▸ pc_bound p
  obtain ⟨r,irq,launch,gate,ok⟩ := interrupted cert u .timer gf start.2.1 ip
  refine ⟨r,irq,launch,gate,?_⟩
  intro z interval scratch
  obtain ⟨v,run,g,rip,_,flags,sp,_,priv⟩ := ok z interval scratch
  exact ⟨v,run,rip.trans start.1,priv,fun m => (restored start g rip flags sp m).2⟩

/-- The remaining obligations after the interrupt are the translation and
payload of the resumed address space. The caller need not supply a Frame,
a saved-flags invariant, a restored RIP or a guest simulation. -/
theorem pause_trace {b : ByteArray} (cert : PairedImage.accept b = true)
    {u : St} {x : XSt} {p : Nat} (start : AtPC u x p) (gf : Nat → Nat) :
    let s := BootImageEntry.prepare b
    ∃ r irq, BootTSS.launch b = some r ∧
      BootIDT.invoke b 32 false s false (BootTSS.setStack r u) gf = some irq ∧
      ∀ z, Interval false (save irq) z → ∀ scratch,
      ∃ v i, execute b (view z false scratch) = some v ∧ v.rip = address p ∧ cpl v = 3 ∧
        fetchX guestProgram p = some i ∧
        dec (((b.extract 0x19050 (0x19050+370)).data.toList.map UInt8.toNat).drop
          (v.rip - 0x200050)) = some (withRel (relAt Invoke.program (7+p) i) i,blen i) ∧
        ∀ (m : X86.MSt) n, Guest.Low.Hit .a m →
          (∀ j, j < n → x.m.mem (Placement.dataPA .a + 24 + 8*j) =
            m.mem (Placement.dataPA .a + 24 + 8*j)) →
          (resume v m).r RSP = x.r RSP ∧ Guest.Resume.Trace .a n p x p (resume v m) 0 := by
  obtain ⟨r,irq,launch,gate,post⟩ := pause cert start gf
  obtain ⟨i,fetch,decode⟩ := instruction cert p start.2.2.1
  refine ⟨r,irq,launch,gate,?_⟩
  intro z interval scratch
  obtain ⟨v,run,rip,priv,same⟩ := post z interval scratch
  refine ⟨v,i,run,rip,priv,fetch,by rw [rip]; exact decode,?_⟩
  intro m n hit words
  exact ⟨(same m).1,.pause ⟨(same m).2,hit,words⟩ .refl⟩

end FormLang.Architecture.BootGuestReturn
