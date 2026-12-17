import FormLang.Stage2.LinuxStartDriverBytes
import FormLang.Stage2.HostPortNestedStart

/-!
# CLI launch at the real table entry for slot 22

`w.sp` is the process stack pointer at 0x15a. There is no port request,
outer return-address assumption, initial register bank or command-page
precondition. The caller's real CALL uses `Stack w`. The save slots,
27 homes, indirect CALL and possible dispatch slot use `Deep w 256`.
-/
namespace FormLang.Stage2.LinuxStart.Driver
open Artifact (Bytes)
open Hardware MemoryAccess HostPort
open LinuxExec (State)
open LinuxSeed (verify address imageBase hostBase hostWords extract)

variable {bs : Bytes} {w : Window} {x a : State} {d : Deep w 256} {pc : Nat}

/-- State after MOV EDX and the relative CALL. The return address goes
below the process stack, not in any abstract Form register or word. -/
def called (w : Window) (x : State) : State :=
  {(x.set .rdx 22).set .rsp (x.reg .rsp - 8) with
    mem := w.put x.mem (w.sp-8) (imageBase+0x164)}

private theorem top (stack : Stack w) (sp : (x.reg .rsp).toNat = w.sp) :
    (x.reg .rsp - 8).toNat = w.sp-8 := by
  have room := stack.room
  unfold hostBase hostWords at room
  have le : (8 : UInt64) ≤ x.reg .rsp := by change 8 ≤ (x.reg .rsp).toNat; omega
  rw [UInt64.toNat_sub_of_le _ _ le,sp]; rfl

private theorem push (stack : Stack w) (sp : (x.reg .rsp).toNat = w.sp) :
    call w.env 0x15f (x.set .rdx 22) 0x18c = some (0x2f0,called w x) := by
  unfold call
  change ((MemoryAccess.store w.env x.mem (x.reg .rsp - 8).toNat 8 (imageBase+0x164)).toOption.bind _) = _
  rw [top stack sp,MemoryAccess.store,stack.write]
  rfl

structure Start (bs : Bytes) {w : Window} (d : Deep w 256) (x : State) (pc : Nat) (a : State) : Prop
    extends Nested.Entered d (called w x) a where
  outer : Stack w
  sp : (x.reg .rsp).toNat = w.sp
  base : (x.reg .r15).toNat = hostBase
  command : Move bs w.env 0x15a x 0x15f (x.set .rdx 22)
  call : ∃ disp, fetchCall bs 0x15f = some disp ∧
    HostPort.call w.env 0x15f (x.set .rdx 22) disp = some (0x2f0,called w x)
  target : ∃ code, Installed bs 22 pc code
  launch : Invoke.Steps bs w.env 0x2f0 (called w x) pc a 43

/-- The verified module table supplies the selected address. In particular
no intended branch, installed code or initial RDX value is a hypothesis. -/
theorem start (ok : verify bs = true) (stack : Stack w) (d : Deep w 256)
    (sp : (x.reg .rsp).toNat = w.sp) (base : (x.reg .r15).toNat = hostBase)
    (limit : (x.reg .r14).toNat = hostWords) (df : x.df = false) :
    ∃ pc a, Start bs d x pc a := by
  obtain ⟨pc,code,g⟩ := Nested.resolve_host (id := 22) ok (by decide) (by decide)
  obtain ⟨y,first,init⟩ := Nested.launch_prologue (x := called w x) d.frame g (by decide)
    rfl (top stack sp) base limit df
  obtain ⟨z,writes,ready⟩ := init.clear ok (by decide)
  obtain ⟨a,enter,entered⟩ := Nested.Clearing.enter (d := d) ready ok
  have pin := pins ok
  exact ⟨pc,a,entered,stack,sp,base,⟨_,pin.command,rfl⟩,⟨_,pin.call,push stack sp⟩,
    ⟨code,g⟩,first.trans (writes.trans enter)⟩

namespace Start

theorem verified (h : Start bs d x pc a) : verify bs = true := by
  obtain ⟨_,g⟩ := h.target; exact g.verified

theorem slot (h : Start bs d x pc a) : address bs 22 = some (imageBase+pc) := by
  obtain ⟨_,g⟩ := h.target; exact g.address

theorem install {code : List Isa.Instr} (h : Start bs d x pc a)
    (get : extract bs 22 = some code) : Installed bs 22 pc code := by
  obtain ⟨j,g⟩ := installed h.verified (by decide) get
  have eq := Nat.add_left_cancel (Option.some.inj (h.slot.symm.trans g.address))
  rw [eq]; exact g

theorem unique {other b} (h : Start bs d x pc a) (alt : Start bs d x other b) :
    pc = other ∧ a = b := h.launch.unique alt.launch

theorem stack (_h : Start bs d x pc a) : Stack d.host := d.host_stack

/-- All writes, including the first return word, miss the full host RAM.
The input is the physical pre-CALL view, not an arbitrary logical array. -/
theorem mapped (h : Start bs d x pc a) : Mapped d.host a.mem (view w x).mem := by
  apply d.host_mapped.mpr
  intro i hi
  refine (word_eq (w := w) ?_).trans (w.disjoint (h.outer.ram i hi) x.mem (imageBase+0x164))
  exact fun p hp => h.saved.frame p (fun both => both.2 i hi hp)

theorem rel (h : Start bs d x pc a) : Rel d.host a ⟨fun _ => 0,(view w x).mem⟩ a :=
  ⟨h.entry,h.fresh,h.mapped,fun _ _ => rfl,fun _ _ => rfl⟩

/-- The exact pushed RIP recovered from translated bytes. -/
theorem resume (h : Start bs d x pc a) : w.word (called w x).mem (w.sp-8) = imageBase+0x164 := by
  have len := ((resolve_ok_iff ..).mp h.outer.read).1
  change w.word (w.put x.mem (w.sp-8) (imageBase+0x164)) (w.sp-8) = _
  rw [LinuxExec.Window.word,LinuxExec.Window.put,YmmMemory.decode_encode _ _ _ h.outer.distinct,len]
  rfl

end Start
end FormLang.Stage2.LinuxStart.Driver
