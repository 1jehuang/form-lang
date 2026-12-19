import FormLang.Stage2.HostPortSteps

/-!
# From the taken dispatch path back to the next caller slot

The input relation is just the state after the store, CMP and untaken JNE.
CALL must really write the extra stack word. RET must really load it from
the reply's physical memory. The proof works for *every* allowed clobber,
not only the witness used for existence of a physical realization.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open Hardware MemoryAccess LinuxSeed
open LinuxExec (State bank Block returnIP)
open SimdGuest.Host (lower)

structure Sent (w : Window) (initial : State) (s : Isa.MSt) (ev : Event) (x : State) : Prop
    extends Rel w initial {s with mem := ev.before} x where
  issued : ev.before 9999 = ev.command
  rax : (x.reg .rax).toNat = 9999
  rdx : (x.reg .rdx).toNat = ev.command
  cf : x.cf = false
  zf : x.zf = true

def push (w : Window) (ip : Nat) (x : State) : State :=
  {x.set .rsp (x.reg .rsp - 8) with mem := w.put x.mem (w.sp-8) (imageBase + (ip+36))}

def pop (x : State) := x.set .rsp (x.reg .rsp + 8)

variable {bs : Bytes} {w : Window} {ip exit : Nat} {initial x y : State} {s : Isa.MSt}
  {ev : Event} {service : Service} {history : List Event}

theorem Site.small (h : Site bs ip) : imageBase + (ip+36) < 2^64 := by
  have := h.hi; unfold imageBase; omega

theorem Stack.sub (stack : Stack w) (h : Entry w x) :
    (x.reg .rsp - 8).toNat = w.sp - 8 := by
  have room := stack.room
  unfold hostBase hostWords at room
  have le : (8 : UInt64) ≤ x.reg .rsp := by
    change 8 ≤ (x.reg .rsp).toNat
    rw [h.sp]; omega
  rw [UInt64.toNat_sub_of_le _ _ le,h.sp]; rfl

theorem Sent.called (h : Sent w initial s ev x) (stack : Stack w) (site : Site bs ip) :
    ∃ d, fetchCall bs (ip+31) = some d ∧
      call w.env (ip+31) x d = some (0x180,push w ip x) := by
  refine ⟨_,site.decoded.1,?_⟩
  have store : MemoryAccess.store w.env x.mem (x.reg .rsp - 8).toNat 8
      (UInt64.ofNat (imageBase + (ip+36))).toNat = .ok (push w ip x).mem := by
    rw [stack.sub h.toEntry,UInt64.toNat_ofNat',Nat.mod_eq_of_lt site.small,
      MemoryAccess.store,stack.write]; rfl
  unfold call
  change ((MemoryAccess.store w.env x.mem (x.reg .rsp - 8).toNat 8
    (UInt64.ofNat (imageBase + (ip+36))).toNat).toOption.bind _) = _
  rw [store]
  simp only [Except.toOption,Option.bind]
  apply LinuxExec.jump_eq
  omega

theorem Sent.request (h : Sent w initial s ev x) (stack : Stack w) (site : Site bs ip) :
    Request bs w ev ip (push w ip x) := by
  refine ⟨site,?_,h.issued,h.rax,h.rdx,h.cf,h.zf,h.df,h.bp,h.base,h.limit,
    stack.sub h.toEntry,?_,?_⟩
  · intro a ha
    exact (w.disjoint (stack.ram a ha) _ _).trans (h.ram a ha)
  · have len := ((resolve_ok_iff ..).mp stack.read).1
    change w.word (w.put x.mem (w.sp-8) (imageBase + (ip+36))) (w.sp-8) = _
    rw [LinuxExec.Window.word,LinuxExec.Window.put,YmmMemory.decode_encode _ _ _ stack.distinct,
      len,Nat.mod_eq_of_lt site.small]
  · exact (w.disjoint stack.stack _ _).trans h.ret

/-- The service cannot prescribe the caller program counter. Fetch the
appropriate C3 and run LinuxExec's existing near-return semantics. -/
theorem Request.ret (h : Request bs w ev ip x) (stack : Stack w) (effect : Effect w x ev y)
    (code : Block bs exit [.ret]) : LinuxExec.Steps bs w.env exit y (ip+36) (pop y) 1 := by
  have read : MemoryAccess.load w.env y.mem (y.reg .rsp).toNat 8 = .ok (imageBase + (ip+36)) := by
    rw [effect.sp,h.sp,MemoryAccess.load,stack.read,← h.resume,← effect.resume stack]; rfl
  have finish : SysVLeaf.finish (y.sys exit) (y.reg .rax) (UInt64.ofNat (imageBase + (ip+36))) =
      (pop y).sys (ip+36) := by
    unfold SysVLeaf.finish State.sys
    congr 1
    funext r; cases r <;> rfl
  have back : X86Leaf.returnValue w.env y.mem (y.sys exit) (y.reg .rax) =
      .ok ((pop y).sys (ip+36)) := by
    rw [← finish, X86Leaf.returnValue]
    change MemoryAccess.load w.env y.mem ((y.sys exit).reg .rsp).toNat 8 = _ at read
    rw [read]; rfl
  have rip : (UInt64.ofNat (imageBase + (ip+36))).toNat = imageBase + (ip+36) :=
    Nat.mod_eq_of_lt h.site.small
  apply code.one
  simp only [LinuxExec.tick,back]
  simp only [Except.toOption,Bind.bind,Option.bind,State.sys,rip,
    Nat.le_add_right,ite_true,Nat.add_sub_cancel_left]
  rfl

theorem Sent.resume (h : Sent w initial s ev x) (stack : Stack w)
    (effect : Effect w (push w ip x) ev y) : Rel w initial {s with mem := ev.after} (pop y) := by
  have saved (r) (hr : Live r) : (pop y).reg r = x.reg r := by
    have ne : r ≠ .rsp := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide
    exact (ite_eq_right ne).trans ((effect.keep _ hr).trans (ite_eq_right ne))
  refine ⟨⟨?_,?_,?_,?_,effect.df,?_⟩,?_,effect.ram,fun r hr => (saved r hr).trans (h.keep r hr),?_⟩
  · change (y.reg .rsp + 8).toNat = _
    rw [effect.sp]
    change (x.reg .rsp - 8 + 8).toNat = _
    rw [UInt64.sub_add_cancel,h.sp]
  · rw [saved .rbp (.inl rfl),h.bp]
  · rw [saved .r15 (by simp [Live]),h.base]
  · rw [saved .r14 (by simp [Live]),h.limit]
  · exact effect.outer.trans ((w.disjoint stack.stack _ _).trans h.ret)
  · intro r hr
    exact (effect.bank hr).trans ((w.disjoint (stack.bank r hr) _ _).trans (h.regs r hr))
  · intro p hp
    exact (effect.frame p hp.ram hp.deep).trans ((encode_frame _ _ _ _ hp.slot).trans (h.frame p hp))

theorem Sent.action (h : Sent w initial s ev x) {stage : LinuxSeed.Stage}
    (ok : stage.verify bs = true) (stack : Stack w)
    (site : Site bs ip) (cmd : Command ev) (allowed : service history ev)
    (reply : Bounded ev.before → Bounded ev.after) :
    ∃ u exit y post, Action bs w service history ev ip x u exit y post ∧
      Rel w initial {s with mem := ev.after} post := by
  have request := h.request stack site
  obtain ⟨stop,landing⟩ := cmd.landing ok
  obtain ⟨y,effect⟩ := (Effect.exists_iff w _ ev).mpr (reply request.ram.bounded)
  have pad : LinuxExec.Steps bs w.env (ip+36) (pop y) (ip+40) (pop y) 4 := by
    have block : Block bs (ip+36) (List.replicate 4 .nop ++ []) := by
      rw [List.append_nil]; exact site.decoded.2
    exact (block.nops _ _).1
  exact ⟨_,_,_,_,⟨h.called stack site,request,cmd,allowed,landing,effect,
    request.ret stack effect (landing.block ok),pad⟩,h.resume stack effect⟩

end FormLang.Stage2.HostPort
