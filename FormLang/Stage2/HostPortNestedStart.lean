import FormLang.Stage2.HostPortNestedClear
import FormLang.Stage2.HostPortNestedStack

/-!
# Dispatch to a second host program on the verified seed

The caller contributes just its request and translation depth. The
nested dispatch stack, request memory and zeroed homes are consequences
of the same entry run, not a choice of a fresh starting machine. The
request's response and the behavior of inner services are not inspected.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open LinuxSeed (verify address imageBase extract)
open LinuxExec (State returnIP bank)
open Invoke (route)

variable {bs : Bytes} {w : Window} {ev : Event} {ip start n : Nat}
  {x a y : State} {d : Deep w 256} {code : List Isa.Instr}

namespace Nested

structure Entered {w : Window} (d : Deep w 256) (x a : State) : Prop where
  entry : Entry d.host a
  fresh : ∀ r, r ≤ 26 → (view d.host a).regs r = 0
  saved : Invoke.Saved d.frame x a.mem
  keep12 : a.reg .r12 = x.reg .r12
  keep13 : a.reg .r13 = x.reg .r13

/-- The actual indirect CALL pushes imageBase+0x33c on the newly
translated stack, then jumps through the table pointer in RBX. -/
theorem Clearing.enter (h : Clearing d.frame x start y 27) (ok : verify bs = true) :
    ∃ a, Invoke.Steps bs w.env 0x33a y start a 1 ∧ Entered d x a := by
  let ptr := UInt64.ofNat (imageBase + returnIP)
  let a := Invoke.pushed d.frame y (w.sp-256) ptr
  have room := d.frame.space
  refine ⟨a,?_,⟨Invoke.pushed_sp d.frame d.frame.slot _ _,h.bp,h.base,h.limit,h.df,?_⟩,?_,
    h.saved.put d.frame.slot (by omega) _,h.keep12,h.keep13⟩
  · apply Invoke.one (op := .callB) (len := 2) ok rfl
    rw [Invoke.tick,Invoke.do_push d.frame d.frame.slot h.sp]
    simp only [Bind.bind,Option.bind,h.addr,guard,Nat.le_add_right,ite_true,Pure.pure,
      Nat.add_sub_cancel_left]
    rfl
  · rw [d.host_sp,d.host_frame_word d.frame.slot]
    exact d.frame.read_put d.frame.slot _ ptr
  · intro r hr
    change d.host.word a.mem (bank d.host.sp r) = 0
    rw [d.host_sp,d.host_frame_word (d.frame.home hr)]
    exact (d.frame.other d.frame.slot (d.frame.home hr) (.inl (by unfold bank; omega)) y.mem _).trans
      (h.cleared r (by omega))

structure Start (bs : Bytes) {w : Window} (d : Deep w 256) (ev : Event) (ip : Nat)
    (x : State) (start : Nat) (a : State) : Prop extends Entered d x a where
  request : Request bs w ev ip x
  target : ∃ code, Installed bs ev.command start code
  dispatch : Dispatch.Steps bs 0x180 x 0x2f0 (route x) 2
  launch : Invoke.Steps bs w.env 0x2f0 (route x) start a 43

/-- The logical state usable by a checked ISA trace at this call. Only
registers with physical homes and words in the full arena are observed. -/
def input (ev : Event) : Isa.MSt := ⟨fun _ => 0,ev.before⟩

namespace Start

theorem verified (h : Start bs d ev ip x start a) : verify bs = true := by
  obtain ⟨_,g⟩ := h.target; exact g.verified

theorem slot (h : Start bs d ev ip x start a) :
    address bs ev.command = some (imageBase+start) := by
  obtain ⟨_,g⟩ := h.target; exact g.address

theorem landing (h : Start bs d ev ip x start a) : Landing bs ev 0x348 := by
  obtain ⟨_,g⟩ := h.target
  obtain ⟨_,_,file,e,_⟩ := g.module
  exact .invoke file e

theorem unique {start' a'} (h : Start bs d ev ip x start a)
    (other : Start bs d ev ip x start' a') : start = start' ∧ a = a' :=
  h.launch.unique other.launch

/-- Link any checked extraction of this command to the *reached* start. -/
theorem install (h : Start bs d ev ip x start a) (get : extract bs ev.command = some code) :
    Installed bs ev.command start code := by
  obtain ⟨_,g⟩ := h.target
  obtain ⟨j,actual⟩ := installed h.verified g.host get
  have eq := Nat.add_left_cancel (Option.some.inj (h.slot.symm.trans actual.address))
  rw [eq]; exact actual

theorem stack (_h : Start bs d ev ip x start a) : Stack d.host := d.host_stack

theorem mapped (h : Start bs d ev ip x start a) : Mapped d.host a.mem ev.before := by
  apply d.host_mapped.mpr
  intro i hi
  refine Eq.trans (word_eq ?_) (h.request.ram i hi)
  exact fun p hp => h.saved.frame p (fun both => both.2 i hi hp)

theorem rel (h : Start bs d ev ip x start a) : Rel d.host a (input ev) a :=
  ⟨h.entry,h.fresh,h.mapped,fun _ _ => rfl,fun _ _ => rfl⟩

theorem named (h : Start bs d ev ip x start a) (homes : n ≤ 26) :
    (NamedScalar.view n (view d.host a)).regs = fun _ => 0 := by
  funext r; exact h.fresh r.val (by omega)

/-- Changing the unobserved answer does not change any of the entry steps. -/
theorem reply (h : Start bs d ev ip x start a) (data : Nat → Nat) :
    Start bs d {ev with after := data} ip x start a := by
  have r := h.request
  exact ⟨h.toEntered,⟨r.site,r.ram,r.issued,r.rax,r.rdx,r.cf,r.zf,r.df,r.bp,r.base,
    r.limit,r.sp,r.resume,r.outer⟩,h.target,h.dispatch,h.launch⟩

end Start
end Nested

/-- All verified host slots, including both endpoints 20 and 63. The command bound
comes from the seed layout, not a claim about a branch or a table word. -/
theorem Request.host_start (req : Request bs w ev ip x) (ok : verify bs = true) (d : Deep w 256)
    (lo : 20 ≤ ev.command) (hi : ev.command ≤ 63) :
    ∃ start a, Nested.Start bs d ev ip x start a := by
  obtain ⟨start,code,g⟩ := Nested.resolve_host ok lo hi
  obtain ⟨y,first,init⟩ := Nested.prologue req d.frame g hi
  obtain ⟨z,writes,ready⟩ := init.clear ok (by decide)
  obtain ⟨a,call,entered⟩ := Nested.Clearing.enter (d := d) ready ok
  have cmd : 7 ≤ (x.reg .rdx).toNat := by rw [req.rdx]; omega
  exact ⟨start,a,entered,req,⟨code,g⟩,Dispatch.invoke ok cmd,first.trans (writes.trans call)⟩

end FormLang.Stage2.HostPort
