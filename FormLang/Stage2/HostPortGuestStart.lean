import FormLang.Stage2.HostPortGuestClear
import FormLang.Stage2.HostPortSteps
import FormLang.Stage2.LinuxExecSeed
import FormLang.Stage2.ProofObserved

/-!
# The physical guest entry reached by this port

Two decoded dispatch steps, 17 setup steps, 27 REP stores and one CALL.
The start and every byte of guest entry state are determined by the actual
dispatch input. The request's reply field is deliberately not inspected.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open LinuxExec (State arena)
open LinuxSeed (verify imageBase address hostWords)

variable {bs : Bytes} {w : Window} {x a : State} {d : Deep w 248} {ev : Event} {ip start : Nat}

namespace Invoke

structure Start (bs : Bytes) {w : Window} (d : Deep w 248) (x : State) (start : Nat) (a : State) : Prop
    extends Entered d x a where
  verified : verify bs = true
  dispatch : Dispatch.Steps bs 0x180 x 0x2f0 (route x) 2
  launch : Steps bs w.env 0x2f0 (route x) start a 45
  guest : ∃ code, LinuxExec.Guest bs (x.reg .rdx).toNat start code

private theorem fits {id code} (g : LinuxExec.Guest bs id start code) : imageBase + start < 2^64 := by
  obtain ⟨_,_,file,e,rfl⟩ := g.embedded
  have cap := (LinuxSeed.decode_exact.mp file).1.bounds.2.1
  have bound := Nat.le_trans e.stop.1 e.stop.2
  rw [(LinuxSeed.sections file).file] at bound
  unfold imageBase; omega

/-- Applies to all no-port modules of a verified seed. The issuer need
only supply the stack and DF on entry, not a guest-specific register. -/
theorem launch (ok : verify bs = true) (d : Deep w 248) (lo : 7 ≤ (x.reg .rdx).toNat)
    (hi : (x.reg .rdx).toNat < 20) (sp : (x.reg .rsp).toNat = w.sp-8) (df : x.df = false) :
    ∃ start a, Start bs d x start a := by
  obtain ⟨_,_,_,_,_,_,slot,g,_⟩ := LinuxExec.verified_execute ok lo hi
  obtain ⟨y,first,init⟩ := prologue ok d sp df hi slot (fits g)
  obtain ⟨z,writes,cleared⟩ := init.clear ok
  obtain ⟨a,call,entry⟩ := cleared.enter ok
  exact ⟨_,a,entry,ok,Dispatch.invoke ok lo,first.trans (writes.trans call),_,g⟩

theorem Start.unique {start' a'} (h : Start bs d x start a) (other : Start bs d x start' a') :
    start = start' ∧ a = a' := h.launch.unique other.launch

theorem Start.slot (h : Start bs d x start a) (req : Request bs w ev ip x) :
    address bs ev.command = some (imageBase+start) := by
  obtain ⟨_,g⟩ := h.guest
  rw [← req.rdx]; exact g.address

theorem Start.landing (h : Start bs d x start a) (req : Request bs w ev ip x) : Landing bs ev 0x348 := by
  obtain ⟨_,g⟩ := h.guest
  obtain ⟨_,_,file,e,_⟩ := g.embedded
  rw [req.rdx] at e
  exact .invoke file e

/-- The entire host arena at the nested entry, not just the packet prefix. -/
theorem Start.mapped (h : Start bs d x start a) (req : Request bs w ev ip x) :
    Mapped w a.mem ev.before := by
  intro i hi
  refine Eq.trans (word_eq ?_) (req.ram i hi)
  exact fun p hp => h.saved.frame p (fun both => both.2 i hi hp)

theorem Start.input (h : Start bs d x start a) (req : Request bs w ev ip x) :
    HostedProof.Guest ev.before (LinuxExec.view d.window a).mem := by
  intro i hi
  change _ = d.window.word a.mem (arena i)
  rw [d.ram_word hi]
  exact (h.mapped req _ (by unfold hostWords; omega)).symm

end Invoke

/-- No assumption of guest termination, arithmetic safety, staging or
caller response is needed in order to reach the actual guest. -/
theorem Request.guest_start (req : Request bs w ev ip x) (ok : verify bs = true) (d : Deep w 248)
    (cmd : HostedProof.GuestCommand ev) : ∃ start a, Invoke.Start bs d x start a := by
  unfold HostedProof.GuestCommand at cmd
  exact Invoke.launch ok d (by rw [req.rdx]; omega) (by rw [req.rdx]; omega) req.sp req.df

end FormLang.Stage2.HostPort
