import FormLang.Stage2.HostedCompileDecision
import FormLang.Stage2.HostedCompileSource
import FormLang.Stage2.HostPortIssue

/-!
# Compiler execution at actual instruction offsets

Use the installed program for every instruction and keep the full
relation of the suspended caller. All local command effects are realized
on the actual machine, not merely at isolated guest entries. For an outer
host request we prove the command write, comparison and CALL, separately
retaining the checked continuation after its logical reply.
-/
namespace FormLang.Stage2.HostedCompile
open SelfHost SelfHost.Stage1 ProofGate
open ProofDriver (RAM)
open Artifact (Bytes)
open HostPort (Fits)
open ProofSource (Plan)
open TermQuote (Snapshot)

variable {seed file : Bytes} {files : Files} {p : Plan} {snap : Snapshot} {s t u z : St}
  {g : RAM} {e : Event} {es fs : List Event} {ws cs : List Nat} {fuel : Nat}
open HostPort (Window Stack Deep Rel Trace Installed Realized)
open LinuxExec (State place returnIP)
open NamedControl (Here offset)
open NamedScalar (view)

variable {initial x y : State} {a b : Isa.MSt} {w : Window} {q r : Code} {start : Nat}

theorem Label.here (l : Label) : Here B.entry l.cursor := by
  refine ⟨B.entry.take l.index ++ [.label l.bytes],?_⟩
  rw [List.append_assoc]
  exact l.anchor

theorem skip_here (h : Here B.entry q) (k : Nat) : Here B.entry (q.drop k) := by
  obtain ⟨before,eq⟩ := h
  exact ⟨before ++ q.take k,by rw [List.append_assoc,List.take_append_drop,← eq]⟩

theorem module_here : Here B.entry B.after_242 := skip_here (Label.here .restore) 4

def pc (q : Code) : Int := offset B.entry q

theorem Run.lower_at (path : Run q s r t es) (ok : LinuxSeed.verify seed = true)
    (here : Here B.entry q) (rep : view 23 a = s) (fit : Fits s) (reply : HostPort.Replies es) :
    Here B.entry r ∧ ∃ b, Trace true program.code (pc q) a (pc r) b es ∧ view 23 b = t := by
  have valid : NamedControl.Valid B.entry := (verified_code ok).1.valid
  exact path.simulate valid here rep fit reply

abbrev Physical (seed : Bytes) (w : Window) :=
  Realized seed w (fun _ => Local seed) (fun _ => Body seed w) []

theorem Locals.execute (calls : Locals seed es) (path : Run q s r t es)
    (machine : Installed seed 23 start program.code) (stack : Stack w) (deep : Deep w 248)
    (here : Here B.entry q) (rel : Rel w initial a x) (rep : view 23 a = s) :
    ∃ b y, Physical seed w (place start (pc q)) x (place start (pc r)) y es ∧
      Rel w initial b y ∧ view 23 b = t := by
  have fit : Fits s := rep ▸ rel.fits (by decide : 23 ≤ 26)
  obtain ⟨_,b,trace,last⟩ := path.lower_at machine.verified here rep fit calls.replies
  obtain ⟨y,run,after⟩ := machine.realized stack trace rel calls.contract.fragment
    (calls.provide machine.verified stack deep)
  exact ⟨b,y,run,after,last⟩

theorem Locals.finish (calls : Locals seed es) (path : Run q s B.halt t es)
    (machine : Installed seed 23 start program.code) (stack : Stack w) (deep : Deep w 248)
    (here : Here B.entry q) (entry : HostPort.Entry w initial)
    (rel : Rel w initial a x) (rep : view 23 a = s) :
    ∃ y, Physical seed w (place start (pc q)) x returnIP y es ∧ HostPort.Returned w initial t y := by
  obtain ⟨_,_,run,after,last⟩ := calls.execute path machine stack deep here rel rep
  have endAt : pc B.halt = (program.code.length : Int) := by
    change (offset B.entry [] : Int) = ((NamedControl.render B.entry).length : Int)
    rw [NamedControl.length_render,offset,show NamedControl.size ([] : Code) = 0 from rfl,Nat.sub_zero]
  rw [endAt] at run
  have ret := run.trans (.silent (SimdGuest.Host.ret machine.ret after.toEntry))
  rw [List.append_nil] at ret
  exact ⟨_,ret,after.returned entry (by decide : 23 ≤ 26) last⟩

/-- In particular failed builds return physically without any host-to-host
service after the module split, at the exact diagnostic proved above. -/
theorem Stopped.physical (h : Stopped seed files s t es) (ok : LinuxSeed.verify seed = true)
    (stack : Stack w) (deep : Deep w 248) (entry : HostPort.Entry w initial)
    (rel : Rel w initial a x) (rep : view 23 a = s) :
    ∃ start y, LinuxSeed.address seed 23 = some (LinuxSeed.imageBase+start) ∧
      Physical seed w (place start (pc B.after_242)) x returnIP y es ∧ HostPort.Returned w initial t y := by
  obtain ⟨_,machine⟩ := HostPort.installed ok (by decide : 20 ≤ 23) (verified_code ok).2
  obtain ⟨_,run,ret⟩ := h.calls.finish h.path machine stack deep module_here entry rel rep
  exact ⟨_,_,machine.address,run,ret⟩

end FormLang.Stage2.HostedCompile
