import FormLang.Stage2.HostedCompileChecked
import FormLang.Stage2.HostPortNested

/-!
# The judged slot 21 call on the compiler's own translation

The canonical driver fixes the ordered source dialogue and supplies a
return for each guest it reached. Replay those returns at the new call
sites, rebuild the reset and print bodies, and project the guest checks
from the resulting physical execution. Only mapped words of the reply
need agree. The two machines need not share any private stack bytes.

This is a returning path with the reset and stdout replies of `Port.Body`,
under the stable RAM, immutable RX and isolation model of `HostPort.Nested`.
It does not assert guest termination on an unjudged request.
-/
namespace FormLang.Stage2
open Artifact (Bytes)
open LinuxExec (State returnIP)
open HostPort (Window Stack Deep Request)
open ProofDriver (RAM Trace Invocation)
open ProofDriver.Budget (ports)
open ProofGate (Files From)
open ProofSource (Plan)

variable {seed : Bytes} {files : Files} {p : Plan} {fuel ip start : Nat}
  {w original : Window} {d : Deep w 256} {x a first last : State}
  {ev : HostPort.Event} {es : List HostPort.Event} {tr : Trace} {state : HostedProof.St}

namespace ProofGate.Port

/-- Split at the exact occurrence, even for repeated identical events.
The old guest CALL proves both freshness and the measured step bound.
The new request supplies the physical input to each returning body. -/
theorem Direct.reprovide {h : RAM} (old : Direct seed original fuel first h state es tr last)
    (ok : LinuxSeed.verify seed = true) (src : From true files p) (input : ProofDriver.Input h p.emit)
    (stack : Stack w) (deep : Deep w 131072) : HostPort.Provides seed w (impl seed w fuel) [] es := by
  obtain ⟨_,_,path,_⟩ := old.implemented
  intro pre e post eq site caller req
  rw [eq] at path
  obtain ⟨_,_,_,_,_,_,_,_,body,_⟩ := path.at_event
  cases body with
  | reset cmd =>
    obtain ⟨_,watch,ran⟩ := req.reset_possible ok stack cmd
    exact ⟨_,_,.reset cmd watch ran,ran.endpoint⟩
  | print cmd =>
    have hit : e ∈ es := eq.symm ▸ List.mem_append_right _ (.head _)
    have bounds := HostPort.Print.bounds src input old.observed.done.ordered hit cmd
    obtain ⟨_,ran⟩ := req.log_possible ok stack cmd bounds (deep.shorten bounds.cap)
    exact ⟨_,_,.print cmd ran,ran.endpoint⟩
  | invoke cmd prior limit clean =>
    have kept := (HostPort.Invoke.matches_iff.mp prior.matches).1
    obtain ⟨_,_,ran,count,monitor⟩ := req.replay ok stack (deep.shorten (by decide)) cmd kept
      prior.nested prior.fresh
    exact ⟨_,_,.invoke cmd ran (count ▸ limit) (monitor clean),ran.endpoint⟩

/-- Replay exactly the old named path at the reached, cleared entry.
The projected invocation trace, unlike the event list, is newly measured. -/
theorem Direct.relocate (old : Direct seed original fuel first ev.before state es tr last)
    (fresh : regs original first = fun _ => 0) (cmd : ev.command = 21)
    (src : From true files p) (input : ProofDriver.Input ev.before p.emit)
    (launch : HostPort.Nested.Start seed d ev ip x start a) (deep : Deep d.host 131072) :
    ∃ b actual, Thread seed d.host fuel [] start a returnIP b es ∧
      Direct seed d.host fuel a ev.before state es actual b := by
  have v := old.observed.toVisit
  rw [fresh] at v
  have source := HostedProof.verified_code launch.verified
  rw [← cmd] at source
  have provide := old.reprovide launch.verified src input launch.stack deep
  obtain ⟨b,path,ret⟩ := launch.named_realized source v.path old.observed.issued provide
  have slot := launch.slot
  rw [cmd] at slot
  have entered : regs d.host a = fun _ => 0 := launch.named (by decide : 22 ≤ 26)
  rw [← entered] at v
  let fallback : Invocation := ⟨d.host.toWindow,a,0,0,a⟩
  obtain ⟨actual,project⟩ := v.done.project fallback (physical_calls path)
  have clean : HostedProof.Projection seed ev.before (ports seed fuel) es actual (HostedProof.Clean seed) :=
    project.weaken fun _ _ r => r.1
  exact ⟨b,actual,path,⟨v,old.observed.responses,old.observed.issued,clean,clean.monitored v.done⟩,
    ⟨start,slot,path,project⟩,ret⟩

end ProofGate.Port

namespace HostedCompile
open ProofGate

/-- A judged proof request needs neither a proposed nested call nor a
verdict. Its actual nested RET, service epilogue and dispatcher endpoint
are in `Run`, with the very same entry, guest dialogue and RET in `Direct`. -/
theorem Judged.nested {s t : St} (j : Judged seed fuel p s t ev) (src : From true files p)
    (req : Request seed w ev ip x) (ok : LinuxSeed.verify seed = true) (stack : Stack w)
    (all : Deep w (256+131072)) (iso : HostPort.Nested.Isolated w) (d : Deep w 256) :
    ∃ y es start a b, HostPort.Nested.Run seed d ev ip x y (Port.service seed) (Port.impl seed d.host fuel)
      es start a b ∧ ∃ state tr, Port.Direct seed d.host fuel a ev.before state es tr b := by
  obtain ⟨_,state,es,_,_,_,_,fresh,old,answer⟩ := j.driver.execution
  have cmd := j.driver.command
  obtain ⟨start,a,launch⟩ := req.host_start ok d (by omega) (by omega)
  obtain ⟨b,tr,path,direct⟩ := old.relocate fresh cmd src j.prepared.input launch (d.host_deep all)
  have same : ∀ i, i < LinuxSeed.hostWords → ev.after i = state.mem i := by
    rw [answer]; exact old.result.ram
  obtain ⟨y,run⟩ := launch.at_event stack iso path direct.result same
  exact ⟨y,es,start,a,b,run,state,tr,direct⟩

end HostedCompile
end FormLang.Stage2
