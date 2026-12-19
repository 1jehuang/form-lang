import FormLang.Stage2.HostPortVerified
import FormLang.Stage2.HostPortResetEndpoint

/-!
# Chronological caller execution with a prescribed implementation

An abstract effect may clobber private bytes or dead registers. It is
therefore unsound to insert a service body into an old trace simply by
identifying two exits with the same visible words. Here we first obtain
the physical reply, then *resume from that very state*. Every following
caller instruction, including the next request, is constructed anew.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open LinuxExec (State place returnIP)
open LinuxSeed (address imageBase verify)
open CheckedIO (Endpoint)

/-- History and event, caller site and actual post-CALL state, offset of
the terminating RET and its input state. -/
abbrev Implementation := List Event → Event → Nat → State → Nat → State → Prop

/-- The states in each implementation proof are the states in the
corresponding call, return and adjacent stretches of caller execution. -/
inductive Realized (bs : Bytes) (w : Window) (service : Service) (body : Implementation) :
    List Event → Nat → State → Nat → State → List Event → Prop where
  | silent {history pc x dst z n} : LinuxExec.Steps bs w.env pc x dst z n →
      Realized bs w service body history pc x dst z []
  | cons {history pc x dst z ip caller u exit v post ev es n} :
      LinuxExec.Steps bs w.env pc x (ip+31) caller n →
      Action bs w service history ev ip caller u exit v post →
      body history ev ip u exit v →
      Realized bs w service body (history ++ [ev]) (ip+40) post dst z es →
      Realized bs w service body history pc x dst z (ev :: es)

variable {bs : Bytes} {w : Window} {service : Service} {body : Implementation}
    {history es fs : List Event} {ev : Event} {pc j dst start id n : Nat} {x y z : State}

namespace Realized

theorem steps (trace : Realized bs w service body history pc x dst z es) :
    Steps bs w service history pc x dst z es := by
  induction trace with
  | silent run => exact .silent run
  | cons run event _ _ ih => exact .cons run event ih

theorem prepend (first : LinuxExec.Steps bs w.env pc x j y n)
    (last : Realized bs w service body history j y dst z es) :
    Realized bs w service body history pc x dst z es := by
  cases last with
  | silent run => exact .silent (first.trans run)
  | cons run act checked tail => exact .cons (first.trans run) act checked tail

theorem trans (first : Realized bs w service body history pc x j y es)
    (last : Realized bs w service body (history ++ es) j y dst z fs) :
    Realized bs w service body history pc x dst z (es ++ fs) := by
  induction first with
  | silent run => exact prepend run (by simpa using last)
  | cons run act checked _ ih => exact .cons run act checked (ih (by simpa using last))

theorem at_event (trace : Realized bs w service body history pc x dst z (es ++ ev :: fs)) :
    ∃ ip caller u exit v post,
      Realized bs w service body history pc x (ip+31) caller es ∧
      Action bs w service (history ++ es) ev ip caller u exit v post ∧
      body (history ++ es) ev ip u exit v ∧
      Realized bs w service body ((history ++ es) ++ [ev]) (ip+40) post dst z fs := by
  induction es generalizing history pc x with
  | nil =>
    cases trace with
    | cons run act checked tail =>
      simp only [List.append_nil]; exact ⟨_,_,_,_,_,_,.silent run,act,checked,tail⟩
  | cons e es ih =>
    cases trace with
    | cons run act checked tail =>
      obtain ⟨_,_,_,_,_,_,before,event,actual,after⟩ := ih tail
      simp only [List.append_assoc,List.singleton_append] at event actual after ⊢
      exact ⟨_,_,_,_,_,_,.cons run act checked before,event,actual,after⟩

end Realized

/-- Called only for events at their actual history. The provider must
work for the current caller registers and byte map, not one canned state. -/
def Provides (bs : Bytes) (w : Window) (body : Implementation) (history es : List Event) :=
  ∀ ⦃pre ev post⦄, es = pre ++ ev :: post → ∀ ⦃ip x⦄, Request bs w ev ip x →
    ∃ exit y, body (history ++ pre) ev ip x exit y ∧ Endpoint bs w ev ip x exit y

theorem Provides.tail (p : Provides bs w body history (ev :: es)) :
    Provides bs w body (history ++ [ev]) es := by
  intro pre e post eq ip x req
  have h := p (pre := ev :: pre) (congrArg (ev :: ·) eq) req
  simpa only [List.append_assoc,List.singleton_append] using h


variable {initial : State} {s t : Isa.MSt} {code : List Isa.Instr}

theorem Installed.realized {stage : LinuxSeed.Stage}
    (g : Installed bs id start code stage) (stack : Stack w) {atPC dest : Int}
    (path : Trace true code atPC s dest t es) (rel : Rel w initial s x)
    (events : Fragment service history es) (provide : Provides bs w body history es) :
    ∃ z, Realized bs w service body history (place start atPC) x (place start dest) z es ∧
      Rel w initial t z := by
  induction path generalizing history x with
  | refl => exact ⟨x,.silent .refl,rel⟩
  | step get ok _ ih =>
    obtain ⟨_,y,run,post⟩ := g.ordinary get rel ok
    obtain ⟨_,tail,last⟩ := ih post events provide
    exact ⟨_,tail.prepend run,last⟩
  | port get hit after _ ih =>
    obtain ⟨supportedRow,_,lo,hi,wire⟩ := g.fetched get
    have site : Site bs (place start _) := ⟨lo,hi,_,_,supportedRow,wire⟩
    have block := store_block lo supportedRow wire
    simp only [LinuxSeed.supported,decide_eq_true_eq] at supportedRow
    obtain ⟨caller,before,sent⟩ := send block rel supportedRow.1 supportedRow.2 hit after
    have req := sent.request stack site
    obtain ⟨exit,v,actual,endpoint⟩ := provide (pre := []) rfl req
    rw [List.append_nil] at actual
    obtain ⟨cmd,cmds⟩ := List.forall_mem_cons.mp events.commands
    obtain ⟨_,replies⟩ := List.forall_mem_cons.mp events.replies
    cases events.dialogue with
    | cons allowed rest =>
      have act := Action.mk (sent.called stack site) req cmd allowed endpoint.landing endpoint.effect
        endpoint.pop endpoint.pad
      obtain ⟨_,tail,last⟩ := ih (sent.resume stack endpoint.effect) ⟨rest,cmds,replies⟩ provide.tail
      rw [LinuxExec.place_next start (Isa.fetch_some get).1] at tail
      exact ⟨_,.cons before act actual tail,last⟩

theorem Installed.return_realized {stage : LinuxSeed.Stage}
    (g : Installed bs id start code stage) (stack : Stack w)
    (entry : Entry w x) (rel : Rel w x s x) (path : Trace true code 0 s code.length t es)
    (contract : Contract service es) (provide : Provides bs w body [] es) {out : NamedScalar.State n}
    (homes : n ≤ 26) (result : NamedScalar.view n t = out) :
    ∃ y, Realized bs w service body [] start x returnIP y es ∧ Returned w x out y := by
  obtain ⟨u,run,h⟩ := g.realized stack path rel contract.fragment provide
  have done := run.trans (.silent (SimdGuest.Host.ret g.ret h.toEntry))
  rw [List.append_nil] at done
  exact ⟨_,done,h.returned entry homes result⟩

/-- The real-body witness is chosen only after the popped command has
been linked with the reached logical event. No intermediate or final
registers are inputs to this construction. -/
theorem verified_realized {p : NamedControl.Program} {src : NamedParse.Bytes}
    {out : NamedScalar.State p.names.length} {h : Nat → Nat}
    {stage : LinuxSeed.Stage} (ok : stage.verify bs = true) (host : 20 ≤ id)
    (source : NamedControl.Admitted src p ∧ LinuxSeed.extract bs id = some p.code)
    (stack : Stack w) (entry : Entry w x) (ram : Mapped w x.mem h)
    (path : SafePath p.body p.body ⟨(NamedScalar.view p.names.length (view w x)).regs,h⟩ [] out es)
    (contract : Contract service es) (provide : Provides bs w body [] es) :
    ∃ start y, address bs id = some (imageBase+start) ∧
      Realized bs w service body [] start x returnIP y es ∧ Returned w x out y := by
  let u := {view w x with mem := h}
  have rel : Rel w x u x := ⟨entry,fun _ _ => rfl,ram,fun _ _ => rfl,fun _ _ => rfl⟩
  change SafePath p.body p.body (NamedScalar.view p.names.length u) [] out es at path
  have homes := source.1.valid.homes
  obtain ⟨t,trace,result⟩ := path.lower source.1.lowered (rel.fits homes) contract.replies
  obtain ⟨start,g⟩ := installed_at ok host source.2
  obtain ⟨y,run,last⟩ := g.return_realized stack entry rel trace contract provide homes result
  exact ⟨start,y,g.address,run,last⟩

end FormLang.Stage2.HostPort
