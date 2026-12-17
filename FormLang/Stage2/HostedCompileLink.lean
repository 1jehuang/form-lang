import FormLang.Stage2.HostedCompileDispatch
import FormLang.Stage2.ProofBudgetCalibration
import FormLang.Stage2.ProofBudgetOrdered

/-!
# Physical proof verdict at the last compiler call

Cut the caller at the last event, not a search for a matching command
number. The monitor, proof projection, checked opcode budget and verdict
all use the states between this particular nested CALL and RET. The
ordered counts and exact per-invocation limit use these same states. Equality
of the returned words is recovered from the two checked mappings.
-/
namespace FormLang.Stage2.HostedCompile
open Artifact (Bytes)
open LinuxExec (State returnIP)
open LinuxSeed (verify address imageBase)
open HostPort (Window Stack Deep Request Realized)
open HostPort.Nested (Isolated)
open HostPort.CheckedIO (Endpoint)
open ProofGate

variable {seed : Bytes} {ev : Event} {w : Window} {ip start : Nat} {x a b y : State}
  {rd : HostedFile.ReadReplies} {wr : HostedFile.WriteReplies} {f : HostedFile.St} {es : List Event}

open ProofSource (Plan)
open ProofInbox (Path Root Directory)
open ProofInbox.Metadata (Inputs)
open Resolve (Frontend Schedule Mounted Initial Arguments)
open HostPort (Provides Action Fits Replies Command)
open ProofDriver.Budget (ports)

variable {e : Inputs} {world : Directory} {files : Files} {p : Plan} {r : Root} {src : List Nat}
  {file : Bytes} {snap : TermQuote.Snapshot} {s t u z : St} {fs gs : List Event} {fuel : Nat}

variable {d : Deep w 256} {call : Event} {initial final : State}
universe v

structure Link (seed : Bytes) (w : Window) (fuel : Nat) (e : Inputs) (world : Directory) (files : Files) (p : Plan)
    (snap : TermQuote.Snapshot) (start : Nat) (initial final : State) (es : List Event)
    (ev : Event) (z : St) : Prop where
  cut : ∃ ip caller x y post, thread seed w fuel e world [] start initial (ip+31) caller es ∧
    Action seed w (fun _ => Service seed fuel e world) es ev ip caller x 0x348 y post ∧
    thread seed w fuel e world (es ++ [ev]) (ip+40) post returnIP final [] ∧
    ∃ d : Deep w 256, ∃ inner target a b state tr,
      HostPort.Nested.Run seed d ev ip x y (Port.service seed) (Port.impl seed d.host fuel)
        inner target a b ∧
      Port.Direct seed d.host fuel a ev.before state inner tr b ∧
      Port.Calibration seed d.host fuel a ev.before inner b ∧
      Port.CountOrder seed d.host fuel a ev.before inner b ∧
      Port.Verdict.{v} files p snap ev.before (ports seed fuel) state ∧
      (∀ i, i < LinuxSeed.hostWords → ev.after i = state.mem i) ∧
      (z.mem 75 = 0 ↔ state.mem 12005 = 1)

theorem Transaction.link (h : Transaction seed fuel e world r files p s z es ev snap file)
    (deep : Deep w 256) (path : thread seed w fuel e world [] start initial returnIP final (es ++ [ev])) :
    Link.{v} seed w fuel e world files p snap start initial final es ev z := by
  obtain ⟨ip,caller,x,exit,y,post,before,action,body,after⟩ := path.at_event
  obtain ⟨rfl,found⟩ := Execution.proof_only (d := deep) body h.last
  obtain ⟨inner,target,a,b,run,state,tr,direct⟩ := found.ran
  have same : ∀ i, i < LinuxSeed.hostWords → ev.after i = state.mem i := by
    have ram := run.endpoint.effect.ram
    rw [run.memory] at ram
    exact fun i hi => (ram i hi).symm.trans (deep.host_mapped.mp direct.result.ram i hi)
  obtain ⟨_,_,_,pre,⟨_,built,j⟩,_⟩ := h.chain
  have ready : Prepared p snap ev.before ev.before := by rw [← built.product.snapshot]; exact j.prepared
  refine ⟨ip,caller,x,y,post,before,action,after,deep,inner,target,a,b,state,tr,run,direct,
    direct.calibration run.launched.verified j.driver.measured ready.input,
    direct.count_order run.launched.verified j.driver.measured,
    direct.observed.verdict run.launched.verified pre.source ready,same,?_⟩
  rw [j.final,← same _ (by decide)]
  exact Gate.success ev.after

/-- This is a real invocation of the compiler, from the command dispatched
by the driver to the final return into the same driver frame. -/
structure Invoked (seed : Bytes) (fuel : Nat) (e : Inputs) (world : Directory) {w : Window} (d : Deep w 256)
    (call : Event) (ip : Nat) (x y : State) (es : List Event) (z : St) : Prop where
  ran : ∃ start a b, HostPort.Nested.Run seed d call ip x y (fun _ => Service seed fuel e world)
      (implementation seed d.host fuel e world) es start a b ∧ HostPort.Returned d.host a z b

theorem Invoked.endpoint (h : Invoked seed fuel e world d call ip x y es z) :
    Endpoint seed w call ip x 0x348 y := by
  obtain ⟨_,_,_,run,_⟩ := h.ran
  exact run.endpoint

theorem Services.invoke (h : Services seed fuel e world es)
    (path : Run B.entry ⟨fun _ => 0,call.before⟩ B.halt z es)
    (cmd : call.command = 23) (reply : call.after = z.mem) (req : Request seed w call ip x)
    (ok : verify seed = true) (stack : Stack w) (all : Deep w (256+(256+131072)))
    (iso : Isolated w) (d : Deep w 256) :
    ∃ y, Invoked seed fuel e world d call ip x y es z := by
  obtain ⟨start,a,launch⟩ := req.host_start ok d (by omega) (by omega)
  have source := verified_code ok
  rw [← cmd] at source
  have provide := h.provide ok launch.stack (d.host_deep all) (iso.host d)
  obtain ⟨b,path,ret⟩ := launch.named_realized source path h.contract provide
  obtain ⟨y,run⟩ := launch.at_event stack iso path ret (fun _ _ => congrFun reply _)
  exact ⟨y,start,a,b,run,ret⟩

theorem Invoked.link (h : Invoked seed fuel e world d call ip x y (es ++ [ev]) z)
    (c : Transaction seed fuel e world r files p s z es ev snap file)
    (all : Deep w (256+256)) :
    ∃ start a b, HostPort.Nested.Run seed d call ip x y (fun _ => Service seed fuel e world)
      (implementation seed d.host fuel e world) (es ++ [ev]) start a b ∧
      HostPort.Returned d.host a z b ∧ Link.{v} seed d.host fuel e world files p snap start a b es ev z := by
  obtain ⟨_,_,_,run,ret⟩ := h.ran
  exact ⟨_,_,_,run,ret,c.link (d.host_deep all) run.interior⟩

end FormLang.Stage2.HostedCompile
