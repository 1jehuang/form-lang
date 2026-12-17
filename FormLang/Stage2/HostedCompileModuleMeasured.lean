import FormLang.Stage2.HostedCompileEarly
import FormLang.Stage2.HostedCompileDispatch
import FormLang.Stage2.ProofBudgetRun

/-!
# A refusal measured at the normalizer's private return

The bounded run must return on the very sections resolved from the loaded
files. A timeout is not a rejection. No interpretation of the returned
status as one of the known source errors is needed. The caller preserves
the reply, including the size and count even for an unknown diagnostic.
-/
namespace FormLang.Stage2.HostedCompile
open Artifact (Bytes)
open LinuxExec (State view)
open ProofDriver
open ProofImports (Resolved)
open ProofGate (Files)
open ProofJobs (Cells)
open ProofInbox (Root Directory load observations)
open ProofInbox.Metadata (Inputs)

variable {seed : Bytes} {files : Files} {imp root : Cells} {limit : Nat} {r : Invocation}
  {s t : St} {mid : List Event} {e : Inputs} {world : Directory} {q : Root}

/-- The same fetched return both realizes the service and excludes a plan.
A putative plan would run at the same entry and, by boundary uniqueness,
set status zero in precisely this final state. -/
theorem Normalize.measured (ok : LinuxSeed.verify seed = true) (res : Resolved true files imp root)
    (eval : Budget.invoke seed limit 16 (input imp root) = some r)
    (nz : (view r.window r.final).mem 524286 ≠ 0) :
    Returned seed 16 (input imp root) (view r.window r.final).mem ∧
      ProofGate.plan true files = none := by
  obtain ⟨finite,loaded⟩ := resolvedInput res
  have ret := (Budget.invoke_iff ok).mp eval
  have steps := ret.steps
  rw [ret.bank,ret.input] at steps
  rw [ret.bank] at nz ⊢
  refine ⟨Returned.sparse (Large.fits (a := 8500000) finite) ret.slot steps,?_⟩
  rw [ProofGate.plan,ProofImports.resolve_iff.mpr res]
  change ProofSource.build true imp root = none
  cases source : ProofSource.build true imp root with
  | none => rfl
  | some p =>
    obtain ⟨_,done⟩ := ModuleGuest.verified_plan ok (Budget.entry (input imp root))
      (ProofSource.build_iff.mp source) loaded
    exact False.elim (nz (done.unique ok ret.slot steps ▸ done.status))

namespace Resolve

/-- The two calls are fixed by position and by the measured memory, not
just by command numbers. Only the diagnostic word is written on return. -/
structure ModuleMeasured (seed : Bytes) (imp root : Cells) (limit : Nat) (r : Invocation)
    (s t : St) (mid : List Event) : Prop where
  eval : Budget.invoke seed limit 16 (Normalize.input imp root) = some r
  nonzero : (view r.window r.final).mem 524286 ≠ 0
  path : Run B.resolved s B.halt t mid
  localCalls : Locals seed mid
  args : Arguments s t
  diagnostic : t.mem 75 = Jobs.diagnostic ((view r.window r.final).mem 524286)
  guest : HostedProof.Guest t.mem (view r.window r.final).mem
  span_bound : (Normalize.span imp root).length ≤ 786434
  dispatch : ∃ reset ev, mid = [reset,ev] ∧ HostedProof.Reset reset ∧
    HostedProof.Dispatch 16 (Normalize.input imp root) (view r.window r.final).mem ev

namespace ModuleMeasured
variable (h : ModuleMeasured seed imp root limit r s t mid)
include h

theorem status : t.mem (16777216 + 524286) = (view r.window r.final).mem 524286 :=
  h.guest _ (by decide)

theorem count : t.mem (16777216 + 524285) = (view r.window r.final).mem 524285 :=
  h.guest _ (by decide)

theorem size : t.mem (16777216 + 524287) = (view r.window r.final).mem 524287 :=
  h.guest _ (by decide)

theorem bound : 28 ≤ t.mem 75 ∧ t.mem 75 ≤ 32 := by
  have := h.nonzero
  rw [h.diagnostic,Jobs.diagnostic]
  split <;> omega

theorem default_diagnostic (high : (view r.window r.final).mem 524286 > 4) : t.mem 75 = 32 := by
  rw [h.diagnostic,Jobs.diagnostic,ite_eq_left high]

theorem commands : mid.map HostPort.Event.command = [1,16] := by
  obtain ⟨_,_,rfl,rst,call⟩ := h.dispatch
  simp only [List.map_cons,List.map_nil,rst.command,call.command]

end ModuleMeasured

theorem module_measured (ok : LinuxSeed.verify seed = true) (h : Closed s imp root)
    (res : Resolved true files imp root)
    (eval : Budget.invoke seed limit 16 (Normalize.input imp root) = some r)
    (nz : (view r.window r.final).mem 524286 ≠ 0) :
    ∃ t mid, ModuleMeasured seed imp root limit r s t mid ∧ ProofGate.plan true files = none := by
  obtain ⟨back,denied⟩ := Normalize.measured ok res eval nz
  let g := (view r.window r.final).mem
  obtain ⟨a,b,path,rst,call⟩ := Normalize.invoke h.toInput g
  have frame := Normalize.frame h.toInput g
  have stop := Jobs.error frame.base (frame.guest 524286 (by decide)) nz
  refine ⟨_,[a,b],⟨eval,nz,path.thenSilent stop,?_,?_,rfl,?_,h.bound,a,b,rfl,rst,call⟩,denied⟩
  · intro ev hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · exact .reset rst
    · exact back.served call
  · intro i cell
    unfold DriverWord at cell
    change Isa.upd (Normalize.returned s imp root g).mem 75 (Jobs.diagnostic (g 524286)) i = _
    rw [Isa.upd,ite_eq_right (by omega)]
    exact Normalize.low s imp root g (by omega) (by omega) (.inl (by omega))
  · intro i hi
    change Isa.upd (Normalize.returned s imp root g).mem 75 (Jobs.diagnostic (g 524286))
      (16777216 + i) = _
    rw [Isa.upd,ite_eq_right (by omega)]
    exact frame.guest i hi

end Resolve

/-- The acquisition prefix and the measured stop belong to one caller run.
The slot budget is independent of any subsequent proof-job budget. -/
theorem earlyModuleMeasured (ok : LinuxSeed.verify seed = true) (page : ProofGate.Ingress.Page)
    (wr : HostedFile.WriteReplies) (mount : Resolve.Mounted e world) (initial : Resolve.Initial e q s)
    (loaded : load (observations e.env) e.path = some files) (res : Resolved true files imp root)
    (eval : Budget.invoke seed limit 16 (Normalize.input imp root) = some r)
    (nz : (view r.window r.final).mem 524286 ≠ 0) :
    ∃ z u pre mid, Early seed e world s z (pre ++ mid) ∧
      Resolve.Acquired seed e world q files s u pre imp root ∧
      Resolve.ModuleMeasured seed imp root limit r u z mid := by
  obtain ⟨u,pre,h⟩ := Resolve.acquire ok page wr mount initial loaded res
  obtain ⟨z,mid,c,denied⟩ := Resolve.module_measured ok h.ready res eval nz
  have := c.bound
  have silent : Resolve.Schedule seed e world [] mid := by
    simpa using (Resolve.Schedule.prepend (e := e) (world := world) c.localCalls .nil)
  exact ⟨z,u,pre,mid,⟨h.path.trans c.path,h.args.trans c.args,by omega,
    by rw [admission,loaded,Option.bind_some,denied],_,_,[],h.calls.append silent,
    (List.append_nil _).symm,.inl rfl⟩,h,c⟩

open HostPort (Window Deep Action)

variable {w : Window} {d : Deep w 248} {ev : Event} {pre : List Event} {v : Invocation}
  {fuel start dst site exit : Nat} {x y a b : State}

/-- `v` is the invocation at the physical service, `r` the sparse run.
The count bound is on guest instructions only, not the host or a clock.
Only the mapped guest words are compared across translations. -/
structure ModuleMeasuredGuest (seed : Bytes) (imp root : Cells) (limit : Nat)
    (r v : Invocation) : Prop where
  eval : Budget.invoke seed limit 16 (Normalize.input imp root) = some r
  output : Same (view v.window v.final).mem (view r.window r.final).mem
  instructions : v.count = r.count
  bounded : v.count ≤ limit
  nonzero : (view v.window v.final).mem 524286 ≠ 0

private theorem dispatch_same {g g' : RAM}
    (call : HostedProof.Dispatch 16 (Normalize.input imp root) g ev) (same : Same g g') :
    HostedProof.Dispatch 16 (Normalize.input imp root) g' ev := by
  refine ⟨call.command,call.input,?_⟩
  rw [call.after]
  funext i
  unfold HostedProof.overlay
  split
  · exact same _ (by unfold LinuxSeed.guestWords; omega)
  · rfl

namespace ModuleMeasuredGuest
variable (h : ModuleMeasuredGuest seed imp root limit r v)
include h

theorem status : (view v.window v.final).mem 524286 = (view r.window r.final).mem 524286 :=
  h.output _ (by decide)

theorem count : (view v.window v.final).mem 524285 = (view r.window r.final).mem 524285 :=
  h.output _ (by decide)

theorem size : (view v.window v.final).mem 524287 = (view r.window r.final).mem 524287 :=
  h.output _ (by decide)

theorem dispatch (call : HostedProof.Dispatch 16 (Normalize.input imp root)
    (view v.window v.final).mem ev) :
    HostedProof.Dispatch 16 (Normalize.input imp root) (view r.window r.final).mem ev :=
  dispatch_same call h.output

theorem caller (stop : Resolve.ModuleMeasured seed imp root limit r s t mid) :
    t.mem 75 = Jobs.diagnostic ((view v.window v.final).mem 524286) ∧
      HostedProof.Guest t.mem (view v.window v.final).mem :=
  ⟨by rw [h.status,stop.diagnostic],fun i hi => (stop.guest i hi).trans (h.output i hi).symm⟩

end ModuleMeasuredGuest

/-- Relocate the *given* slot-16 execution to the sparse bank. Unlike the
proof slots, this call requires no parser or checker verdict. The actual
launch clears the register homes and supplies the guest's word bounds. -/
private theorem measured_guest (run : HostPort.Invoke.Run seed d ev site a b v)
    (cmd : ev.command = 16) (staged : Same (view v.window v.initial).mem (Normalize.input imp root))
    (eval : Budget.invoke seed limit 16 (Normalize.input imp root) = some r) :
    Same (view v.window v.final).mem (view r.window r.final).mem ∧
      v.count = r.count ∧ v.count ≤ limit := by
  have ok := run.launched.verified
  have canon := (Budget.invoke_iff ok).mp eval
  have slot := run.nested.slot
  rw [cmd] at slot
  have pc : r.start = v.start := Nat.add_left_cancel (Option.some.inj (canon.slot.symm.trans slot))
  let m := Normalize.input imp root
  have regs (i) (hi : i ≤ 26) : (view LinuxExec.Staging.window (Budget.start m)).regs i =
      (view v.window v.initial).regs i := (Budget.fresh m i hi).trans (run.fresh i hi).symm
  have same : Same (view LinuxExec.Staging.window (Budget.start m)).mem (view v.window v.initial).mem := by
    intro i hi
    rw [Budget.word _ hi,show m i = _ from (staged i hi).symm]
    exact Nat.mod_eq_of_lt (v.window.word_lt (.ram hi) v.initial.mem)
  obtain ⟨_,g⟩ := run.launched.guest
  obtain ⟨_,path,out,_⟩ := HostPort.Replay.relocate ok g run.nested.entry (Budget.entry m)
    regs same run.nested.steps
  have steps := canon.steps
  rw [canon.bank,canon.input,pc] at steps
  obtain ⟨_,_,file⟩ := LinuxSeed.verify_iff.mp ok
  obtain ⟨_,rfl,count⟩ := path.boundary_unique file (.inl rfl) steps (.inl rfl)
  have reply : Same (view v.window v.final).mem (view r.window r.final).mem := by
    rw [canon.bank]
    exact fun i hi => (out i hi).symm
  exact ⟨reply,count,Nat.le_trans (Nat.le_of_eq count) canon.count⟩

private theorem measured_only (h : Execution seed w fuel e world ev site a exit b)
    (cmd : ev.command = 16) :
    exit = 0x348 ∧ ∃ d : Deep w 248, ∃ v, HostPort.Invoke.Run seed d ev site a b v := by
  cases h with
  | fresh _ body =>
    cases body with
    | reset rst => have := rst.command; omega
    | guest _ _ run => exact ⟨rfl,_,_,run⟩
  | read h | bad h | malformed h => have := h.command; omega
  | vector h => have := h.command; omega
  | proof h => omega

/-- Cut the supplied thread at this dispatch, whether it succeeds or not.
The event overlay and the sparse return each agree with the actual guest
on its mapped words. The suffix starts at this action's own continuation. -/
theorem Normalize.occurrence {g : RAM} {tail : List Event}
    (call : HostedProof.Dispatch 16 (input imp root) g ev)
    (bound : (span imp root).length ≤ 786434)
    (eval : Budget.invoke seed limit 16 (input imp root) = some r)
    (path : thread seed w fuel e world [] start x dst y (pre ++ ev :: tail)) :
    ∃ site caller a b post, ∃ d : Deep w 248, ∃ v : Invocation,
      HostedProof.Dispatch 16 (input imp root) (view v.window v.final).mem ev ∧
      thread seed w fuel e world [] start x (site+31) caller pre ∧
      Action seed w (fun _ => Service seed fuel e world) pre ev site caller a 0x348 b post ∧
      HostPort.Invoke.Run seed d ev site a b v ∧ b.mem = v.final.mem ∧
      thread seed w fuel e world (pre ++ [ev]) (site+40) post dst y tail ∧
      Same (view v.window v.initial).mem (input imp root) ∧
      ModuleGuest.Input imp root (ModuleGuest.named v.window v.initial) ∧
      Same g (view v.window v.final).mem ∧
      Same (view v.window v.final).mem (view r.window r.final).mem ∧
      v.count = r.count ∧ v.count ≤ limit := by
  obtain ⟨site,caller,a,_,b,post,before,act,body,after⟩ := path.at_event
  obtain ⟨rfl,d,v,run⟩ := measured_only body call.command
  have staged : Same (view v.window v.initial).mem (input imp root) :=
    fun i hi => (run.nested.input i hi).symm.trans (call.input i hi)
  have overlay : HostedProof.Guest ev.after g := by
    rw [call.after]; exact HostedProof.guest_overlay _ _
  have actual : Same g (view v.window v.final).mem :=
    fun i hi => (overlay i hi).symm.trans (run.nested.output i hi)
  obtain ⟨large,data⟩ := fields imp root
  have loaded : ModuleGuest.Input imp root (ModuleGuest.named v.window v.initial) :=
    ⟨(staged 524284 (by decide)).trans large,SelfHost.Stage1.At_frame data
      fun i _ hi => staged i (Nat.lt_trans hi (room bound))⟩
  exact ⟨site,caller,a,b,post,d,v,dispatch_same call actual,before,act,run,run.memory,
    after,staged,loaded,actual,measured_guest run call.command staged eval⟩

/-- The final action is this occurrence in the supplied thread. The
service RET reads the real guest's final bytes and the actual continuation
runs with no further services. The usual LinuxExec assumptions on stable
ordinary RAM, immutable code and uninterrupted execution are unchanged. -/
structure ModuleMeasuredReturn (seed : Bytes) (w : Window) (fuel : Nat) (e : Inputs) (world : Directory)
    (start : Nat) (x : State) (dst : Nat) (y : State) (pre mid : List Event)
    (imp root : Cells) (limit : Nat) (r : Invocation) : Prop where
  ran : ∃ reset ev site caller a b post, ∃ d : Deep w 248, ∃ v : Invocation,
    mid = [reset,ev] ∧ HostedProof.Reset reset ∧
    HostedProof.Dispatch 16 (Normalize.input imp root) (view v.window v.final).mem ev ∧
    thread seed w fuel e world [] start x (site+31) caller (pre ++ [reset]) ∧
    Action seed w (fun _ => Service seed fuel e world) (pre ++ [reset]) ev site caller a 0x348 b post ∧
    HostPort.Invoke.Run seed d ev site a b v ∧ b.mem = v.final.mem ∧
    thread seed w fuel e world ((pre ++ [reset]) ++ [ev]) (site+40) post dst y [] ∧
    Same (view v.window v.initial).mem (Normalize.input imp root) ∧
    ModuleGuest.Input imp root (ModuleGuest.named v.window v.initial) ∧
    ModuleMeasuredGuest seed imp root limit r v

theorem Resolve.ModuleMeasured.physical (h : Resolve.ModuleMeasured seed imp root limit r s t mid)
    (path : thread seed w fuel e world [] start x dst y (pre ++ mid)) :
    ModuleMeasuredReturn seed w fuel e world start x dst y pre mid imp root limit r := by
  obtain ⟨reset,ev,split,rst,call⟩ := h.dispatch
  rw [split,← show (pre ++ [reset]) ++ [ev] = pre ++ [reset,ev] from
    List.append_assoc pre [reset] [ev]] at path
  obtain ⟨site,caller,a,b,post,d,v,actual,before,act,run,mem,after,staged,loaded,_,out,n,cap⟩ :=
    Normalize.occurrence call h.span_bound h.eval path
  exact ⟨reset,ev,site,caller,a,b,post,d,v,split,rst,actual,before,act,run,mem,
    after,staged,loaded,h.eval,out,n,cap,fun zero => h.nonzero ((out 524286 (by decide)).symm.trans zero)⟩

end FormLang.Stage2.HostedCompile
