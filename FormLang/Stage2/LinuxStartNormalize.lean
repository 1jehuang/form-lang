import FormLang.Stage2.LinuxStartHistory
import FormLang.Stage2.LinuxStartRejected

/-!
# From the Linux command to the module normalizer

The last reply is used only to lower a named store. The compiler's
physical thread ends at its CALL, after the ordered reads and the final
reset. The guest's entry and input are on that same machine. Neither a
source plan nor a returning slot 16 is needed.
-/
namespace FormLang.Stage2.LinuxStart
open Artifact (Bytes)
open LinuxExec (State)
open HostPort (Window Deep Event push Request)
open HostedDriver (Build Launch requestState)
open HostedCompile hiding Event
open ProofGate (Files)
open ProofJobs (Cells)
open ProofInbox (observations)
open ProofImports (Resolved)

variable {seed prog : Bytes} {w : Window} {j : Build} {files : Files} {imp root : Cells}
  {s : HostedDriver.St} {u : HostedCompile.St} {es : List Event} {ev : Event}
  {x caller b sender : State} {ip start site : Nat} {d : Deep w 256}

/-- The actual compiler CALL and the slot it enters. The request is
independent of any choice of reply. -/
structure NormalizerCall (seed : Bytes) {w : Window} (f : Deep w 248) (imp root : Cells)
    (site : Nat) (sender : State) (target : Nat) (entered : State) : Prop where
  call : ∃ disp, HostPort.fetchCall seed (site+31) = some disp ∧
    HostPort.call w.env (site+31) sender disp = some (0x180,push w site sender)
  request : ∃ m, HostedProof.Guest m (Normalize.input imp root) ∧
    ∀ reply, Request seed w ⟨16,m,reply⟩ site (push w site sender)
  start : HostPort.Invoke.Start seed f (push w site sender) target entered
  slot : LinuxSeed.address seed 16 = some (LinuxSeed.imageBase+target)
  staged : ProofDriver.Same (LinuxExec.view f.window entered).mem (Normalize.input imp root)
  input : ModuleGuest.Input imp root (ModuleGuest.named f.window entered)

/-- Slot 16 belongs to the full no-port range, outside the smaller range
of proof guests. Transport the two sections through the actual CALL's
shared RAM, not the staging window of an isolated invocation. -/
theorem NormalizerCall.enter (ok : LinuxSeed.verify seed = true) (f : Deep w 248)
    (call : ∃ disp, HostPort.fetchCall seed (site+31) = some disp ∧
      HostPort.call w.env (site+31) sender disp = some (0x180,push w site sender))
    (req : Request seed w ev site (push w site sender)) (cmd : ev.command = 16)
    (staged : HostedProof.Guest ev.before (Normalize.input imp root))
    (bound : (Normalize.span imp root).length ≤ 786434) :
    ∃ target entered, NormalizerCall seed f imp root site sender target entered := by
  obtain ⟨target,entered,run⟩ := HostPort.Invoke.launch (x := push w site sender) ok f
    (by rw [req.rdx,cmd]; decide) (by rw [req.rdx,cmd]; decide) req.sp req.df
  have same : ProofDriver.Same (LinuxExec.view f.window entered).mem (Normalize.input imp root) :=
    fun i hi => (run.input req i hi).symm.trans (staged i hi)
  obtain ⟨large,data⟩ := Normalize.fields imp root
  refine ⟨target,entered,call,⟨ev.before,staged,fun _ => ?_⟩,run,?_,same,
    (same 524284 (by decide)).trans large,SelfHost.Stage1.At_frame data ?_⟩
  · exact ⟨req.site,req.ram,req.issued.trans cmd,req.rax,req.rdx.trans cmd,req.cf,req.zf,req.df,
      req.bp,req.base,req.limit,req.sp,req.resume,req.outer⟩
  · rw [← cmd]; exact run.slot req
  · exact fun i _ hi => same i (Nat.lt_trans hi (Normalize.room bound))

/-- Only calls through the reset are provided. The synthetic zero overlay
is used to lower the final store, not as a physical result. -/
theorem HostCall.normalizer (compile : HostCall j.seed d 23 (requestState s).mem ip caller start b)
    (front : HostedCompile.Resolve.Acquired j.seed j.input j.world j.root files
      (requestState s) u es imp root)
    (deep : Deep w HostedDriver.depth) (iso : HostPort.Nested.Isolated w) :
    ∃ f : Deep d.host 248, ∃ reset site sender target entered,
      HostedProof.Reset reset ∧
      thread j.seed d.host j.fuel j.input j.world [] start b (site+31) sender (es ++ [reset]) ∧
      Reads {j with files := files} d.host start b (site+31) sender (es ++ [reset]) ∧
      NormalizerCall j.seed f imp root site sender target entered := by
  obtain ⟨r,ev,go,reset,dispatch⟩ := Normalize.invoke front.ready.toInput (fun _ => 0)
  have calls : HostedCompile.Resolve.Schedule j.seed j.input j.world
      (HostedCompile.Resolve.names j.input.path j.root.dir files) (es ++ [r]) := by
    simpa only [List.append_nil] using front.calls.append (.silent (.reset reset) .nil)
  have services := calls.services (fuel := j.fuel)
  have path := front.path.trans go
  rw [← show (es ++ [r]) ++ [ev] = es ++ [r,ev] from List.append_assoc es [r] [ev]] at path
  have replies : HostPort.Replies ((es ++ [r]) ++ [ev]) := by
    refine List.forall_mem_append.mpr ⟨services.replies,?_⟩
    intro e hit fit i hi
    obtain rfl := List.mem_singleton.mp hit
    rw [dispatch.after,HostedProof.overlay]
    split
    · decide
    exact fit i hi
  have entry := compile.start (fun _ => 0)
  have machine := entry.install (HostedCompile.verified_code entry.verified).2
  have room : Deep d.host (256+131072) := d.host_deep deep
  have provide := services.provide entry.verified entry.stack room (iso.host d)
  obtain ⟨_,_,trace,_⟩ := path.lower_at entry.verified ⟨[],rfl⟩
    (a := ⟨fun _ => 0,(requestState s).mem⟩) rfl (entry.rel.fits (by decide : 23 ≤ 26)) replies
  have zero : HostedCompile.pc HostedCompile.B.entry = 0 := by
    simp [HostedCompile.pc,NamedControl.offset]
  rw [zero] at trace
  obtain ⟨_,_,sender,before,_,_,req,call,_⟩ :=
    (machine.issue entry.stack trace entry.rel services.contract.fragment provide).call
  have f : Deep d.host 248 := room.shorten (by decide)
  obtain ⟨target,entered,run⟩ := NormalizerCall.enter entry.verified f call req dispatch.command
    dispatch.input front.ready.bound
  exact ⟨f,r,_,sender,target,entered,reset,before,
    reads (room.shorten (by decide)) calls.sources calls.observed before,run⟩

/-- The closure identified by the reads is independent of the build's
proposed files and plan. Both CALLs use their predecessor's actual CPU. -/
structure Normalizer (j : Build) (w : Window) (prog : Bytes) (x : State)
    (files : Files) (imp root : Cells) : Prop where
  loaded : ProofInbox.load (observations j.input.env) j.input.path = some files
  resolved : Resolved true files imp root
  chain : ∃ y z s, ∃ d : Deep w 256, ∃ e : Deep d.host 256, ∃ f : Deep e.host 248,
    ∃ pc a ip caller start b n u es reset site sender target entered,
      Loaded j w prog x y z ∧ Launch j (initial w z) s ∧
      Driver.Start j.seed d z pc a ∧
      LinuxExec.Steps j.seed d.host.env pc a (ip+31) caller n ∧
      HostCall j.seed e 23 (requestState s).mem ip caller start b ∧
      HostedCompile.Resolve.Acquired j.seed j.input j.world j.root files (requestState s) u es imp root ∧
      HostedProof.Reset reset ∧
      thread j.seed e.host j.fuel j.input j.world [] start b (site+31) sender (es ++ [reset]) ∧
      Reads {j with files := files} e.host start b (site+31) sender (es ++ [reset]) ∧
      NormalizerCall j.seed f imp root site sender target entered

theorem Machine.normalizer (h : Machine j w prog x)
    (loaded : ProofInbox.load (observations j.input.env) j.input.path = some files)
    (res : Resolved true files imp root) : Normalizer j w prog x files imp root := by
  obtain ⟨y,z,s,l,launch⟩ := h.prepare
  obtain ⟨u,es,front⟩ := HostedCompile.Resolve.acquire h.verified scratch j.wr h.mount
    launch.ready.initial loaded res
  have d : Deep w 256 := h.deep.shorten (by decide)
  have deep : Deep d.host HostedDriver.depth := d.host_deep h.deep
  have e : Deep d.host 256 := deep.shorten (by decide)
  obtain ⟨pc,a,run⟩ := l.launch h d
  obtain ⟨ip,caller,start,b,n,before,compile⟩ := run.compiler launch e
  obtain ⟨f,reset,site,sender,target,entered,rest⟩ := compile.normalizer front deep (h.isolated.host d)
  exact ⟨loaded,res,y,z,s,d,e,f,pc,a,ip,caller,start,b,n,u,es,reset,site,sender,target,entered,
    l,launch,run,before,compile,front,rest⟩

end FormLang.Stage2.LinuxStart
