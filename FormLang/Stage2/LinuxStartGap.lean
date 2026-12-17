import FormLang.Stage2.LinuxStartCommand
import FormLang.Stage2.HostedCompileResume
import FormLang.Stage2.ProofBudgetCut

/-!
# The Linux command at an incomplete proof audit

Stop at the first unaudited guest inside slot 21. The callers use the nested
stacks, and every earlier compiler service runs on its caller's machine.
Neither the proof service nor the compiler is required to return.
-/
namespace FormLang.Stage2.LinuxStart
open Artifact (Bytes)
open LinuxExec (State)
open HostPort (Window Stack Deep Event Mapped push)
open HostedDriver (Build Launch requestState)

/-- The decoded CALL and the selected host entry. Changing the unobserved
reply changes neither the dispatch state nor the entered CPU. -/
structure HostCall (bs : Bytes) {w : Window} (d : Deep w 256) (cmd : Nat) (m : Nat → Nat)
    (ip : Nat) (caller : State) (target : Nat) (entered : State) : Prop where
  call : ∃ disp, HostPort.fetchCall bs (ip+31) = some disp ∧
    HostPort.call w.env (ip+31) caller disp = some (0x180,push w ip caller)
  start : ∀ reply, HostPort.Nested.Start bs d ⟨cmd,m,reply⟩ ip (push w ip caller) target entered

variable {bs : Bytes} {w : Window} {cmd ip target : Nat} {m : Nat → Nat}
  {caller entered : State} {d : Deep w 256}

theorem HostCall.abi (h : HostCall bs d cmd m ip caller target entered) :
    ((push w ip caller).reg .rax).toNat = 9999 ∧ ((push w ip caller).reg .rdx).toNat = cmd ∧
    Mapped w (push w ip caller).mem m ∧ Mapped d.host entered.mem m := by
  have a := h.start m
  exact ⟨a.request.rax,a.request.rdx,a.request.ram,a.mapped⟩

/-- The final zero reply is used only to lower the named store. The
provider covers `es` alone. Discard the logical suffix at that CALL. -/
private theorem issue {n id pc : Nat} {p q : List (NamedControl.Cmd n)} {a : State}
    {init : Isa.MSt} {t : NamedScalar.State n} {es : List Event}
    {service : HostPort.Service} {body : HostPort.Implementation}
    (valid : NamedControl.Valid p) (machine : HostPort.Installed bs id pc (NamedControl.render p))
    (stack : Stack w) (d : Deep w 256) (rel : HostPort.Rel w a init a)
    (path : HostPort.SafePath p p (NamedScalar.view n init) q t (es ++ [⟨cmd,m,fun _ => 0⟩]))
    (events : HostPort.Fragment service [] es) (provide : HostPort.Provides bs w body [] es)
    (lo : 20 ≤ cmd) (hi : cmd ≤ 43) :
    ∃ ip caller target entered,
      HostPort.Realized bs w service body [] pc a (ip+31) caller es ∧
      HostCall bs d cmd m ip caller target entered := by
  have replies : HostPort.Replies (es ++ [⟨cmd,m,fun _ => 0⟩]) := by
    refine List.forall_mem_append.mpr ⟨events.replies,?_⟩
    intro ev hit
    obtain rfl := List.mem_singleton.mp hit
    exact fun _ _ _ => show 0 < 2^64 by decide
  obtain ⟨_,_,trace,_⟩ := path.simulate valid ⟨[],rfl⟩ (s := init) rfl (rel.fits valid.homes) replies
  have zero : (NamedControl.offset p p : Int) = 0 := by simp [NamedControl.offset]
  rw [zero] at trace
  obtain ⟨_,_,x,before,_,_,req,call,_⟩ := (machine.issue stack trace rel events provide).call
  obtain ⟨start,b,entry⟩ := req.host_start machine.verified d lo hi
  exact ⟨_,x,start,b,before,call,entry.reply⟩

variable {j : Build} {prog : Bytes} {x y z a b : State} {pc start : Nat}
  {s : HostedDriver.St} {u : HostedCompile.St} {es : List Event}

/-- There are no earlier driver events. The path to this CALL consists
solely of the driver's fetched instructions. -/
theorem Driver.Start.compiler (run : Start j.seed d z pc a) (launch : Launch j (initial w z) s)
    (e : Deep d.host 256) :
    ∃ ip caller start b n, LinuxExec.Steps j.seed d.host.env pc a (ip+31) caller n ∧
      HostCall j.seed e 23 (requestState s).mem ip caller start b := by
  have src := HostedDriver.verified_code run.verified
  have path := launch.path.silentThen (HostedDriver.normal_compile s launch.ready.normal (fun _ => 0))
  have empty : HostPort.Fragment (fun _ _ => False) [] [] :=
    ⟨.nil,by simp,by simp [HostPort.Replies]⟩
  have none : HostPort.Provides j.seed d.host (fun _ _ _ _ _ _ => False) [] [] := by
    intro pre ev post eq; simp at eq
  obtain ⟨ip,caller,start,b,before,call⟩ := issue (cmd := 23) (m := (requestState s).mem)
    (es := []) src.1.valid (run.install src.2) run.stack e run.rel path empty none (by decide) (by decide)
  cases before with
  | silent steps => exact ⟨ip,caller,start,b,_,steps,call⟩

/-- Start at this compiler CALL, including its selected address and actual
zeroed register bank. The calls before the audit are realized in order.
The last command's payload is exactly the RAM with the missing audit. -/
theorem HostCall.audit (compile : HostCall j.seed d 23 (requestState s).mem ip caller start b)
    (pending : HostedCompile.PendingAudit j.seed j.fuel j.input j.world j.root j.files j.plan
      (requestState s) u es) (deep : Deep w HostedDriver.depth) (iso : HostPort.Nested.Isolated w) :
    ProofDriver.Budget.Incomplete j.seed j.fuel (HostedCompile.sent u) ∧
    ∃ f : Deep d.host 256, ∃ site sender target entered,
      HostedCompile.thread j.seed d.host j.fuel j.input j.world [] start b (site+31) sender es ∧
      HostCall j.seed f 21 (HostedCompile.sent u) site sender target entered := by
  obtain ⟨path,services,problem⟩ := pending.cut
  have entry := compile.start (fun _ => 0)
  have src := HostedCompile.verified_code entry.verified
  have room : Deep d.host (256+131072) := d.host_deep deep
  have provide := services.provide entry.verified entry.stack room (iso.host d)
  obtain ⟨_,gate,_⟩ := HostedCompile.Gate.run u (fun _ => 0)
  have f : Deep d.host 256 := room.shorten (by decide)
  exact ⟨problem,f,issue (cmd := 21) (m := HostedCompile.sent u) src.1.valid (entry.install src.2)
    entry.stack f entry.rel (path.trans gate) services.contract.fragment provide (by decide) (by decide)⟩

/-- One physical prefix from the Linux driver's launch through entry to
the first guest without clearance. Intermediate PCs and CPUs are shared,
not just their views of the ABI. No reply at the gap is required. -/
structure PhysicalGap (j : Build) (w : Window) (z : State) (s : HostedDriver.St)
    (u : HostedCompile.St) (es : List Event) : Prop where
  chain : ∃ d : Deep w 256, ∃ e : Deep d.host 256, ∃ f : Deep e.host 256,
    ∃ pc a ip caller start b n site sender target entered,
      Driver.Start j.seed d z pc a ∧
      LinuxExec.Steps j.seed d.host.env pc a (ip+31) caller n ∧
      HostCall j.seed e 23 (requestState s).mem ip caller start b ∧
      HostedCompile.thread j.seed e.host j.fuel j.input j.world [] start b (site+31) sender es ∧
      HostCall j.seed f 21 (HostedCompile.sent u) site sender target entered ∧
      ∃ i guest m addr cpu, ProofGate.Port.FirstCall j.seed f.host j.fuel entered
        (HostedCompile.sent u) target i guest m addr cpu

/-- Missing measurement, not an observed rejection or a returned status. -/
structure Incomplete (j : Build) (w : Window) (prog : Bytes) (x : State) : Prop where
  cut : ∃ y z s u es, Loaded j w prog x y z ∧ Launch j (initial w z) s ∧
    HostedCompile.PendingAudit j.seed j.fuel j.input j.world j.root j.files j.plan
      (requestState s) u es ∧
    ProofDriver.Budget.Incomplete j.seed j.fuel (HostedCompile.sent u) ∧
    PhysicalGap j w z s u es

theorem Loaded.incomplete (l : Loaded j w prog x y z) (h : Setup j w prog x)
    (gap : HostedDriver.Gap j (initial w z)) : Incomplete j w prog x := by
  obtain ⟨s,u,es,launch,pending⟩ := gap
  have d : Deep w 256 := h.deep.shorten (by decide)
  have deep : Deep d.host HostedDriver.depth := d.host_deep h.deep
  have e : Deep d.host 256 := deep.shorten (by decide)
  obtain ⟨pc,a,run⟩ := l.enter h d
  obtain ⟨ip,caller,start,b,n,before,compile⟩ := run.compiler launch e
  obtain ⟨problem,f,site,sender,target,entered,thread,call⟩ :=
    compile.audit pending deep (h.isolated.host d)
  obtain ⟨_,src,prepared⟩ := pending.prepared
  have beginProof := call.start (HostedCompile.sent u)
  have room : Deep f.host 131072 := f.host_deep (e.host_deep deep)
  have first := ProofGate.Port.first_call run.verified src prepared problem beginProof.stack room
    beginProof.entry beginProof.mapped beginProof.slot
  exact ⟨y,z,s,u,es,l,launch,pending,problem,d,e,f,pc,a,ip,caller,start,b,n,site,sender,target,entered,
    run,before,compile,thread,call,first⟩

/-- Even in the original process's translation, every mapped word at
dispatch and at proof entry agrees with the request whose audit failed. -/
theorem Incomplete.request (h : Incomplete j w prog x) :
    ∃ u, ∃ d : Deep w 256, ∃ e : Deep d.host 256, ∃ f : Deep e.host 256,
    ∃ site sender target entered,
      HostCall j.seed f 21 (HostedCompile.sent u) site sender target entered ∧
      ProofDriver.Budget.audit j.seed j.fuel (HostedCompile.sent u) = false ∧
      ((push e.host site sender).reg .rax).toNat = 9999 ∧
      ((push e.host site sender).reg .rdx).toNat = 21 ∧
      Mapped w (push e.host site sender).mem (HostedCompile.sent u) ∧
      Mapped w entered.mem (HostedCompile.sent u) := by
  obtain ⟨_,_,_,u,_,_,_,_,problem,physical⟩ := h.cut
  obtain ⟨d,e,f,_,_,_,_,_,_,_,site,sender,target,entered,run,_,_,_,call,_⟩ := physical.chain
  obtain ⟨rax,rdx,dispatch,entry⟩ := call.abi
  exact ⟨u,d,e,f,site,sender,target,entered,call,
    (ProofDriver.Budget.incomplete_iff run.verified).mp problem,rax,rdx,
    d.host_mapped.mp (e.host_mapped.mp dispatch),
    d.host_mapped.mp (e.host_mapped.mp (f.host_mapped.mp entry))⟩

end FormLang.Stage2.LinuxStart
