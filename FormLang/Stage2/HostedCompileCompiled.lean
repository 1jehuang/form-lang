import FormLang.Stage2.HostedCompileSupply
import FormLang.Stage2.HostedCompileSimdStage

/-!
# From the module return to the actual slot 7 return

One compiler decision for either kind of source. The terminal memory of
that execution is the guest half of the state at the next branch. The
normalized program, proof jobs, and any captured vector plan survive in
the host half. The decision includes backend and frontend failures.
-/
namespace FormLang.Stage2.HostedCompile
open SelfHost SelfHost.Stage1
open ProofDriver (RAM read read_at read_eq write)
open LinuxSeed (verify)
open RegisterGuest (Produced translation visible)
open NamedScalar (sysA)
open HostedProof (Guest Dispatch)

variable {seed : Artifact.Bytes} {s t : St} {xs cs ws : List Nat} {code : List Isa.Instr}
  {r d : Event} {g m : RAM} {es fs : List Event}
open ProofSource (Plan)
open ProofGate (From Files)

variable {files : Files} {p : Plan} {u : St}

structure Compiled (p : Plan) (ws cs : List Nat) (s : St) (g : RAM) : Prop where
  input : Simd.Input s
  ext : s.regs R.ext ≠ 0
  n : s.regs R.n = cs.length
  counted : s.mem 77 = cs.length
  split : s.mem 8500000 = ws.length
  plan : Simd.plan s = ws
  pending : Pending p s.mem
  guest : Guest s.mem g
  decision : NativeBootstrap.Compilation cs g

theorem Supplied.finish (h : Supplied p s ws cs) (src : From true files p)
    (report : NativeBootstrap.Compilation cs g) : Compiled p ws cs (Raw.returned s cs g) g := by
  have n := (Raw.regs s cs g R.n (by decide)).trans h.input.len
  have split := (Raw.keep s cs g 8500000 (by decide) (by decide)).trans h.split
  have rows : At (Raw.returned s cs g).mem 8500003 ws := by
    have bound := h.bound
    exact At_frame h.plan fun a lo hi => Raw.keep s cs g a (by omega) (by omega)
  refine ⟨⟨(Raw.regs _ _ _ _ (by decide)).trans h.kind,(Raw.regs _ _ _ _ (by decide)).trans h.image,
    n ▸ h.input.bound,split ▸ h.bound⟩,?_,n,Raw.length h.input g,split,?_,
    h.pending.keep src (fun i lo hi => Raw.keep _ _ _ _ (by omega) (by omega)),Raw.guest _ _ _,report⟩
  · rw [Raw.regs _ _ _ _ (by decide)]; exact h.ext
  rw [Simd.plan,split,read_eq rows]

structure Compilation (seed : Artifact.Bytes) (p : Plan) (s : St) (ws cs : List Nat)
    (t : St) (g : RAM) (es : List Event) : Prop where
  source : supply p = some (ws,cs)
  path : Run B.after_242 s B.compiled t es
  calls : Locals seed es
  commands : es.map HostPort.Event.command = beforeRaw p ++ [1,7]
  result : Compiled p ws cs t g
  args : Resolve.Arguments s t

theorem ModuleReady.compile (pre : ModuleReady p s) (ok : verify seed = true)
    (src : From true files p) (yes : supply p = some (ws,cs)) :
    ∃ t g es, Compilation seed p s ws cs t g es := by
  obtain ⟨u,_,path,calls,order,args,h⟩ := pre.select_framed ok src yes
  obtain ⟨g,_,last,more,cmds,report⟩ := Raw.run ok h.input h.text h.internal
  exact ⟨_,_,_,yes,Run.trans path last,calls.append more,by rw [List.map_append,order,cmds],
    h.finish src report,args.trans (by
      intro i cell
      unfold Resolve.DriverWord at cell
      rw [Raw.frame _ _ _ (by omega) (by omega),Raw.counted,Isa.upd,ite_eq_right (by omega)])⟩

theorem Compilation.fits (c : Compilation seed p s ws cs t g es) (fit : HostPort.Fits s) :
    HostPort.Fits t := c.path.fits fit c.calls.replies

theorem Compilation.candidate (c : Compilation seed p s ws cs t g es) {file : Artifact.Bytes} :
    HostFile.candidate g (t.mem 77) = some file ↔ ∃ ast rv, NativeBootstrap.Builds cs ast rv ∧
      (NativeBootstrap.compilerImage rv).data.toList = file := by
  rw [c.result.counted]
  exact c.result.decision.iff

end FormLang.Stage2.HostedCompile
