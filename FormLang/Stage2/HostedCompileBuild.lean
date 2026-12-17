import FormLang.Stage2.HostedCompileReplay

/-!
# Exhaustive source and compiler outcomes on the normal ELF branch

After the module split, every local call is backed by a fresh native
execution. There is either no further command before the candidate or
one mapped vector execution. A build stop is never a request for proof
checking and rules out independent acceptance for *any* file.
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

inductive Tail (seed : Bytes) : List Event → Prop where
  | scalar : Tail seed []
  | vector {e : Event} (call : VectorCall seed e) : Tail seed [e]

theorem Tail.replies (tail : Tail seed fs) : HostPort.Replies fs := by
  intro e hit _
  cases tail with
  | scalar => cases hit
  | vector call =>
    cases List.mem_singleton.mp hit
    exact call.bounded

/-- There are only three service sequences before the proof gate. -/
structure Built (seed : Bytes) (files : Files) (p : Plan) (s t : St) (es : List Event)
    (snap : Snapshot) (file : Bytes) : Prop where
  chain : ∃ ws cs u g pre rest, Compilation seed p s ws cs u g pre ∧ Tail seed rest ∧
    Run B.compiled u B.final_image t rest ∧ es = pre ++ rest
  product : Product p t snap file
  replay : Agrees files p snap file
  args : Resolve.Arguments s t

namespace Built
variable (b : Built seed files p s t es snap file)
include b

theorem path : Run B.after_242 s B.final_image t es := by
  obtain ⟨_,_,_,_,_,_,c,_,last,rfl⟩ := b.chain
  exact Run.trans c.path last

theorem replies : HostPort.Replies es := by
  obtain ⟨_,_,_,_,_,_,c,tail,_,rfl⟩ := b.chain
  exact List.forall_mem_append.mpr ⟨c.calls.replies,tail.replies⟩

theorem fits (fit : Fits s) : Fits t := b.path.fits fit b.replies

end Built

structure Stopped (seed : Bytes) (files : Files) (s t : St) (es : List Event) : Prop where
  path : Run B.after_242 s B.halt t es
  calls : Locals seed es
  status : t.mem 75 ∈ [34,35,36,37,99]
  denied : Denied files
  args : Resolve.Arguments s t
  commands : let ns := es.map HostPort.Event.command
    (ns = [] ∧ t.mem 75 = 34) ∨ (ns = [1,8] ∧ t.mem 75 = 35) ∨
    (ns = [1,7] ∨ ns = [1,8,1,7]) ∧ (t.mem 75 = 36 ∨ t.mem 75 = 37 ∨ t.mem 75 = 99)

theorem ModuleReady.build (pre : ModuleReady p s) (ok : LinuxSeed.verify seed = true)
    (src : From true files p) (fit : Fits s) :
    (∃ t es, Stopped seed files s t es) ∨ ∃ t es snap file, Built seed files p s t es snap file := by
  cases select : supply p with
  | none =>
    obtain ⟨t,_,path,calls,keep,exit⟩ := pre.denied_framed ok src select
    refine .inl ⟨_,_,path,calls,?_,denied_input src select,keep,?_⟩
    · split at exit <;> simp [exit.2]
    split at exit
    · exact .inl ⟨by rw [exit.1]; rfl,exit.2⟩
    · exact .inr (.inl exit)
  | some arg =>
    obtain ⟨ws,cs⟩ := arg
    obtain ⟨t,g,es,c⟩ := pre.compile ok src select
    cases route src select with
    | scalar _ sel =>
      by_cases good : NativeBootstrap.Compiles cs
      · obtain ⟨_,_,build⟩ := good.build
        obtain ⟨last,product⟩ := c.result.scalar src rfl build
        exact .inr ⟨_,es,_,_,⟨_,_,_,_,_,_,c,.scalar,last,(List.append_nil es).symm⟩,
          product,Agrees.scalar src sel build,c.args.trans (fun i cell =>
            Simd.scalar_frame t i (by unfold Resolve.DriverWord at cell; omega))⟩
      obtain ⟨_,path,keep,bad⟩ := c.result.failure_framed good
      refine .inl ⟨_,_,Run.thenSilent c.path path,c.calls,?_,denied_scalar src sel good,c.args.trans keep,?_⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false]
        exact .inr (.inr bad)
      refine .inr (.inr ⟨?_,bad⟩)
      rw [c.commands,beforeRaw]
      split <;> simp
    | vector source =>
      obtain ⟨_,_,_,lower,_,hit,raw,call,handoff,product⟩ :=
        c.result.vector ok src source.admitted (c.fits fit)
      exact .inr ⟨_,_,_,_,⟨_,_,_,_,_,_,c,.vector call,handoff.path,rfl⟩,
        product,Agrees.vector source lower hit raw,c.args.trans call.arguments⟩

end FormLang.Stage2.HostedCompile
