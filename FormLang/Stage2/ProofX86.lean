import FormLang.Stage2.ProofHosted
import FormLang.Stage2.LinuxExecCompiler
import FormLang.Stage2.LinuxExecStage

/-! Run compiler slot 7 from the checked Linux file. Both the ordinary
build and the bad-frontend case return to the host. We compare *all*
receipt and file-service effects with the independent live RV64 run,
not every register or every scratch cell. The launcher and staged input
stores remain caller cuts. Neither a proof verdict nor successful I/O is
a premise of dispatch. -/
namespace FormLang.Stage2.ProofGate
open NativeBootstrap NativeTrapRun ProofSource
open ProofInbox (Observations Path)
open LinuxExec (State Window)
open Artifact (Bytes)

variable {seed file : Bytes} {obs : Observations} {path : Path}
  {files : Files} {cs : List Nat} {t : Transcript} {w : Window} {x y : State}
  {hw : World} {cells : Nat → Nat}

def setup (w : Window) (x : State) (cs : List Nat) :=
  LinuxExec.stage w x Front.TXT (cs ++ [0])

theorem setup_input {data frame : Bytes} (entry : LinuxExec.Entry w x)
    (codes : Artifact.codes data = cs) (span : Artifact.input data = some frame) :
    LinuxExec.Entry w (setup w x cs) ∧ Loaded cs (LinuxExec.view w (setup w x cs)) ∧
    ∀ v ∈ cs, v < 2^32 := by
  subst cs
  unfold Artifact.input at span
  split at span <;> try contradiction
  rename_i limits
  have max := limits.2.1
  have fits (v) (hit : v ∈ Artifact.codes data) : v < 2^32 := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hit
    exact Nat.lt_trans b.toNat_lt (by decide)
  have room : Front.TXT + (Artifact.codes data ++ [0]).length ≤ LinuxSeed.guestWords := by
    simp only [Artifact.codes,List.length_append,List.length_map,List.length_cons,List.length_nil]
    unfold Resource.maxText at max
    unfold Front.TXT LinuxSeed.guestWords
    omega
  have small (v) (hit : v ∈ Artifact.codes data ++ [0]) : v < 2^64 := by
    rcases List.mem_append.mp hit with h | h
    · exact Nat.lt_trans (fits v h) (by decide)
    · cases List.mem_singleton.mp h; decide
  obtain ⟨ready,placed⟩ := entry.staged room small
  refine ⟨ready,⟨?_,by rw [Artifact.codes,List.length_map]; exact max,placed⟩,fits⟩
  intro c hit zero
  obtain ⟨b,mem,rfl⟩ := List.mem_map.mp hit
  have eq : b = 0 := UInt8.toNat_inj.mp zero
  exact limits.2.2 (eq ▸ mem)

/-- The precondition mentions only the caller's mapping and entry, not a
pre-existing loaded source or guest result. -/
structure XCompiler (seed : Bytes) (cs : List Nat) (w : Window) (x y : State) : Prop where
  entry : LinuxExec.Entry w (setup w x cs)
  loaded : Loaded cs (LinuxExec.view w (setup w x cs))
  ran : ∃ start n state, LinuxSeed.address seed 7 = some (LinuxSeed.imageBase + start) ∧
    LinuxExec.Steps seed w.env start (setup w x cs) LinuxExec.returnIP y (n+1) ∧
    LinuxExec.Returned w (setup w x cs) state y start
  cleared : ¬Admitted cs → (LinuxExec.view w y).mem LENW = 0 ∧
    (LinuxExec.view w y).mem (NativeElf.base-1) = 0 ∧
    HostFile.candidate (LinuxExec.view w y).mem cs.length = none

/-- Up to the compiler return and the receipt gate, including the full
proof of the candidate, relocation table, and application on every grant. -/
structure XResult (seed : Bytes) (obs : Observations) (path : Path) (files : Files)
    (cs : List Nat) (w : Window) (x y : State) : Prop where
  started : launch seed obs path = some (files,cs)
  machine : XCompiler seed cs w x y
  effects : Exact seed obs path (LinuxExec.view w y).mem
  compiled : ∀ t bs, receipt seed obs path t bs = true →
    let m := (LinuxExec.view w y).mem
    HostFile.candidate m cs.length = some bs ∧
      ∃ p ast xs, Verified files t bs p cs ast xs ∧ Recorded (Isa.compile ast) m ∧
        Commit m cs.length bs ∧ Application ast bs ∧ Runnable ast bs ∧
          ∀ d r, Outcome true files p ast xs m cs.length t d r

theorem launch_x86 (domain : Ordinary seed obs path)
    (started : launch seed obs path = some (files,cs)) (entry : LinuxExec.Entry w x) :
    ∃ y, XResult seed obs path files cs w x y := by
  obtain ⟨verified,_,p,src,input⟩ := launch_iff.mp started
  obtain ⟨_,_,codes,span⟩ := input.framed src
  obtain ⟨atCall,loaded,fits⟩ := setup_input entry codes span
  by_cases good : Admitted cs
  · obtain ⟨ast,parsed⟩ := Option.isSome_iff_exists.mp good.1
    obtain ⟨xs,lower,size⟩ := domain.lowered started src input parsed good.2
    obtain ⟨start,n,z,u,addr,ran,ret,r,c,cand⟩ :=
      LinuxExec.verified_compile verified atCall loaded fits parsed good.2 lower size
    have post := fun t d req => outcome (t := t) (dir := d) (req := req) src r c lower size
    refine ⟨z,started,⟨atCall,loaded,⟨start,n,u,addr,ran,ret⟩,fun no => (no good).elim⟩,
      Exact.compiled started src input parsed good.2 lower size post,?_⟩
    intro tr bs pass
    obtain ⟨ok,rfl⟩ := (receipt_at started src input parsed good.2 lower size).mp pass
    have app := application_correct lower size
    exact ⟨cand,p,ast,xs,⟨src,input,good.2,parsed,lower,size,ok,rfl⟩,r,c,app,
      app.live (image_fits size),post tr⟩
  · obtain ⟨start,n,z,u,addr,ran,ret,zero,clear,no⟩ :=
      LinuxExec.verified_reject verified atCall loaded fits good
    exact ⟨z,started,⟨atCall,loaded,⟨start,n,u,addr,ran,ret⟩,fun _ => ⟨zero,clear,no⟩⟩,
      Exact.cleared started good zero,fun _ _ h => (reject_receipt started good h).elim⟩

/-- The independently checked receipt fixes the one ordinary lowering.
In particular the receipt-to-execution direction has no coverage premise. -/
theorem receipt_domain (pass : receipt seed obs path t file = true) : Ordinary seed obs path := by
  obtain ⟨_,_,started,_,_,xs,proof⟩ := receipt_launch pass
  intro fs text p ast called _ _ parsed _
  cases Option.some.inj (started.symm.trans called)
  cases Option.some.inj (proof.parsed.symm.trans parsed)
  exact ⟨_,proof.lower,proof.size⟩

/-- One verified seed and one path. Exact agreement includes previously
successful transcripts reused on other requests, stale proof data, failed
references, short writes, and every cleanup result. -/
theorem dual (domain : Ordinary seed obs path) (started : launch seed obs path = some (files,cs))
    (entry : LinuxExec.Entry w x) (counter : Nat) (allowed : Reliable hw) :
    ∃ y cells, XResult seed obs path files cs w x y ∧ Machine seed hw counter cs cells ∧
      Exact seed obs path cells ∧
      (∀ t bs, receipt seed obs path t bs = true →
        HostFile.candidate (LinuxExec.view w y).mem cs.length = some bs ∧
        NativeFileProtocol.extract cells cs.length = some bs) ∧
      ∀ t d r, attempt seed obs path (LinuxExec.view w y).mem t d r =
        attempt seed obs path cells t d r := by
  obtain ⟨z,post⟩ := launch_x86 domain started entry
  obtain ⟨v,rv,exactRV,extracted⟩ := launch_exact domain started counter allowed
  exact ⟨z,v,post,rv,exactRV,fun tr bs ok =>
    ⟨(post.compiled tr bs ok).1,(extracted tr bs ok).1⟩,fun _ _ _ => post.effects.agree exactRV⟩

end FormLang.Stage2.ProofGate
