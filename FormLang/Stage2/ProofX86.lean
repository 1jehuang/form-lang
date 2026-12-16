import FormLang.Stage2.ProofHosted
import FormLang.Stage2.LinuxExecDecision
import FormLang.Stage2.LinuxExecStage

/-! Run compiler slot 7 from the checked Linux file. All selected inputs,
including rejected raw ISA lowerings, return to the host. We compare *all*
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
  decision : Compilation cs (LinuxExec.view w y).mem

theorem XCompiler.cleared (h : XCompiler seed cs w x y) (bad : ¬Admitted cs) :
    (LinuxExec.view w y).mem LENW = 0 ∧ (LinuxExec.view w y).mem (NativeElf.base-1) = 0 ∧
    HostFile.candidate (LinuxExec.view w y).mem cs.length = none := by
  have no : ¬Compiles cs := fun ok => by obtain ⟨_,_,b⟩ := ok.build; exact bad b.admitted
  exact ⟨h.decision.cleared bad,h.decision.refused no,h.decision.none no⟩

/-- Up to the compiler return and the receipt gate, including the full
proof of the candidate, relocation table, and application on every grant. -/
structure XResult (seed : Bytes) (obs : Observations) (path : Path) (files : Files)
    (cs : List Nat) (w : Window) (x y : State) : Prop where
  started : launch seed obs path = some (files,cs)
  machine : XCompiler seed cs w x y

theorem XResult.effects (h : XResult seed obs path files cs w x y) :
    Exact seed obs path (LinuxExec.view w y).mem := decision_exact h.started h.machine.decision

theorem XResult.compiled (h : XResult seed obs path files cs w x y) (tr : Transcript) (bs : Bytes)
    (pass : receipt seed obs path tr bs = true) :
    let m := (LinuxExec.view w y).mem
    HostFile.candidate m cs.length = some bs ∧
      ∃ p ast xs, Verified files tr bs p cs ast xs ∧ Recorded (Isa.compile ast) m ∧
        Commit m cs.length bs ∧ Application ast bs ∧ Runnable ast bs ∧
          ∀ d r, Outcome true files p ast xs m cs.length tr d r := by
  obtain ⟨p,ast,xs,src,b⟩ := receipt_build h.started pass
  cases src.exact
  obtain ⟨r,c⟩ := h.machine.decision.result b
  have app := application_correct b.lower b.size
  exact ⟨h.machine.decision.candidate b,p,ast,xs,src,r,c,app,app.live (image_fits b.size),
    fun _ _ => outcome src.source r c b.lower b.size⟩

theorem launch_x86 (started : launch seed obs path = some (files,cs)) (entry : LinuxExec.Entry w x) :
    ∃ y, XResult seed obs path files cs w x y := by
  obtain ⟨verified,_,_,src,input⟩ := launch_iff.mp started
  obtain ⟨_,_,codes,span⟩ := input.framed src
  obtain ⟨atCall,loaded,fits⟩ := setup_input entry codes span
  obtain ⟨start,n,z,u,addr,ran,ret,decision⟩ := LinuxExec.verified_decision verified atCall loaded fits
  exact ⟨z,started,atCall,loaded,⟨start,n,u,addr,ran,ret⟩,decision⟩

/-- The returned Linux guest and the stopped decoded RV64 run agree even
*before* checking any proof. Both reject on the same bad lowerings, and
agree on the complete candidate even if no evidence ever authorizes it. -/
theorem dual (started : launch seed obs path = some (files,cs))
    (entry : LinuxExec.Entry w x) (counter : Nat) (allowed : Reliable hw) :
    ∃ y cells, XResult seed obs path files cs w x y ∧ Machine seed hw counter cs cells ∧
      Compilation cs cells ∧ Exact seed obs path cells ∧
      HostFile.candidate (LinuxExec.view w y).mem cs.length = NativeFileProtocol.extract cells cs.length ∧
      ∀ t d r, attempt seed obs path (LinuxExec.view w y).mem t d r =
        attempt seed obs path cells t d r := by
  obtain ⟨z,post⟩ := launch_x86 started entry
  obtain ⟨v,rv,decision,extracted,exactRV⟩ := launch_exact started counter allowed
  exact ⟨z,v,post,rv,decision,exactRV,(post.machine.decision.agree decision).trans extracted,
    fun _ _ _ => post.effects.agree exactRV⟩

end FormLang.Stage2.ProofGate
