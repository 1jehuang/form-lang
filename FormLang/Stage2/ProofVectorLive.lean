import FormLang.Stage2.ProofVectorLiveStop

/-!
# Consume the installed RV64V artifact on live physical RAM

The image, source, receipt and proof bytes are fixed before quantifying
over reset and RVV inputs. As in ProofVectorLiveMachine, these classify
normal execution and the first pending instruction only. No modeled trap
delivery, asynchronous events, partial faulting stores or timing claim.
-/
namespace FormLang.Stage2.ProofVector.Live
open Backend.Rv64 NativePhysical NativeTrapRun
open Simd (Word Regs Lane Reg Vec)
open Simd.VectorPatch (Machine Env Op)
open Simd.VectorMixed (execute)
open Boot (Input Start)
open Simd.VectorMixed (Path ScalarRAM unpack native observe Unbounded)
open Boot (Launch code bytes)
variable {file isa : Artifact.Bytes} {d : Input} {t : NativeBootStub.State} {e : Env}
  {i j k n : Nat} {c u b : CPU} {op : Op} {v : Machine} {p : NamedVector.Program}

private theorem take_run (h : Run d t e i c j u n) (le : k ≤ n) :
    ∃ a b, Run d t e i c a b k := by
  induction h generalizing k with
  | refl => obtain rfl := Nat.eq_zero_of_le_zero le; exact ⟨_,_,.refl⟩
  | step word exec _ ih =>
    cases k with
    | zero => exact ⟨_,_,.refl⟩
    | succ k =>
      obtain ⟨_,_,tail⟩ := ih (Nat.le_of_succ_le_succ le)
      exact ⟨_,_,.step word exec tail⟩

/-- The final state at any reached retirement count is unique, including
RAM outside the source observation. -/
def AtCount (d : Input) (t : NativeBootStub.State) (e : Env) (n : Nat) : Prop :=
  ∃ i c, Prefix d t e i c n ∧ ∀ j u, Prefix d t e j u n → i = j ∧ c = u

private theorem at_count (h : Prefix d t e i c n) (le : k ≤ n) : AtCount d t e k := by
  obtain ⟨_,_,run⟩ := take_run h le
  exact ⟨_,_,run,fun _ _ => run.unique⟩

theorem Stop.limit {m : Nat} (launch : Launch p isa file d t)
    (safe : ScalarRAM (unpack 8 isa) 0 d.source) (h : Stop d t e i c n) :
    (∃ j u, Prefix d t e j u m) ↔ m ≤ n := by
  constructor
  · rintro ⟨j,u,run⟩
    obtain ⟨_,count,_⟩ := (project launch safe h.path).factor
      ((stuck_iff launch safe h.path).mp h.stuck) (project launch safe run)
    omega
  exact take_run h.path

def Behavior (p : NamedVector.Program) (isa file : Artifact.Bytes) (d : Input)
    (t : NativeBootStub.State) (e : Env) : Prop :=
  (Boot.Capable e d ∧ Unbounded (Simd.VectorMixed.source (unpack 8 isa)) 0 d.source ∧
    (∀ n, AtCount d t e n) ∧ ∀ i c n, ¬ Stop d t e i c n) ∨
  ∃ i c n, Stop d t e i c n ∧ (∀ m, (∃ j u, Prefix d t e j u m) ↔ m ≤ n) ∧
    Resident file c.ram ∧ ∃ w op, Fetched t c.ram i w op ∧
      Boot.Cause p isa d e i (observe (c.project d)) op

theorem behavior (launch : Launch p isa file d t) (e : Env)
    (safe : ScalarRAM (unpack 8 isa) 0 d.source) : Behavior p isa file d t e := by
  rcases consume launch safe e with ⟨inf,ok,src,no⟩ | ⟨_,_,_,_,stop,image,cause⟩
  · refine .inl ⟨ok,src,?_,no⟩
    intro n
    obtain ⟨_,_,_,le,run⟩ := inf n
    exact at_count run le
  exact .inr ⟨_,_,_,stop,fun _ => stop.limit launch safe,image,cause⟩

def Consumer (p : NamedVector.Program) (isa file : Artifact.Bytes) : Prop :=
  ∀ d, ∃ t, Launch p isa file d t ∧ ∀ e, ScalarRAM (unpack 8 isa) 0 d.source →
    Boot.Behavior p isa file d t e ∧ Behavior p isa file d t e

theorem consumer (launch : ∀ d, ∃ t, Launch p isa file d t) : Consumer p isa file := by
  intro d
  obtain ⟨_,h⟩ := launch d
  exact ⟨_,h,fun e safe => ⟨h.consume e safe,behavior h e safe⟩⟩

end FormLang.Stage2.ProofVector.Live

namespace FormLang.Stage2.ProofGate.Vector
open Artifact (Bytes)
universe u

theorem Installed.live {b : Scalar.Host} {v : SimdGuest.Host.Window}
    {after : Bool × HostPath.Files} {s : HostPath.Parts} {file : Bytes}
    (h : Installed.{u} b v after s file) :
    ∃ d tr, Jobs.{u} b v d tr ∧ d.file = file ∧
      NativeFileProtocol.extract (d.mem v) d.program.text.length = some file ∧
      NativeFileProtocol.extract (ProofVector.post d.program d.cold) d.program.text.length = some file ∧
      (d.snapshot v).image = d.rows.flatten ∧
      ProofVector.Verified d.files (d.receipt b) file d.plan d.program d.cold d.rows
        d.packet d.image d.body ∧ ProofVector.Live.Consumer d.program d.image file := by
  obtain ⟨_,_,jobs,eq,linux,cold,isa,ok,boot⟩ := h.boot
  exact ⟨_,_,jobs,eq,linux,cold,isa,ok,ProofVector.Live.consumer boot⟩

end FormLang.Stage2.ProofGate.Vector
