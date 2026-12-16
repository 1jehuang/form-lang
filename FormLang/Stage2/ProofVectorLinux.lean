import FormLang.Stage2.ProofPipeline
import FormLang.Stage2.ProofVector

/-! Stage the *Linux* compiler's actual reservation output, not a supplied
list of words, and transport the packet to the independent cold run. The
plan algorithm runs on that exact packet. Slot 37 and the caller copy
loops are modelled at the algorithm boundary, unlike slot 7. -/
namespace FormLang.Stage2.ProofVector
open Backend.Rv64 NativeBootstrap NativeTrapRun Simd.Relocation Simd.Relocation.VectorPlan
open Artifact (Bytes)
open NamedVector (Program)
open ProofGate (Files XCompiler)
open LinuxExec (State Window)

variable {files : Files} {q : ProofSource.Plan} {p : Program} {hw : World} {counter : Nat}
  {w : Window} {x y : State} {seed input image body file : Bytes} {m : Nat → Nat}
  {rows : List (List Nat)}

abbrev post (p : Program) (m : Nat → Nat) := overlay m (patched p.image (raw m))

structure Both (seed : Bytes) (w : Window) (x y : State) (hw : World) (counter : Nat) (p : Program)
    (m : Nat → Nat) (rows : List (List Nat)) (input image body file : Bytes) : Prop where
  linux : XCompiler seed p.text w x y
  cold : Scalar hw counter p m
  packet : ProofVector.packet p.records (LinuxExec.view w y).mem = ProofVector.packet p.records m
  reservation : raw (LinuxExec.view w y).mem = raw m
  emit : Emission p.image (raw (LinuxExec.view w y).mem) rows input image body
  stage : Staged p.records (LinuxExec.view w y).mem p.text.length input rows
    (patched p.image (raw (LinuxExec.view w y).mem))
  stageRV : Staged p.records m p.text.length input rows (patched p.image (raw m))
  installed : Reloaded (LinuxExec.view w y).mem (patched p.image (raw (LinuxExec.view w y).mem))
    p.text.length body file
  installedRV : Reloaded m (patched p.image (raw m)) p.text.length body file
  exact : (output m).take 0x5000 ++ body = file

theorem Source.both (src : Source files q p) (verified : LinuxSeed.verify seed = true)
    (entry : LinuxExec.Entry w x) (counter : Nat) (reliable : Reliable hw) :
    ∃ y m rows input image body file, Both seed w x y hw counter p m rows input image body file := by
  obtain ⟨m,rv⟩ := scalar src.admitted counter reliable
  obtain ⟨xs,lower,size,committed⟩ := rv.committed
  obtain ⟨data,_,codes,span⟩ := NamedScalar.framed (code := reserve p.image) src.admitted.output
  have eq : Artifact.codes data = p.text := codes
  obtain ⟨call,loaded,fits⟩ := ProofGate.setup_input entry eq span
  obtain ⟨start,n,y,t,addr,steps,ret,decision⟩ := LinuxExec.verified_decision verified call loaded fits
  have x86 : XCompiler seed p.text w x y := ⟨call,loaded,⟨start,n,t,addr,steps,ret⟩,decision⟩
  have builds : Builds p.text (.asm (reserve p.image)) xs :=
    ⟨src.admitted.scalar.1,src.admitted.scalar.2.2,lower,size⟩
  obtain ⟨record,commit⟩ := decision.result builds
  let z := (LinuxExec.view w y).mem
  have recorded : Recorded (reserve p.image) z := record
  have same : raw z = raw m := (ProofGate.emitted_payload commit lower size).trans
    (ProofGate.emitted_payload committed lower size).symm
  have head : output z = output m := commit.valid.2.2.2.trans committed.valid.2.2.2.symm
  obtain ⟨rs,i,a,b,emit,stage⟩ := from_ram src.admitted recorded commit lower size
  have other : Emission p.image (raw m) rs i a b := same ▸ emit
  have first := reloaded commit size emit.scalar.size.2 emit.payload
  refine ⟨y,m,rs,i,a,b,(output m).take 0x5000 ++ b,x86,rv,?_,same,emit,stage,
    staged src.admitted rv.recorded committed other,?_,rv.reloaded other,rfl⟩
  · change packet p.records z = _
    rw [packet,packet,same,recorded.snapshot,rv.recorded.snapshot,table_eq recorded,table_eq rv.recorded]
  · rw [← head]; exact first

variable (h : Both seed w x y hw counter p m rows input image body file)
include h

theorem Both.forward :
    ProofVector.forward p.records p.text.length (LinuxExec.view w y).mem =
      some (rows,patched p.image (raw m)) ∧
    ProofVector.forward p.records p.text.length m = some (rows,patched p.image (raw m)) := by
  exact ⟨h.stage.forward_eq.trans (by rw [h.reservation]),h.stageRV.forward_eq⟩

theorem Both.patched_ram :
    raw (post p (LinuxExec.view w y).mem) = patched p.image (raw m) ∧
    HostFile.candidate (post p (LinuxExec.view w y).mem) p.text.length = some file ∧
    HostFile.candidate (post p m) p.text.length = some file := by
  exact ⟨(changed h.emit.scalar.size.2).trans (by rw [h.reservation]),
    h.installed.candidate,h.installedRV.candidate⟩

omit h in
private theorem stage_jobs {code : List Nat} (src : Source files q p) (dirty : ProofDriver.RAM)
    (pre : rows.flatten.length ≤ 65536) (bound : code.length ≤ 241664) :
    ∃ h, ProofGate.Prepared q (snapshot q rows code) dirty h :=
  src.source.prepare (s := snapshot q rows code) rfl (Nat.le_trans pre (by decide)) bound dirty

theorem Both.setup (src : Source files q p) (dirty : ProofDriver.RAM) :
    ∃ h, ProofGate.Prepared q (snapshot q rows (raw (post p (LinuxExec.view w y).mem))) dirty h := by
  have pre := Nat.le_trans h.stage.passed.2.1 h.stage.width.2
  have hi := h.stage.guard.2.2
  change (LinuxExec.view w y).mem 5242879 ≤ 5489664 at hi
  have bound : (raw (post p (LinuxExec.view w y).mem)).length ≤ 241664 := by
    rw [post,changed h.emit.scalar.size.2,h.emit.scalar.size.2,raw_length]; omega
  exact stage_jobs (rows := rows) (code := raw (post p (LinuxExec.view w y).mem)) src dirty pre bound

end FormLang.Stage2.ProofVector
