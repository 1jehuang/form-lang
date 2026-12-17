import FormLang.Stage2.ProofVectorMemory
import FormLang.Stage2.SimdGuestSafety

/-!
# From two compiled reservations to one physical SIMD result

Here the copied-back words in the upper arena and the compact rows in
the lower arena coexist in the final translated memory. Both independent
byte extractions, the status guards and the proof inputs are derived.
The dispatch and copy loops between the actual calls are state constructors.
-/
namespace FormLang.Stage2.ProofVector
open Simd.Relocation Simd.Relocation.VectorPlan NativeBootstrap
open Artifact (Bytes)
open LinuxExec (State)
open ProofDriver (RAM Same)
open NamedVector (Program)
open SimdGuest (readPayload readRows)
open SimdGuest.Host (Window)

abbrev upper (v : Window) (s : State) := (LinuxExec.view v.toWindow s).mem
abbrev lowerRAM (v : Window) (s : State) := (SimdGuest.Host.view v s).mem

def start (v : Window) (x y : State) (p : Program) :=
  SimdGuest.Host.install v (reenter v.toWindow (ProofGate.setup v.toWindow x p.text) y)
    8500000 (packet p.records (upper v y))

def copy (v : Window) (z : State) :=
  LinuxExec.stage v.toWindow z NativePass.payload (readPayload (lowerRAM v z))

def quote (q : ProofSource.Plan) (v : Window) (z : State) : TermQuote.Snapshot :=
  ⟨readRows (lowerRAM v z),q.source.program,raw (upper v z)⟩

variable {seed file input image body : Bytes} {v : Window} {x y z : State}
  {p : Program} {q : ProofSource.Plan} {m : RAM} {rows : List (List Nat)}
  {hw : NativeTrapRun.World} {counter : Nat} {files : ProofGate.Files}

/-- No output cells are supplied to the entry theorem. -/
theorem Both.entry (both : Both seed v.toWindow x y hw counter p m rows input image body file) :
    SimdGuest.Host.Entry v (start v x y p) ∧
      Same (upper v (start v x y p)) (upper v y) ∧
      Same (lowerRAM v (start v x y p))
        (SimdGuest.stage (lowerRAM v (reenter v.toWindow (ProofGate.setup v.toWindow x p.text) y))
          p.records (upper v y)) := by
  obtain ⟨_,_,_,_,_,ret⟩ := both.linux.ran
  obtain ⟨ready,loaded⟩ := SimdGuest.install_packet (reenter_entry (v := v) both.linux.entry ret) both.stage
  refine ⟨ready,?_,loaded⟩
  intro i hi
  exact (install_upper v _ (Nat.le_trans both.stage.room (by decide)) i hi).trans
    (reenter_upper _ _ _ i hi)

structure Copied (seed : Bytes) (v : Window) (x y z : State) (p : Program)
    (m : RAM) (rows : List (List Nat)) (file : Bytes) : Prop where
  run : SimdGuest.Invocation seed v (start v x y p) z
  issued : SimdGuest.Consumed p (upper v y) m rows file (lowerRAM v z)
  retained : Same (upper v z) (upper v y)
  written : Same (upper v (copy v z)) (overlay (upper v y) (readPayload (lowerRAM v z)))
  lower : Same (lowerRAM v (copy v z)) (lowerRAM v z)
  isa : readRows (lowerRAM v (copy v z)) = rows.flatten
  payload : raw (upper v (copy v z)) = patched p.image (raw m)
  candidate : HostFile.candidate (upper v (copy v z)) p.text.length = some file
  linux : NativeFileProtocol.extract (upper v (copy v z)) p.text.length = some file
  cold : NativeFileProtocol.extract (post p m) p.text.length = some file

theorem Copied.quote_eq (c : Copied seed v x y z p m rows file) (q : ProofSource.Plan) :
    quote q v (copy v z) = snapshot q rows (patched p.image (raw m)) := by
  rw [quote,c.isa,c.payload]; rfl


variable (both : Both seed v.toWindow x y hw counter p m rows input image body file)
include both

theorem Both.copied (src : Source files q p) (ok : LinuxSeed.verify seed = true) :
    ∃ z, Copied seed v x y z p m rows file := by
  obtain ⟨entry,up,data⟩ := both.entry
  obtain ⟨z,run,got⟩ := both.simd_run src ok entry (SimdGuest.safe_of_entry ok entry) data
  have same : Same (upper v z) (upper v y) := fun _ hi => (run.upper _ hi).trans (up _ hi)
  have sizeEq : (readPayload (lowerRAM v z)).length = (raw (upper v y)).length :=
    (congrArg List.length got.payload).trans both.emit.scalar.size.2
  have room : NativePass.payload + (readPayload (lowerRAM v z)).length ≤ LinuxSeed.guestWords := by
    have bound : upper v y 5242879 ≤ 5489664 := both.stage.guard.2.2
    rw [sizeEq,raw_length]
    change 5248000 + (upper v y 5242879 - 5248000) ≤ 16777216
    omega
  have fits := patch_narrow got.installed sizeEq
  have written := stage_patch v.toWindow z same room fits
  obtain ⟨cand,payload⟩ := candidate_same written got.installed
  have lower := stage_lower v z room
  refine ⟨z,run,got,same,written,lower,?_,?_,cand,candidate_extract cand (unsigned_view _ _),?_⟩
  · obtain ⟨legal,_⟩ := SimdGuest.staged src.admitted both.stage both.emit data
    have limit := legal.output_room both.emit.compacted
    rw [both.reservation] at limit
    exact (got.published.same limit lower).readback.1
  · exact payload.trans ((changed sizeEq).trans got.published.readback.2)
  · apply candidate_extract both.installedRV.candidate
    apply unsigned_overlay
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := both.cold.machine
      exact ramCells_unsigned _
    · rw [←got.published.readback.2]; exact fits

theorem Both.prepared (src : Source files q p) (c : Copied seed v x y z p m rows file)
    (dirty : RAM) : ∃ h, ProofGate.Prepared q (quote q v (copy v z)) dirty h := by
  obtain ⟨h,prepared⟩ := both.setup src dirty
  rw [both.patched_ram.1] at prepared
  rw [c.quote_eq]
  exact ⟨h,prepared⟩

/-- A verifier accepting any file, not necessarily the one we produced,
must be checking this very snapshot and these post-overwrite bytes. -/
theorem Both.verify_iff (src : Source files q p) (c : Copied seed v x y z p m rows file)
    {t : ProofGate.Transcript} {other : Bytes} :
    verify files t other = true ↔
      ProofGate.Passed true q (quote q v (copy v z)) t ∧ file = other := by
  have emit := both.emit
  rw [both.reservation] at emit
  rw [src.agreement both.cold emit,c.quote_eq,both.exact]

end FormLang.Stage2.ProofVector
