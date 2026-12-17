import FormLang.Stage2.HostedCompileSimdVector
import FormLang.Stage2.HostedCompileSimdPending
import FormLang.Stage2.SimdGuestSafety
import FormLang.Stage2.HostPortRel

/-!
# Slot 23 from `compiled` to `final_image` or `halt`

`run` computes the complete safe path for arbitrary compiler words and
an arbitrary reply. `physical` specializes it to the staged domain: the
actual command memory must be mapped at slot 37 entry. The only reply is
the full view after the verified RET. No output, successful status, upper
window preservation or installation hypothesis is required. The mapping
and private dispatch ABI remain distinct obligations of the host.
-/
namespace FormLang.Stage2.HostedCompile.Simd
open ProofDriver (RAM Same)
open HostedProof (Guest)
open NativeBootstrap (output)
open FormLang.Simd.Relocation FormLang.Simd.Relocation.VectorPlan
open Artifact (Bytes)
open LinuxExec (State)
open HostPort (Window Mapped view)

variable {seed input image body : Bytes} {w : Window} {x y : State} {s : St} {m g : RAM}
  {p : NamedVector.Program} {rs : List (List Nat)} {src : NamedParse.Bytes} {code : List Nat}

/-- The candidate, compact ISA and patched payload all live in the same
state handed to `final_image`. `g` is the original compiler guest RAM. -/
structure Handoff (s : St) (g m : RAM) (p : NamedVector.Program) (rs : List (List Nat)) : Prop where
  ready : Ready s
  passed : Passed s m
  path : Run B.compiled s B.final_image (installed s m) [event s m]
  input : Candidate.Input (installed s m)
  valid : Candidate.Valid (installed s m)
  image : Candidate.image (installed s m) = rs.flatten
  payload : Candidate.payload (installed s m) = patched p.image (ProofVector.raw g)
  elf : Candidate.elf (installed s m) =
    NativePublication.words (ProofVector.overlay g (patched p.image (ProofVector.raw g)))
  overlay : Guest (installed s m).mem (ProofVector.overlay g (patched p.image (ProofVector.raw g)))
  published : SimdGuest.Published rs (patched p.image (ProofVector.raw g)) m
  original : HostFile.candidate g p.text.length = some (output g)

theorem Handoff.packet (h : Handoff s g m p rs) (q : ProofSource.Plan) :
    HostedCompile.packet q (installed s m) =
      ProofVector.snapshot q rs (patched p.image (ProofVector.raw g)) := by
  rw [HostedCompile.packet,h.image,h.payload]
  rfl

theorem Handoff.bytes (h : Handoff s g m p rs)
    (emit : Emission p.image (ProofVector.raw g) rs input image body) :
    Backend.Rv64.words32 (Candidate.elf (installed s m)) = (output g).take 0x5000 ++ body := by
  have out := ProofVector.recheck h.original emit.scalar.size.2 emit.payload
  rw [h.elf]
  exact (HostFile.candidate_exact.mp out).2.2.2

/-- Although slot 37 addresses the lower half, its actual invocation
frames every word of the upper half in the same physical mapping. -/
theorem invocation_guest (pre : Input s) (h : Ready s) (guest : Guest s.mem g)
    (mapped : Mapped w x.mem (request s)) (call : SimdGuest.Invocation seed w x y) :
    Guest (view w y).mem g := by
  intro i hi
  have eq : (view w x).mem (LinuxSeed.guestWords+i) = request s (LinuxSeed.guestWords+i) :=
    mapped _ (by unfold LinuxSeed.guestWords LinuxSeed.hostWords; omega)
  exact (HostPort.view_upper w y i).trans ((call.upper i hi).trans
    ((HostPort.view_upper w x i).symm.trans (eq.trans (request_guest pre h guest i hi))))

private theorem physical_input (guest : Guest s.mem g) (source : plan s = p.records)
    (size : s.regs R.n = p.text.length) (admit : NamedVector.Admitted src p)
    (posted : ProofVector.Staged p.records g p.text.length input rs code)
    (emit : Emission p.image (ProofVector.raw g) rs input image body)
    (mapped : Mapped w x.mem (request s)) :
    Ready s ∧ SimdGuest.Input p.image (ProofVector.raw g) ∧
      SelfHost.At (view w x).mem 8500000 (SimdGuest.reservation p.image (ProofVector.raw g)) := by
  have split : s.mem 8500000 = p.records.length := by rw [← source,plan,ProofDriver.read_length]
  have h := ready_of_staged guest split size posted
  have same : Same (view w x).mem (SimdGuest.stage (Isa.upd (Isa.upd s.mem 75 99) 9999 37) p.records g) := by
    rw [← request_stage h guest source]
    exact fun i hi => mapped i (Nat.lt_trans hi (by decide))
  exact ⟨h,SimdGuest.staged admit posted emit same⟩

private theorem finish (pre : Input s) (ext : s.regs R.ext ≠ 0) (guest : Guest s.mem g)
    (h : Ready s) (posted : ProofVector.Staged p.records g p.text.length input rs code)
    (emit : Emission p.image (ProofVector.raw g) rs input image body)
    (narrow : NativePublication.narrowOK g) (post : Guest m g)
    (pub : SimdGuest.Published rs (patched p.image (ProofVector.raw g)) m) : Handoff s g m p rs := by
  have pass : Passed s m := by
    refine ⟨?_,?_,?_⟩
    · rw [pub.split]; exact posted.passed.1
    · rw [pub.split,width_isa guest]; exact posted.passed.2.1
    · rw [pub.total,pub.split,emit.scalar.size.2,limit_raw guest]
  have align : 4 ∣ m 524285 := by rw [pub.split,(compact_size emit.compacted).2]; exact ⟨_,rfl⟩
  have upper := pass.overlay post
  rw [pub.readback.2] at upper
  have original : HostFile.candidate g p.text.length = some (output g) :=
    HostFile.candidate_exact.mpr ⟨posted.guard.1,posted.guard.2,narrow,rfl⟩
  have hit := ProofVector.recheck original emit.scalar.size.2 emit.payload
  obtain ⟨valid,elf,payload,_⟩ := candidate_guest upper hit
  exact ⟨h,pass,accepted pre h pass,installed_input pre h pass ext align,valid,
    (installed_image h pass).trans pub.readback.1,payload.trans (ProofVector.changed emit.scalar.size.2),
    elf,upper,pub,original⟩

/-- Every actual return on this packet, irrespective of instruction count.
The emission describes the scalar reservation and mathematical compaction,
not the reply to the command. The latter is proved from the fetched steps. -/
theorem physical (ok : LinuxSeed.verify seed = true) (pre : Input s) (ext : s.regs R.ext ≠ 0)
    (guest : Guest s.mem g) (source : plan s = p.records) (size : s.regs R.n = p.text.length)
    (admit : NamedVector.Admitted src p) (posted : ProofVector.Staged p.records g p.text.length input rs code)
    (emit : Emission p.image (ProofVector.raw g) rs input image body)
    (narrow : NativePublication.narrowOK g) (mapped : Mapped w x.mem (request s))
    (call : SimdGuest.Invocation seed w x y) : Handoff s g (view w y).mem p rs := by
  obtain ⟨h,legal,data⟩ := physical_input guest source size admit posted emit mapped
  obtain ⟨_,_,_,_,addr,_,steps,_⟩ := call.execution
  have pub := SimdGuest.verified_return ok call.entry (SimdGuest.safe_of_entry ok call.entry)
    legal emit.compacted data addr steps
  exact finish pre ext guest h posted emit narrow (invocation_guest pre h guest mapped call) pub

/-- Construct the physical invocation as well when only its mapped entry is given. -/
theorem physical_run (ok : LinuxSeed.verify seed = true) (pre : Input s) (ext : s.regs R.ext ≠ 0)
    (guest : Guest s.mem g) (source : plan s = p.records) (size : s.regs R.n = p.text.length)
    (admit : NamedVector.Admitted src p) (posted : ProofVector.Staged p.records g p.text.length input rs code)
    (emit : Emission p.image (ProofVector.raw g) rs input image body)
    (narrow : NativePublication.narrowOK g) (mapped : Mapped w x.mem (request s))
    (entry : HostPort.Entry w x) :
    ∃ y, SimdGuest.Invocation seed w x y ∧ Handoff s g (view w y).mem p rs := by
  obtain ⟨h,legal,data⟩ := physical_input guest source size admit posted emit mapped
  obtain ⟨y,call,pub⟩ := SimdGuest.verified_run_of_entry ok entry legal emit.compacted data
  exact ⟨y,call,finish pre ext guest h posted emit narrow (invocation_guest pre h guest mapped call) pub⟩

end FormLang.Stage2.HostedCompile.Simd
