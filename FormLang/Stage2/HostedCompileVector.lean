import FormLang.Stage2.HostedCompileStreams
import FormLang.Stage2.HostedCompileSimd
import FormLang.Stage2.ProofHostArena

/-!
# The vector branch of the actual compiler caller

The same slot 7 return supplies the reserve ISA, relocation table and raw
payload. A valid named vector program implies a fitting scalar build. No
new memory is staged to manufacture the request: the caller's actual
before-37 RAM determines the physical entry. This is a mapped host call,
not a proof of the private host-to-host dispatch prologue.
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

variable {files : Files} {p : ProofSource.Plan} {u : St}
open NativeBootstrap (Recorded Commit compilerImage Builds isaSnapshot)
open NativePublication (formOK elfOK narrowOK)
open Backend.Rv64 (RInstr)

variable {ast : Isa.Stmt} {rv : List RInstr}
open FormLang.Simd.Relocation FormLang.Simd.Relocation.VectorPlan
open Artifact (Bytes)
open ProofGate
open HostPort (Mapped Fits view)
open SimdGuest.Host.Witness (window)

variable {q : NamedVector.Program} {rs : List (List Nat)} {input image body file : Bytes}
  {e : Event} {snap : TermQuote.Snapshot}

structure VectorCall (seed : Bytes) (e : Event) : Prop where
  command : e.command = 37
  invocation : ∃ x y : LinuxExec.State, Mapped window x.mem e.before ∧ SimdGuest.Invocation seed window x y ∧
    e.after = (view window y).mem
  frame : SimdGuest.LowFrame e.before e.after

theorem VectorCall.port (run : VectorCall seed e) : e.after 9999 = e.before 9999 :=
  run.frame 9999 (by decide) (.inl (by decide))

/-- The caller stages and installs outside argv. The mapped slot 37
execution preserves the same cells between those two copies. -/
theorem VectorCall.arguments (run : VectorCall seed (Simd.event s m)) :
    Resolve.Arguments s (Simd.installed s m) := by
  intro i cell
  unfold Resolve.DriverWord at cell
  exact (Simd.installed_low s m i (by omega)).trans
    ((run.frame i (by omega) (.inl (by omega))).trans (Simd.request_frame s i (by omega) (by omega)
      (by omega) (by omega) (.inl (by unfold Simd.rowsAddr; omega))))

theorem VectorCall.bounded (run : VectorCall seed e) : HostPort.Bounded e.after := by
  obtain ⟨_,y,_,_,eq⟩ := run.invocation
  rw [eq]
  exact (HostPort.view_fits window y (n := 23) (by decide)).mem

theorem Simd.deliver (ok : verify seed = true) (src : From true files p)
    (c : Compiled p q.records q.text s g) (admitted : NamedVector.Admitted p.source.program q)
    (fit : Fits s) (posted : ProofVector.Staged q.records g q.text.length input rs
      (patched q.image (ProofVector.raw g)))
    (emit : Emission q.image (ProofVector.raw g) rs input image body)
    (narrow : narrowOK g) :
    ∃ m, VectorCall seed (event s m) ∧ Handoff s g m q rs ∧ Pending p (installed s m).mem := by
  have ready := ready_of_staged c.guest c.split c.n posted
  have copied := (prepare c.input ready).fits fit (fun _ h => nomatch h)
  have bounded : HostPort.Bounded (request s) := copied.mem.upd 9999 (by decide : 37 < 2^64)
  obtain ⟨x,entry⟩ := Port.representable.mpr bounded
  obtain ⟨_,legal,data⟩ := physical_input c.guest c.plan c.n admitted posted emit entry.mapped
  obtain ⟨y,call,out⟩ := physical_run ok c.input c.ext c.guest c.plan c.n admitted posted emit narrow
    entry.mapped entry.entry
  have kept := call.low_frame ok legal emit.compacted data
  have low : SimdGuest.LowFrame (request s) (view window y).mem := fun a hi off =>
    (kept a hi off).trans (entry.mapped _ (by unfold LinuxSeed.hostWords; omega))
  exact ⟨_,⟨rfl,⟨x,y,entry.mapped,call,rfl⟩,low⟩,out,installed_pending src c.pending
    (fun i _ hi => low i (by omega) (.inl (by omega)))
    (fun i lo hi => low i (by omega) (.inr (by omega)))⟩

theorem Compiled.vector (c : Compiled p q.records q.text s g) (ok : verify seed = true)
    (src : From true files p) (admitted : NamedVector.Admitted p.source.program q) (fit : Fits s) :
    ∃ rv rs m, Backend.Rv64.lowerA (reserve q.image) = .ok rv ∧ rv.length * 4 ≤ 0xec000 ∧
      compact q.image = some rs ∧ ProofVector.raw g = rv.map RInstr.encode ∧
      VectorCall seed (Simd.event s m) ∧ Simd.Handoff s g m q rs ∧
      Product p (Simd.installed s m) (ProofVector.snapshot p rs (patched q.image (ProofVector.raw g)))
        (ProofVector.candidate rv (patched q.image (ProofVector.raw g))) := by
  obtain ⟨rv,lower,_,size⟩ := admitted.scalar.2.1.native_bound
  have build : Builds q.text (.asm (reserve q.image)) rv := ⟨admitted.scalar.1,admitted.scalar.2.2,lower,size⟩
  obtain ⟨records,commit⟩ := c.decision.result build
  obtain ⟨rs,input,image,body,emit,posted⟩ := ProofVector.from_ram admitted records commit lower size
  obtain ⟨m,call,out,pend⟩ := Simd.deliver ok src c admitted fit posted emit commit.valid.2.2.1
  have bytes := emit.payload
  rw [HostPacking.pack32_exact,Artifact.packElf_exact] at bytes
  refine ⟨rv,rs,m,lower,size,emit.compacted,ProofGate.emitted_payload commit lower size,call,out,
    out.input,pend,out.valid,out.packet p,?_⟩
  rw [out.bytes emit,ProofVector.candidate,commit.valid.2.2.2,bytes.2]

end FormLang.Stage2.HostedCompile
