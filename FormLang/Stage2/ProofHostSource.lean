import FormLang.Stage2.ProofHostOutput
import FormLang.Stage2.RegisterGuestNative

/-!
# Proof-erased file closure to physical assembler and compiler calls

Slot 8 sees exactly the recovered program, not the import section or the
proof suffix. For raw Sys no assembler is called. A named build uses the
two slices read from the actual slot 8 RET state, not the output of a
second assembly pass. Those slices feed the existing compiler and SIMD
staging operations. These operations still model the caller's copies and
private invocation setup, not a continuous trace through that caller.
-/
namespace FormLang.Stage2.ProofGate.Toolchain
open Scalar (Host Argument)
open ProofDriver (RAM Ports Trace)
open Artifact (Bytes)
open TermQuote (Snapshot)
open ProofSource (Plan)
open HostPort (Window)
open HostedProof (St Event)
open LinuxExec (State)
open ProofInbox (regular)
open HostPath (Parts)

universe u

open RegisterGuest (Native Produced staged Safe)
open NamedScalar (sysA)
open ProofVector (upper lowerRAM reenter)

variable {b : Host} {v w : Window} {x y z : State} {d : Work} {files : Files}
  {cs : List Nat} {cells h : RAM} {p : Plan} {file : Bytes} {vec : Vector.Batch}
  {s : St} {es : List Event} {tr : Trace} {after : Bool × HostPath.Files} {dest : Parts}
variable {c : Check}
variable {ws : List Nat} {q : NamedVector.Program}

/-- This resource condition is needed only for a reached named assembly.
It says nothing about the return, translation, checks or file outcome. -/
def AssemblerSafe (b : Host) :=
  ∀ ⦃files p⦄, ProofInbox.load (Vector.observed b) b.reads.path = some files → From true files p →
    p.source.language = 2 → ∀ ⦃ws code⦄, Produced p.source.program ws code →
      Safe b.window (staged b.window b.initial p.source.program)

inductive Supply (b : Host) (p : Plan) : List Nat → List Nat → Prop where
  | raw (lang : p.source.language = 1) (more : p.source.program ≠ []) : Supply b p [] p.source.program
  | assembled {a : State} {records : List Nat} {code : List Isa.Instr}
      (lang : p.source.language = 2) (source : Produced p.source.program records code)
      (run : Native b.seed b.window (staged b.window b.initial p.source.program) a
        p.source.program records code)
      (read : RegisterGuest.packet (b.mem a) = some (records,sysA code)) : Supply b p records (sysA code)

theorem supply_assembly (boot : Vector.Boot b v) (safe : AssemblerSafe b)
    (loaded : ProofInbox.load (Vector.observed b) b.reads.path = some files) (origin : From true files p)
    (lang : p.source.language = 2) {code : List Isa.Instr} (made : Produced p.source.program ws code) :
    Supply b p ws (sysA code) := by
  obtain ⟨_,native⟩ := made.execute boot.mounted.verified boot.entry (safe loaded origin lang made)
  exact .assembled lang made native native.read

theorem supply_scalar (boot : Vector.Boot b v) (safe : AssemblerSafe b)
    (src : Scalar.Source b files cs y cells) (origin : From true files p) (sel : Selected p cs) :
    Supply b p [] cs := by
  have named := sel.named_source
  cases sel with
  | sys lang more => exact .raw lang more
  | named lang _ _ _ =>
    obtain ⟨prog,admitted,eq⟩ := named lang
    rw [eq]
    exact supply_assembly boot safe (launch_iff.mp src.link.input.started).2.1 origin lang
      (.inl ⟨prog,admitted,rfl,rfl⟩)

/-- The argument to the SIMD guest, expressed only in terms of the two
reads and the subsequent scalar compiler's returned RAM. -/
def mix (v : Window) (x y : State) (ws cs : List Nat) :=
  SimdGuest.Host.install v (reenter v.toWindow (setup v.toWindow x cs) y)
    8500000 (ProofVector.packet ws (upper v y))

structure Feed (b : Host) (v : Window) (d : Work) (ws cs : List Nat) (y : State) : Prop where
  acquired : Vector.Read b d.files
  origin : From true d.files d.plan
  supplied : Supply b d.plan ws cs
  compiler : XCompiler b.seed cs b.window b.initial y
  length : d.length = cs.length
  plain : ws = [] → d.memory = b.mem y
  patched : ws ≠ [] → ∃ z, SimdGuest.Invocation b.seed v (mix v b.initial y ws cs) z ∧
    d.memory = upper v (ProofVector.copy v z) ∧
    HostFile.candidate (upper v (ProofVector.copy v z)) cs.length = some d.file

theorem Built.feed (a : Built b v d) (boot : Vector.Boot b v) (safe : AssemblerSafe b) :
    ∃ ws cs y, Feed b v d ws cs y := by
  cases a with
  | scalar src launch =>
    have loaded := (launch_iff.mp src.link.input.started).2.1
    exact ⟨[],_,_,Vector.read boot.mounted loaded,launch.source,
      supply_scalar boot safe src launch.source launch.selected,src.link.linux.machine,rfl,
      fun _ => rfl,fun bad => False.elim (bad rfl)⟩
  | @vector d origin =>
    have supply : Supply b d.plan d.program.records d.program.text :=
      supply_assembly boot safe origin.input.loaded origin.source.source origin.source.named
        (.inr ⟨d.program,origin.source.admitted,rfl,rfl⟩)
    have compiler := origin.both.linux
    rw [boot.mapping] at compiler
    exact ⟨_,_,_,origin.input,origin.source.source,supply,compiler,rfl,
      fun empty => by simp [NamedVector.Program.records] at empty,
      fun _ => ⟨_,origin.copied.run,rfl,origin.copied.candidate⟩⟩


/-- A scalar refusal may itself be downstream of a complete assembly.
The failure is at compiler slot 7, not retroactively a parser failure. -/
theorem rejected_feed (boot : Vector.Boot b v) (safe : AssemblerSafe b)
    (src : Scalar.Source b files cs y cells) :
    ∃ p, From true files p ∧ Supply b p [] cs ∧ XCompiler b.seed cs b.window b.initial y := by
  obtain ⟨_,_,p,origin,sel⟩ := launch_iff.mp src.link.input.started
  exact ⟨p,origin,supply_scalar boot safe src origin sel,src.link.linux.machine⟩

/-- The mode is recovered from the source language bit, independently
of the status subsequently produced by the driver and filesystem. -/
theorem Supply.named (supply : Supply b p ws cs) (lang : p.source.language = 2) :
    ∃ a code, Produced p.source.program ws code ∧ cs = sysA code ∧
      Native b.seed b.window (staged b.window b.initial p.source.program) a p.source.program ws code ∧
      RegisterGuest.packet (b.mem a) = some (ws,cs) ∧ Front.parse cs = some (.asm code) := by
  cases supply with
  | raw other => cases other.symm.trans lang
  | assembled _ made run read => exact ⟨_,_,made,rfl,run,read,NamedScalar.parse_sysA _⟩

theorem Supply.raw_iff (supply : Supply b p ws cs) : p.source.language = 1 ↔
    p.source.language ≠ 2 ∧ cs = p.source.program ∧ ws = [] := by
  cases supply with
  | raw lang => simp [lang]
  | assembled lang => simp [lang]

end FormLang.Stage2.ProofGate.Toolchain
