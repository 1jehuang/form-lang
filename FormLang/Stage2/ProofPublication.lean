import FormLang.Stage2.ProofScratch

/-! Regular ELF publication. The driver may reach directory handling only
after independent verification, client checks and a matching reference.
Freshness is *derived* from a reached exclusive creation and parent pin.
A bad open, descriptor or transfer is not a successful installation.

The state exposed on opening failure is a projection for the public name:
creation followed by a failed initial stat and failed cleanup can orphan a
sibling. For a reached write the staged contents and cleanup observation
remain independent OS inputs. No crash durability or competing mutation.
The source caller between the commands is not a CPU trace. -/
namespace FormLang.Stage2.ProofGate
open LinuxMetadata (Trace Cursor Opened StageTrace Opening Pinned Returned)
open LinuxPort (addr word)
open HostFile (Directory Request)
open ProofInbox (Observations Path)
open Backend.X64 (XSt)
open Artifact (Bytes)

/-- A collision is handled by the actual opening trace, not a preflight
assumption. The policy and reference may reject a perfectly valid receipt. -/
structure Permit (seed : Bytes) (obs : Observations) (path : Path) (t : Transcript)
    (r : Request) (bs : Bytes) : Prop where
  proof : receipt seed obs path t bs = true
  check : r.check bs = true
  ref : HostFile.referenceOK r.ref bs = true

variable {seed bs : Bytes} {obs : Observations} {path : Path} {tr : Transcript}
  {m : Nat → Nat} {n : Nat} {d : Directory} {r : Request}
  {p : LinuxMetadata.Plan} {x y : Cursor} {a : Opened p} {g : Buffer} {z : XSt}
  {o : HostFile.Write} {we pe : Option (Fin 4095)} {ok : Bool}
  {atWrite : Option (Opened p × Cursor)}

theorem Exact.blocked (h : Exact seed obs path m) (no : ∀ bs, ¬Permit seed obs path tr r bs) :
    attempt seed obs path m tr d r = (false,d) :=
  h.early (fun bs auth => no bs ⟨auth.valid,auth.check,auth.ref⟩)

/-- All observations concern the same request. In particular a real
write error remains an error associated with a created staging file. -/
def project (r : Request) {p : LinuxMetadata.Plan} (atWrite : Option (Opened p × Cursor))
    (o : HostFile.Write) (we pe : Option (Fin 4095)) : Request :=
  match atWrite with
  | none => {r with io := none}
  | some (a,_) => reported r (a.observe o) we pe

/-- The regular-mode renameat event, including the original parent and
unused dirty arguments. The closing parent release is not a success guard. -/
def Renamed (p : LinuxMetadata.Plan) : Prop :=
  let parent := p.directory.x.r 0
  ∃ (u : Cursor) (v : Returned p.rename),
    LinuxPort.Steps 0x180 (LinuxMetadata.prepare u.frame u.x (.rename parent .regular)) 0x2ef v.x
      [(⟨264,parent,addr 53000,parent,addr 52000,word u.frame u.x 9985,word u.frame u.x 9986⟩,
         p.rename.x)] 16 ∧ v.value = 0 ∧ LinuxMetadata.Release p v.next parent

theorem rename_issued (opened : Opening x p .regular (some a))
    (trace : StageTrace a y .regular n (n/8) true) : Renamed p := by
  obtain ⟨_,commit⟩ := trace.commit
  obtain ⟨_,t,v,_,_,moved,zero,release⟩ := commit.issued
  unfold Renamed
  dsimp only
  rw [← opened.saved.1]
  exact ⟨p.target.next t,v,moved.1,zero,release⟩

/-- The statement concerns the destination of the observed request, not
an assumed file value. On failure we do not infer successful cleanup. -/
structure Published (p : LinuxMetadata.Plan) (bs : Bytes) (d : Directory) (r : Request)
    (o : HostFile.Write) (out : Bool × Directory) (ok : Bool) : Prop where
  value : out.1 = ok
  entry : out.2 r.name = if ok then some bs else d r.name
  frame : ∀ k, k ≠ r.name → k ≠ HostFile.sibling r.name r.suffix → out.2 k = d k
  raw : ok = true ↔ ∃ h, p.handles .regular = some h ∧ p.transport h .regular bs.length (bs.length/8)
  reference : ∀ u, r.ref = .supplied u → u.contents = bs
  installed : ok = true → o.stage.contents = bs ∧ Renamed p

/-- The *same* trace supplies the kernel-visible payload and the caller's
metadata and comparison guards. No assumed prepacked bytes or equality
between the pread source and the candidate. -/
theorem reached_result (check : r.check bs = true) (ref : HostFile.referenceOK r.ref bs = true)
    (cand : HostFile.candidate m n = some bs) (opened : Opening x p .regular (some a))
    (run : StageTrace a y .regular bs.length (bs.length/8) ok)
    (pin : Pinned p d r.name r.suffix)
    (pad : p.packed.Padded a.start.x (bs.length/8) bs)
    (stat : LinuxMetadata.regular (p.after.reply.x.r 0) p.after.raw →
      o.stage.contents.length = p.after.raw.size)
    (os : LinuxFile.StageOS (a.ports y) (a.observe o) .regular bs.length (bs.length/8) we pe) :
    WriteSite (a.ports y) bs ∧
      Published p bs d r o (stage d (reported r (a.observe o) we pe) bs) ok := by
  have data := a.observed o stat
  have fresh := (opened.pinned pin data).1
  obtain ⟨guard,trace,accept⟩ := LinuxMetadata.stage_trace data run
  have result := stage_write (p := a.ports y) (o := a.observe o) (we := we) (pe := pe)
    check ref fresh cand pad os trace
  have same := Bool.eq_iff_iff.mpr (result.success.trans accept.symm)
  refine ⟨write_site (p := a.ports y) cand pad,same,?_,result.frame,?_,result.reference,?_⟩
  · rw [result.entry,same]
  · have all : Trace x p .regular bs.length (bs.length/8) (some (a,y)) ok := ⟨opened,run⟩
    exact all.raw (candidate_span cand).2.2.2.2
  · intro yes
    exact ⟨result.readback ((accept.mp yes).1),rename_issued opened (yes ▸ run)⟩

theorem stage_result (check : r.check bs = true) (ref : HostFile.referenceOK r.ref bs = true)
    (cand : HostFile.candidate m n = some bs) (access : g.Access m bs.length)
    (pack : g.Packed seed m bs z) (opened : Opening x p .regular (some a))
    (run : StageTrace a y .regular bs.length (bs.length/8) ok)
    (pin : Pinned p d r.name r.suffix) (os : g.Service z x a y bs.length o we pe) :
    WriteSite (a.ports y) bs ∧
      Published p bs d r o (stage d (reported r (a.observe o) we pe) bs) ok := by
  exact reached_result check ref cand opened run pin (os.pack.padded access pack opened)
    os.stat (os.stage cand pack opened run)

/-- Environment at the caller cuts. No service premise is needed for an
unreached open. In particular this does not require enough permissions to
create, a good descriptor, a complete transfer or a correct staged file. -/
structure Service (g : Buffer) (seed : Bytes) (m : Nat → Nat) (bs : Bytes)
    (next : XSt → Cursor) (p : LinuxMetadata.Plan) (d : Directory) (r : Request)
    (o : HostFile.Write) (we pe : Option (Fin 4095)) : Prop where
  access : g.Access m bs.length
  calls : ∀ z, LinuxPack.Returns (LinuxPack.image seed) (g.prepare m (bs.length/8)) z →
    ∀ a y, Opening (next z) p .regular (some a) →
    ∀ success, StageTrace a y .regular bs.length (bs.length/8) success →
      Pinned p d r.name r.suffix ∧ g.Service z (next z) a y bs.length o we pe

variable {next : XSt → Cursor}

/-- A single linked run, including all post-packing control outcomes. The
source of the staged bytes is the physical RAM of *this* compiler return.
The initial caller RAM may contain unrelated old files or arbitrary tails. -/
structure Transfer (seed : Bytes) (m : Nat → Nat) (d : Directory) (r : Request) (bs : Bytes)
    (g : Buffer) (next : XSt → Cursor) (p : LinuxMetadata.Plan)
    (o : HostFile.Write) (we pe : Option (Fin 4095)) (z : XSt)
    (atWrite : Option (Opened p × Cursor)) (ok : Bool) (out : Bool × Directory) : Prop where
  ports : LinuxSeed.portImage seed = some LinuxPort.code
  packed : g.Packed seed m bs z
  calls : Trace (next z) p .regular bs.length (bs.length/8) atWrite ok
  wrote : ∀ a y, atWrite = some (a,y) → WriteSite (a.ports y) bs
  result : Published p bs d r o out ok

/-- Uniform in the opening, the returning call packets, and both physical
terminations. Covers the metadata bypass on a short write as well as a
wrong identity, changed target entry, failed close or failed rename. -/
theorem transfer (valid : LinuxSeed.verify seed = true) (check : r.check bs = true)
    (ref : HostFile.referenceOK r.ref bs = true)
    (cand : HostFile.candidate m n = some bs) (io : Service g seed m bs next p d r o we pe)
    (packed : g.Packed seed m bs z)
    (calls : Trace (next z) p .regular bs.length (bs.length/8) atWrite ok) :
    Transfer seed m d r bs g next p o we pe z atWrite ok
      (stage d (project r atWrite o we pe) bs) := by
  obtain ⟨_,_,decoded⟩ := LinuxSeed.verify_iff.mp valid
  have port := (LinuxSeed.verified_slots valid decoded).2.2.1.port
  cases atWrite with
  | none =>
    have result : stage d (project r (p := p) none o we pe) bs = (false,d) := by
      simp [stage,project,HostFile.publish]
    have fail : ok = false := calls.2
    refine ⟨port,packed,calls,by simp,?_⟩
    rw [result]
    refine ⟨fail.symm,by simp [fail],fun _ _ _ => rfl,calls.raw (candidate_span cand).2.2.2.2,?_,?_⟩
    · intro q eq
      apply HostFile.reference_exact (candidate_span cand).2.2.2.1
      rw [← eq]; exact ref
    · simp [fail]
  | some pair =>
    obtain ⟨a,y⟩ := pair
    have opened : Opening (next z) p .regular (some a) := calls.1
    have stage : StageTrace a y .regular bs.length (bs.length/8) ok := calls.2
    obtain ⟨pin,os⟩ := io.calls z packed.run a y opened ok stage
    obtain ⟨wrote,post⟩ := stage_result check ref cand io.access packed opened stage pin os
    refine ⟨port,packed,calls,?_,post⟩
    intro b u eq
    cases Option.some.inj eq
    exact wrote

/-- Kernel-visible publication after either the raw scalar compiler or a
length-preserving vector patch. No semantic property of the program, no
assumed payload bytes, and no successful I/O are needed for this step. -/
theorem transfer_run (valid : LinuxSeed.verify seed = true) (check : r.check bs = true)
    (ref : HostFile.referenceOK r.ref bs = true) (cand : HostFile.candidate m n = some bs)
    (io : Service g seed m bs next p d r o we pe) :
    ∃ z atWrite ok, Transfer seed m d r bs g next p o we pe z atWrite ok
      (stage d (project r atWrite o we pe) bs) := by
  obtain ⟨z,pack⟩ := Buffer.run valid cand io.access
  obtain ⟨atWrite,ok,calls⟩ := LinuxMetadata.trace_run (next z) p .regular bs.length (bs.length/8)
  exact ⟨z,atWrite,ok,transfer valid check ref cand io pack calls⟩

abbrev Publication (seed : Bytes) (obs : Observations) (path : Path) (m : Nat → Nat)
    (tr : Transcript) (d : Directory) (r : Request) (bs : Bytes)
    (g : Buffer) (next : XSt → Cursor) (p : LinuxMetadata.Plan)
    (o : HostFile.Write) (we pe : Option (Fin 4095)) (z : XSt)
    (atWrite : Option (Opened p × Cursor)) (ok : Bool) : Prop :=
  Transfer seed m d r bs g next p o we pe z atWrite ok
    (attempt seed obs path m tr d (project r atWrite o we pe))

theorem Exact.publication (h : Exact seed obs path m) (permit : Permit seed obs path tr r bs)
    (cand : HostFile.candidate m n = some bs) (io : Service g seed m bs next p d r o we pe)
    (packed : g.Packed seed m bs z)
    (calls : Trace (next z) p .regular bs.length (bs.length/8) atWrite ok) :
    Publication seed obs path m tr d r bs g next p o we pe z atWrite ok := by
  rw [Publication,h.granted _ _ _ _ permit.proof]
  exact transfer (checks.mp permit.proof).1 permit.check permit.ref cand io packed calls

theorem Exact.serve (h : Exact seed obs path m) (permit : Permit seed obs path tr r bs)
    (cand : HostFile.candidate m n = some bs) (io : Service g seed m bs next p d r o we pe) :
    ∃ z atWrite ok, Publication seed obs path m tr d r bs g next p o we pe z atWrite ok := by
  obtain ⟨z,pack⟩ := Buffer.run (checks.mp permit.proof).1 cand io.access
  obtain ⟨atWrite,ok,calls⟩ := LinuxMetadata.trace_run (next z) p .regular bs.length (bs.length/8)
  exact ⟨z,atWrite,ok,h.publication permit cand io pack calls⟩

end FormLang.Stage2.ProofGate
