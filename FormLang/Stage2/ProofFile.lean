import FormLang.Stage2.ProofHosted
import FormLang.Stage2.LinuxFileWrite

/-! Composition at the reached write site for a regular ELF request.
The caller's verdict, pread match, close success and rename success are
not assumptions. The request and OS may fail, even on a verified receipt.
As in LinuxFile, we cut at the actual command entry, SYSCALL, RET and
metadata sites. Code fetch, private window mapping, command 5 packing,
truth of the OS observations, and pinned-directory atomicity are separate
contracts. A failed cleanup can leave the private sibling behind. -/
namespace FormLang.Stage2.ProofGate
open NativeBootstrap NativePublication LinuxFile
open HostFile (Directory Request)
open Artifact (Bytes)

variable {m : Nat → Nat} {n : Nat} {bs : Bytes} {d : Directory} {r : Request}
  {o : HostFile.Write} {p : StagePorts} {we pe : Option (Fin 4095)} {ok : Bool}

/-- Derive the 3700000/width-4 file request and both scratch bounds from
the stopped RAM alone, rather than assuming the CLI chose the right length. -/
theorem candidate_span (cand : HostFile.candidate m n = some bs) :
    HostPacking.measure 3700000 bs.length 4 = some ⟨count m,bs.length / 8⟩ ∧
    HostPacking.pack 4 (words m) = some bs ∧
    0x5000 < bs.length ∧ bs.length % 4 = 0 ∧ bs.length / 8 < 2000000 := by
  obtain ⟨_,elf,fits,rfl⟩ := HostFile.candidate_exact.mp cand
  have pack : HostPacking.pack32 (words m) = some (output m) := by
    rw [HostPacking.pack32_exact, Artifact.packElf_exact]
    exact ⟨fits,rfl⟩
  have len := output_length m
  change 5248000 < m 5242879 ∧ m 5242879 ≤ 5489664 at elf
  have c : count m = m 5242879 - 5242880 := rfl
  refine ⟨HostPacking.measure_exact.mpr ⟨by omega,Or.inr (Or.inl rfl),by decide,by decide,
    ?_,len,rfl⟩,pack,by omega,by omega,by omega⟩
  dsimp; omega

/-- The error adapter leaves all observations of the staged file alone.
A failed write returns encoded errno, a failed pread supplies zero bytes.
The latter cannot be mistaken for an empty *ELF*. No device cleanup is
inferred from the mere presence of an error. -/
def report (o : HostFile.Write) (we pe : Option (Fin 4095)) : HostFile.Write :=
  {o with stage := {o.stage with written := returned we o.stage.written,
                                 readLimit := if pe.isSome then 0 else o.stage.readLimit}}

theorem report_exact (pos : 0 < bs.length) (cap : bs.length ≤ 8388608) :
    HostFile.verify bs (report o we pe) .regular = true ↔
    we = none ∧ pe = none ∧ HostFile.verify bs o .regular = true := by
  cases pe with
  | none => simp [HostFile.verify,report,Bool.and_eq_true,returned_exact cap,and_assoc]
  | some e => simp [HostFile.verify,report,Nat.ne_of_lt pos]

/-- Capture the actual bytes visible to the kernel at the write instruction.
The command scratch words may already be dirty and the image need not
fill the last word. -/
def WriteSite (p : StagePorts) (bs : Bytes) : Prop :=
  ∃ u, LinuxPort.Steps 0x180 (prepare p.f p.x .write p.fd bs.length) 0x2e9 u [] 14 ∧
    LinuxPort.fetch 0x2e9 = some (.syscall,2) ∧
    LinuxPort.args u = call p.f p.x p.fd bs.length .write ∧
    (p.packed.octets u (bs.length / 8)).take bs.length = bs

theorem write_site (cand : HostFile.candidate m n = some bs)
    (packed : p.packed.Padded p.x (bs.length / 8) bs) : WriteSite p bs := by
  obtain ⟨u,steps,sys,args,_,kept⟩ := enter p.entry .write p.fd bs.length
  refine ⟨u,steps,sys,args,?_⟩
  have room := (candidate_span cand).2.2.2.2
  rw [Window.octets,p.packed.words_frame room kept]
  exact packed.payload

/-- Connect *any* returning command sequence to the observation consumed by
HostFile. This includes bad counts, errors, wrong readback, and both failed
closes and failed metadata checks. The stage need not contain the candidate. -/
theorem command_guard (cand : HostFile.candidate m n = some bs)
    (packed : p.packed.Padded p.x (bs.length / 8) bs)
    (os : StageOS p o .regular bs.length (bs.length / 8) we pe)
    (trace : p.Trace o .regular bs.length (bs.length / 8) ok) :
    ok = true ↔ HostFile.verify bs (report o we pe) .regular = true := by
  obtain ⟨span,_,pos,_⟩ := candidate_span cand
  rw [report_exact (by omega) (HostPacking.measure_exact.mp span).1]
  exact verify_refines span packed os trace

/-- This request is for the actual reported descriptor. Errors are **not**
converted to absence of a staging file. -/
def reported (r : Request) (o : HostFile.Write) (we pe : Option (Fin 4095)) : Request :=
  {r with io := some (report o we pe)}

private theorem service (d : Directory) (r : Request) (bs : Bytes) (o : HostFile.Write)
    (check : r.check bs = true) (ref : HostFile.referenceOK r.ref bs = true)
    (guard : ok = true ↔ HostFile.verify bs (report o we pe) .regular = true) :
    (stage d (reported r o we pe) bs).1 = true ↔
      d (HostFile.sibling r.name r.suffix) = none ∧ ok ∧ o.renameOK := by
  rw [stage_iff,guard,HostFile.verify_exact]
  simp [HostFile.Accepted,reported,HostFile.Ready,check,ref,and_assoc,report]

theorem stage_frame {name} (other : name ≠ r.name) (sibling : name ≠ HostFile.sibling r.name r.suffix) :
    (stage d r bs).2 name = d name := by
  unfold stage
  split
  · exact HostFile.publish_frame other sibling
  · rfl

open ProofInbox (Path Observations)
variable {seed : Bytes} {obs : Observations} {path : Path} {t : Transcript}

/-- Authorization to reach the write cut, not a verdict from the file service.
A collision precludes the write. The OS may still deny creation. -/
structure Authorized (seed : Bytes) (obs : Observations) (path : Path)
    (t : Transcript) (d : Directory) (r : Request) (bs : Bytes) : Prop where
  valid : receipt seed obs path t bs = true
  check : r.check bs = true
  ref : HostFile.referenceOK r.ref bs = true
  fresh : d (HostFile.sibling r.name r.suffix) = none

/-- No private name can be left over in the pre-write rejection cases.
This also holds for stale post-compiler RAM in the no-launch case. -/
theorem Exact.early (h : Exact seed obs path m)
    (no : ∀ bs, ¬Authorized seed obs path t d r bs) :
    attempt seed obs path m t d r = (false,d) := by
  by_cases someReceipt : ∃ bs, receipt seed obs path t bs = true
  · obtain ⟨file,pass⟩ := someReceipt
    rw [h.granted _ _ _ _ pass,stage]
    split
    · rename_i yes
      obtain ⟨chk,ref⟩ := Bool.and_eq_true_iff.mp yes
      have collision := fun fresh => no file ⟨pass,chk,ref,fresh⟩
      cases hio : r.io with
      | none => rfl
      | some x => simp [HostFile.publish,Option.isSome_iff_ne_none.mpr collision]
    · rfl
  · exact h.denied _ _ _ (not_exists.mp someReceipt)

theorem Exact.notCreated (h : Exact seed obs path m) (fail : r.io = none) :
    attempt seed obs path m t d r = (false,d) := by
  by_cases someReceipt : ∃ bs, receipt seed obs path t bs = true
  · obtain ⟨file,pass⟩ := someReceipt
    rw [h.granted _ _ _ _ pass]
    simp [stage,fail,HostFile.publish]
  · exact h.denied _ _ _ (not_exists.mp someReceipt)

/-- Destination, reference equality, and all remaining public names. In
particular, an unsuccessful cleanup is not conflated with a successful one. -/
structure FileResult (out : Bool × Directory) (d : Directory) (r : Request)
    (o : HostFile.Write) (bs : Bytes) (ok : Bool) : Prop where
  success : out.1 = true ↔ ok = true ∧ o.renameOK = true
  entry : out.2 r.name = if out.1 then some bs else d r.name
  frame : ∀ name, name ≠ r.name → name ≠ HostFile.sibling r.name r.suffix → out.2 name = d name
  reference : ∀ a, r.ref = .supplied a → a.contents = bs
  readback : ok = true → o.stage.contents = bs

/-- The bytes may come from either the scalar or patched-vector cursor.
The checked service only needs agreement on the candidate and policy. -/
theorem stage_write (check : r.check bs = true) (ref : HostFile.referenceOK r.ref bs = true)
    (fresh : d (HostFile.sibling r.name r.suffix) = none)
    (cand : HostFile.candidate m n = some bs) (packed : p.packed.Padded p.x (bs.length / 8) bs)
    (os : StageOS p o .regular bs.length (bs.length / 8) we pe)
    (trace : p.Trace o .regular bs.length (bs.length / 8) ok) :
    FileResult (stage d (reported r o we pe) bs) d r o bs ok := by
  have guard := command_guard cand packed os trace
  refine ⟨?_,stage_entry (req := reported r o we pe),fun name ne tmp =>
    stage_frame (r := reported r o we pe) ne tmp,?_,?_⟩
  · rw [service _ _ _ _ check ref guard, and_iff_right fresh]
  · intro q e
    apply HostFile.reference_exact (candidate_span cand).2.2.2.1
    rw [← e]; exact ref
  · intro yes
    have valid := ((verify_refines (candidate_span cand).1 packed os trace).mp yes).2.2
    have st := ((HostFile.verify_exact ..).mp valid).2
    simp only [NativeFileProtocol.stage,Option.bind_eq_bind,Option.bind_some] at st
    split at st
    · exact Option.some.inj st
    · contradiction

theorem Exact.write (h : Exact seed obs path m) (a : Authorized seed obs path t d r bs)
    (cand : HostFile.candidate m n = some bs) (packed : p.packed.Padded p.x (bs.length / 8) bs)
    (os : StageOS p o .regular bs.length (bs.length / 8) we pe)
    (trace : p.Trace o .regular bs.length (bs.length / 8) ok) :
    FileResult (attempt seed obs path m t d (reported r o we pe)) d r o bs ok := by
  rw [h.granted _ _ _ _ a.valid]
  exact stage_write a.check a.ref a.fresh cand packed os trace

/-- The result of this *particular* returning command sequence. Includes
short transfers, encoded errors, mismatch, failed close and failed rename.
The kernel-observed bytes follow from the verified command entry frame. -/
theorem Exact.run_write (h : Exact seed obs path m) (a : Authorized seed obs path t d r bs)
    (cand : HostFile.candidate m n = some bs) (packed : p.packed.Padded p.x (bs.length / 8) bs)
    (os : StageOS p o .regular bs.length (bs.length / 8) we pe) :
    WriteSite p bs ∧ ∃ result, p.Trace o .regular bs.length (bs.length / 8) result ∧
      FileResult (attempt seed obs path m t d (reported r o we pe)) d r o bs result := by
  obtain ⟨result,tr⟩ := p.run o .regular bs.length (bs.length / 8)
  exact ⟨write_site cand packed,result,tr,h.write a cand packed os tr⟩

end FormLang.Stage2.ProofGate
