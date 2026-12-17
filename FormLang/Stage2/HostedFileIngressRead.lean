import FormLang.Stage2.HostedFileIngressReplies

/-!
# Interpret a slot-20 read using the mounted observations

Only after the actual match and size guards do we ask the mounted
environment for `ReadPort.Execution`. This is important on a changed
descriptor: both stats might be regular, yet `Honest` promises no file
contents for that pair. Such a caller takes the close-and-reject branch.
-/
namespace FormLang.Stage2.HostedFile.Ingress
open Artifact (codes)
open ProofInbox (Path ReadCall observations Directory ReadPort)
open ProofInbox.Metadata (Inputs)

/-- The result in `ProofGate.Survey`, before the resolver's separate
empty and embedded-NUL tests. -/
def out (e : Inputs) (q : Path) (d m : Nat) := (observations e.env q).bind (HostFile.read d m 1)

variable {e : Inputs} {world : Directory} {q : Path} {g : ProofGate.Ingress.Page} {d m : Nat}
  {a : Mem} {o : ReadReplies} {wr : WriteReplies} {t : St} {es : List HostPort.Event} {src : List Nat}

theorem port_of_pass (pass : (e.packet q).passed) :
    e.env q = some ((e.packet q).port (e.follow q)) := by
  rw [Inputs.env,ite_eq_left pass]

theorem out_some (got : out e q d m = some src) :
    ((e.packet q).passed ∧ (e.packet q).input.path.raw.size ≤ m) ∧
      HostPacking.pack 1 src = some (e.packet q).body ∧ src = codes (e.packet q).body := by
  obtain ⟨f,found,read⟩ := Option.bind_eq_some_iff.mp got
  have pass : (e.packet q).passed = true := by
    by_cases pass : (e.packet q).passed = true
    · exact pass
    rw [observations,Inputs.env,ite_eq_right pass] at found
    contradiction
  rw [observations,port_of_pass pass,Option.bind_some,ReadPort.report] at found
  split at found <;> try contradiction
  cases found
  obtain ⟨_,_,size,_,_,packed⟩ := HostFile.read_exact read
  change HostPacking.pack 1 src = some (e.packet q).body at packed
  refine ⟨⟨pass,size⟩,packed,?_⟩
  have bytes := HostPacking.unpack_pack packed
  have len : (e.packet q).body.length = src.length := by simpa using HostPacking.pack_length packed
  rw [← len,HostPath.unpack_codes] at bytes
  exact bytes.symm

/-- The independent raw observations supply the receipt, including read
errno, a short prefix, and an unsuccessful close. No guard on those
returns is a premise. -/
theorem Packets.os (p : Packets (e.packet q) m o) (call : ReadCall (observations e.env) e.path q d m)
    (h : e.Honest world) (r : Request g e q d m a)
    (hit : Read.reached (input a) o = true) :
    let port := (e.packet q).port (e.follow q)
    Read.OS (input a) o port.read port.err := by
  have sel := (p.reached call r).mp hit
  obtain ⟨fd,same⟩ := selected_iff.mp sel
  simp only [LinuxMetadata.matchesFile,Bool.and_eq_true] at same
  have reg : Regular (e.packet q).input.file := same.1.1
  obtain ⟨_,_,ran,_⟩ := h.read.command call (port_of_pass sel.1) sel.2
  have io := ran.readOS
  refine ⟨fun _ => ?_,fun _ => ⟨(p.probe sel.1 sel.2).trans io.count,fun ok => ?_,?_⟩⟩
  · have entry := p.entry.fields fd.1.1
    have desc := (p.descriptor fd).fields reg
    exact ⟨congrArg LinuxMetadata.Fields.id entry.symm,congrArg LinuxMetadata.Fields.id desc.symm,
      congrArg LinuxMetadata.Fields.size entry.symm,
      (h.stable q sel.1).2.trans (congrArg LinuxMetadata.Fields.size desc.symm)⟩
  · have len : (LinuxFile.probe ((e.packet q).port (e.follow q)).read).length ≤
        (e.packet q).input.path.raw.size + 1 := by
      rw [LinuxFile.probe,List.length_take]
      exact Nat.le_trans (Nat.min_le_left ..) (Nat.min_le_left ..)
    exact (p.payload sel.1 sel.2 _ len).trans (io.copied ok)
  · rw [p.close fd]; exact io.closed

private theorem observed (hit : Read.reached (input a) o = true) :
    Read.observed (input a) o = true := by
  obtain ⟨entry,fd,checked⟩ := Read.reached_iff.mp hit
  simp only [Read.checked,Read.identified,Bool.and_eq_true] at checked
  simp only [Read.observed,entry,decide_eq_true fd,checked.1.1,Bool.and_true]

/-- The actual caller's returned flag, count and cells match the surveyed
observation even on the first lookup that prevents a complete closure. -/
theorem Packets.refines (p : Packets (e.packet q) m o) (call : ReadCall (observations e.env) e.path q d m)
    (h : e.Honest world) (r : Request g e q d m a) (post : Post a o wr t es) :
    Read.result (input a) t = out e q d m := by
  by_cases hit : Read.reached (input a) o = true
  · have sel := (p.reached call r).mp hit
    have io := p.os call h r hit
    rw [post.read_refines r.accepted r.reading io, r.data,r.limit,r.width,out,observations,
      port_of_pass sel.1,Option.bind_some,ReadPort.report]
    simp only [observed hit,true_and]
    split <;> rfl
  have fail : t.mem 50005 ≠ 1 := by
    intro pass
    have ok := (post.read_pass r.accepted r.reading).mp pass
    simp only [Read.ok,Bool.and_eq_true] at ok
    exact hit ok.1.1
  rw [Read.result,ite_eq_right fail]
  exact (Option.eq_none_iff_forall_ne_some.mpr fun _ got =>
    hit ((p.reached call r).mpr (out_some got).1)).symm

end FormLang.Stage2.HostedFile.Ingress
