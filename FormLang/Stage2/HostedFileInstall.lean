import FormLang.Stage2.HostedFile
import FormLang.Stage2.HostedFileObservation
import FormLang.Stage2.HostElf

/-!
# From the checked file invocation to the public ELF destination

The policy/reference gate is outside slot 20. Bind its candidate to the
actual copied data window, and the names to the actual scan and random
packet. A failed opening or transfer error projects to no *public* stage,
not a claim that cleanup removed a private file. As in `HostFile.install`,
the directory is pinned and rename is a local unambiguous atomic operation.
-/
namespace FormLang.Stage2.HostedFile
open Artifact (Bytes)
open HostFile (Request Directory)
open HostPath (Parts key)
open NativePublication (count words output_length)
open NativeBootstrap (output)
open HostPort (Event)

namespace Install

/-- The caller transfers the candidate's words, not a pre-declared byte
string. Only these four header fields and the copied span matter here. -/
structure Copy (m x : Mem) : Prop where
  mode : m 50000 = 3
  data : m 50002 = 3700000
  length : m 50003 = 4 * count x
  width : m 50004 = 4
  cell : ∀ i < count x, m (3700000+i) = x (NativeElf.base+i)

def projection (w : WriteReplies) (f : Device) : Option HostFile.Write :=
  if Write.started 3 w.opening ∧ f.writeError = none ∧ f.readError = none then some (observe w f)
  else none

def request (a : Parts) (w : WriteReplies) (f : Device) (policy : Request) : Request :=
  ⟨key a.name,key (HostPath.hex (bytes w.opening.random.words 55000 16)),policy.check,policy.ref,
    projection w f⟩

theorem sibling (a : Parts) (w : WriteReplies) (f : Device) (policy : Request) :
    HostFile.sibling (request a w f policy).name (request a w f policy).suffix =
      key (Write.stage a w.opening) := (HostPath.key_stageName ..).symm

/-- A successful exclusive create was for a fresh private name in this
parent. The interpretation of transfers is needed only after the caller
has actually obtained a regular descriptor. -/
def OS (d : Directory) (a : Parts) (bs : Bytes) (w : WriteReplies) (f : Device) : Prop :=
  Write.started 3 w.opening = true →
    d (key (Write.stage a w.opening)) = none ∧ Transfers bs.length w f

variable {m x : Mem} {n : Nat} {bs : Bytes} {a : Parts} {w : WriteReplies} {f : Device}
  {d : Directory} {policy : Request}

theorem Copy.prepared (h : Copy m x) (cand : HostFile.candidate x n = some bs)
    (scan : HostPath.pathname m (m 50001) 3 = some a) : HostPath.prepare m = some (a,bs) := by
  obtain ⟨_,bound,narrow,out⟩ := HostFile.candidate_exact.mp cand
  have cap : count x ≤ 246784 := by
    have hi : x 5242879 ≤ 5489664 := bound.2
    change x 5242879 - 5242880 ≤ 246784
    omega
  have packed : HostPacking.pack32 (words x) = some bs := by
    rw [HostPacking.pack32_exact,Artifact.packElf_exact]
    exact ⟨narrow,out.symm⟩
  have source : HostPath.cells m 3700000 (count x) = words x := by
    unfold HostPath.cells NativePublication.words
    apply List.map_congr_left
    exact fun i hi => h.cell i (List.mem_range.mp hi)
  apply HostPath.prepare_exact.mpr
  refine ⟨?_,by rw [h.mode]; decide,?_,?_⟩
  · rw [HostPath.Header,h.mode,h.length,h.width]
    exact ⟨by decide,by decide,by omega,by decide⟩
  · rw [h.mode]; exact HostPath.pathname_exact.mp scan
  · rw [HostPath.Payload,h.data,h.width,h.length]
    refine ⟨count x,by decide,by decide,by omega,rfl,?_⟩
    rw [source]
    exact (HostPacking.pack_exact.mp packed).2

private theorem observed_ok (acc : HostFile.Accepted d (request a w f policy) bs) :
    (Write.started 3 w.opening = true ∧ f.writeError = none ∧ f.readError = none) ∧
      HostFile.Ready d (key a.name) (request a w f policy).suffix .regular bs (observe w f) := by
  obtain ⟨_,_,o,chosen,ready⟩ := acc
  change projection w f = some o at chosen
  rw [projection] at chosen
  split at chosen
  · rename_i reached; cases chosen; exact ⟨reached,ready⟩
  · contradiction

theorem accept_iff (cap : bs.length ≤ 8388608) (check : policy.check bs = true)
    (ref : HostFile.referenceOK policy.ref bs = true) (os : OS d a bs w f) :
    HostFile.Accepted d (request a w f policy) bs ↔ Write.Admit 3 bs w := by
  constructor
  · intro acc
    obtain ⟨⟨start,we,pe⟩,_,_,metadata,stage,rename⟩ := observed_ok acc
    have transport := (transport_iff cap (os start).2).mpr
      ⟨we,pe,(HostFile.verify_exact ..).mpr ⟨metadata,stage⟩,rename⟩
    exact ⟨start,transport⟩
  · rintro ⟨start,passed⟩
    obtain ⟨fresh,device⟩ := os start
    obtain ⟨we,pe,verified,rename⟩ := (transport_iff cap device).mp passed
    obtain ⟨metadata,stage⟩ := (HostFile.verify_exact ..).mp verified
    refine ⟨check,ref,observe w f,?_,?_,by intro eq; contradiction,metadata,stage,rename⟩
    · exact ite_eq_left ⟨start,we,pe⟩
    · rw [sibling]; exact fresh

theorem exact_contents (acc : HostFile.Accepted d (request a w f policy) bs) :
    f.writeError = none ∧ f.readError = none ∧ f.contents = bs := by
  obtain ⟨⟨_,we,pe⟩,_,_,_,stage,_⟩ := observed_ok acc
  refine ⟨we,pe,?_⟩
  simp only [NativeFileProtocol.stage,Option.bind_eq_bind,Option.bind_some] at stage
  split at stage
  · exact Option.some.inj stage
  · contradiction

/-- The projected public entry and every unrelated name. Deliberately no
statement about the private key, which needs the reached cleanup trace. -/
structure Published (t : St) (d : Directory) (a : Parts) (w : WriteReplies) (f : Device)
    (policy : Request) (bs : Bytes) (out : Bool × Directory) : Prop where
  accepted : t.mem 50005 = 1 ↔ HostFile.Accepted d (request a w f policy) bs
  success : out.1 = true ↔ t.mem 50005 = 1
  entry : out.2 (key a.name) = if t.mem 50005 = 1 then some bs else d (key a.name)
  frame : ∀ k, k ≠ key a.name → k ≠ key (Write.stage a w.opening) → out.2 k = d k
  contents : t.mem 50005 = 1 → f.writeError = none ∧ f.readError = none ∧ f.contents = bs
  reference : ∀ r, policy.ref = .supplied r → r.contents = bs

end Install

open Install
variable {m x : Mem} {n : Nat} {bs : Bytes} {a : Parts} {w : WriteReplies} {f : Device}
  {d : Directory} {policy : Request} {rd : ReadReplies} {t : St} {es : List Event}

theorem Post.install_exact (post : Post m rd w t es) (prep : HostPath.prepare m = some (a,bs))
    (regular : m 50000 = 3) (cand : HostFile.candidate x n = some bs)
    (check : policy.check bs = true) (ref : HostFile.referenceOK policy.ref bs = true)
    (os : OS d a bs w f) :
    Published t d a w f policy bs (HostFile.install d (request a w f policy) x n) := by
  have cap : bs.length ≤ 8388608 := by
    rw [(prepared prep).2.2]; exact (HostPath.prepare_exact.mp prep).header.2.2.1
  have pass := post.write_pass prep
  rw [regular,← accept_iff cap check ref os] at pass
  obtain ⟨form,elf,narrow,out⟩ := HostFile.candidate_exact.mp cand
  obtain ⟨accept,target⟩ := HostFile.install_exact d (request a w f policy) x n
  rw [and_iff_right form,and_iff_right elf,and_iff_right narrow,out,←pass] at accept
  refine ⟨pass,accept,?_,?_,fun yes => exact_contents (pass.mp yes),?_⟩
  · simp only [out,accept] at target
    exact target
  · intro k other tmp
    have name : k ≠ HostFile.sibling (request a w f policy).name (request a w f policy).suffix := by
      rw [sibling]; exact tmp
    have gate : (request a w f policy).check bs && HostFile.referenceOK (request a w f policy).ref bs :=
      Bool.and_eq_true_iff.mpr ⟨check,ref⟩
    simp only [HostFile.install,cand,ite_eq_left gate]
    exact HostFile.publish_frame other name
  · intro r same
    rw [same] at ref
    apply HostFile.reference_exact _ ref
    rw [←out,output_length]; omega

theorem Post.install_copy (post : Post m rd w t es) (copy : Copy m x)
    (scan : HostPath.pathname m (m 50001) 3 = some a) (cand : HostFile.candidate x n = some bs)
    (check : policy.check bs = true) (ref : HostFile.referenceOK policy.ref bs = true)
    (os : OS d a bs w f) :
    Published t d a w f policy bs (HostFile.install d (request a w f policy) x n) :=
  post.install_exact (copy.prepared cand scan) copy.mode cand check ref os

end FormLang.Stage2.HostedFile
