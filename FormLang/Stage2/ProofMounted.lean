import FormLang.Stage2.ProofPathInput
import FormLang.Stage2.ProofPathResult

/-! Share one pre-publication byte store. Parent resolution (including
aliases) and the followed root inode name are external inputs. A no-follow
input uses the very same last-slash scanner as a publication. Read data
are required to be stable only until their snapshot is complete. -/
namespace FormLang.Stage2.ProofGate
open Artifact (Bytes codes)
open NativeFileProtocol (Identity)
open LinuxPath ProofInbox
open Egress (Store Output)

namespace Egress.Store

def resolve (fs : Store) (e : Metadata.Inputs) (root : Identity × Bytes) (q : Path) :=
  if e.follow q then root else
    let part := HostPath.parts q
    (fs.pin part.parent,part.name)

def world (fs : Store) (e : Metadata.Inputs) (root : Identity × Bytes) : ProofInbox.Directory :=
  fun q => let loc := fs.resolve e root q; fs.files loc.1 loc.2

theorem nofollow {fs : Store} {e : Metadata.Inputs} {root : Identity × Bytes}
    {q : Path} {s : HostPath.Parts} (raw : s.raw = q) (split : s.Separated) (no : e.follow q = false) :
    fs.world e root q = fs.files (fs.pin s.parent) s.name := by
  simp [world,resolve,no,HostPath.parts_exact.mpr ⟨raw,split⟩]

theorem follow {fs : Store} {e : Metadata.Inputs} {root : Identity × Bytes}
    {q : Path} (yes : e.follow q = true) :
    q = e.path ∧ e.followRoot ∧ fs.world e root q = fs.files root.1 root.2 := by
  have pass := yes
  rw [Metadata.Inputs.follow,Bool.and_eq_true,beq_iff_eq] at pass
  exact ⟨pass.2,pass.1,by simp [world,resolve,yes]⟩

end Egress.Store

variable {seed : Bytes} {e : Metadata.Inputs} {fs : Store} {root : Identity × Bytes}
  {files : Files} {cs : List Nat} {q : Path} {d m : Nat} {src : List Nat}

/-- Includes a lookup that stops acquisition. Failed open and short read
are not required to have a successful unpack or an available file. -/
def Survey (seed : Bytes) (e : Metadata.Inputs) :=
  ∀ ⦃q d m⦄, ReadCall (observations e.env) e.path q d m →
    let s := e.packet q
    let out := (observations e.env q).bind (HostFile.read d m 1)
    ∃ g missing reached, Ingress.Packed seed e q d m g ∧
      LinuxMetadata.InputTrace s.x s.input (e.request q d m) missing reached out ∧
      InputSites g.l s.x s.input (e.request q d m) q missing (reached.map Prod.fst) ∧
      (missing = true ↔ reached = none ∧ out = none ∧ ∃ t,
        PathCall g.l s.x (.input (e.follow q)) s.input.path.reply t 51000 q ∧
          t.value = 18446744073709551614) ∧
      (reached.isSome = true ↔ s.passed ∧ s.input.path.raw.size ≤ m)

structure Mounted (seed : Bytes) (e : Metadata.Inputs) (fs : Store) (root : Identity × Bytes) : Prop where
  verified : LinuxSeed.verify seed = true
  honest : e.Honest (fs.world e root)
  maps : ReadEnv.Mappings e.env e.path
  pages : Ingress.Pages seed e

theorem Mounted.survey (h : Mounted seed e fs root) : Survey seed e :=
  fun _ _ _ call => input_paths h.verified h.honest h.maps h.pages call

/-- The exact original address and bytes even if a consumer reuses an
input pathname as the destination. Do not read claims back from a new
file under an old source name. -/
theorem NamedInput.lookup (h : NamedInput seed e (fs.world e root) q d m src) :
    let loc := fs.resolve e root q
    fs.files loc.1 loc.2 = some (e.packet q).body ∧ src = codes (e.packet q).body ∧
    HostPacking.pack 1 src = some (e.packet q).body :=
  ⟨h.body.entry,h.body.bytes,h.body.packed⟩

theorem NamedInput.kept {j : Output} {s : HostPath.Parts} {mem : Nat → Nat}
    {bs : Bytes} {r : HostFile.Request} {out : Bool × HostPath.Files}
    (h : NamedInput seed e (j.store.world e root) q d m src)
    (sent : Egress.Issued j seed mem bs r s out)
    (other : j.store.resolve e root q ≠ (j.store.pin s.parent,s.name)) :
    let loc := j.store.resolve e root q
    out.2 loc.1 loc.2 = some (e.packet q).body := by
  let loc := j.store.resolve e root q
  have old : j.store.files loc.1 loc.2 = some (e.packet q).body := h.lookup.1
  obtain ⟨_,_,_,_,eff⟩ := sent.service
  by_cases made : Egress.Created (j.plan seed mem s)
  · refine (sent.frame loc.1 loc.2 ?_).trans old
    intro id
    refine ⟨fun eq => other (Prod.ext id eq),?_⟩
    intro same
    rw [id,same] at old
    cases (eff.fresh made).symm.trans old
  have fail : out.1 = false := Bool.eq_false_iff.mpr (fun ok => made (eff.success ok).1)
  rw [fail] at eff
  rw [eff.failed.2.1 made]; exact old

end FormLang.Stage2.ProofGate
