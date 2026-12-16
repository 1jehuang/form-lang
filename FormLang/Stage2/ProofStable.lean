import FormLang.Stage2.ProofReceipt

/-! Separate read availability from source meaning. The only observables
needed after a successful closure read are the contents of its reachable
entries. Retries can have different descriptors, limits and unrelated files.
A failure of the ideal full-read resolver cannot be repaired by changing
those descriptors. No assumption that the actual OS succeeds. -/
namespace FormLang.Stage2.ProofInbox
open ProofImports
open Artifact (codes)

abbrev Directory := Path → Option Artifact.Bytes

def fullRead (body : Artifact.Bytes) : HostFile.Read :=
  ⟨(1,1),(1,1),body.length,body,body.length,true⟩

def regular (world : Directory) : Observations := fun path => (world path).map fullRead

variable {obs obs' : Observations} {world other : Directory} {path dir : Path}
  {fs files : List File} {out : Option (List File)}

theorem regular_stable (world : Directory) : Stable (regular world) world := by
  intro p o h _
  obtain ⟨_,hit,rfl⟩ := Option.map_eq_some_iff.mp h
  exact hit

private theorem Trace.replace (h : Trace obs dir fs out) (ok : out = some files)
    (reads : ∀ f ∈ files, Observed obs' (sibling dir f.1) f.2) : Trace obs' dir fs out := by
  induction h with
  | done done => exact .done done
  | reject => contradiction
  | retry batch later ih =>
    refine .retry ⟨batch.requested,batch.width,?_,batch.fits⟩ (ih ok)
    obtain ⟨_,_,eq,_⟩ := later.result ok
    intro f hf
    have inBatch := batch.allowed f hf
    refine ⟨inBatch.request,reads f ?_,inBatch.size⟩
    rw [eq]
    exact List.mem_append_left _ (List.mem_append_right _ hf)

/-- The retry order is unchanged, not merely the set of files. -/
theorem load_replace {r} (ok : load obs path = some files) (valid : Root.Valid path r)
    (reads : ∀ f ∈ files, Observed obs' (sibling r.dir f.1) f.2) :
    load obs' path = some files := by
  obtain ⟨s,src,first,trace⟩ := load_iff.mp ok
  cases Option.some.inj ((rootName_iff.mpr valid).symm.trans (rootName_iff.mpr first.valid))
  refine load_iff.mpr ⟨_,src,⟨valid,?_,first.size⟩,trace.replace rfl reads⟩
  rw [← valid.path_eq]
  apply reads (codes r.stem,src)
  obtain ⟨_,_,eq,_⟩ := trace.result rfl
  rw [eq]; exact .head _

/-- Only the contents of entries reachable in the *first* directory are
held fixed. This includes the exact root path. No hypothesis about the
second import graph, aggregate sizes or order of its batches is required. -/
def Agrees (world other : Directory) (path : Path) : Prop :=
  ∀ r, Root.Valid path r → ∀ name, Reachable world r name →
    other (sibling r.dir name) = world (sibling r.dir name)

theorem load_regular_of_agrees (stable : Stable obs world) (ok : load obs path = some files)
    (same : Agrees world other path) : load (regular other) path = some files := by
  obtain ⟨r,valid,reach,all⟩ := load_world stable ok
  obtain ⟨_,_,_,_,_,_,snap⟩ := load_observed ok
  apply load_replace ok valid
  intro f hf
  obtain ⟨body,file,bytes⟩ := Option.map_eq_some_iff.mp (all f hf)
  have hit := (reach f.1).mpr (List.mem_map_of_mem hf)
  refine ⟨fullRead body,?_,rfl,rfl,Nat.le_refl _,rfl,bytes.symm,?_,?_⟩
  · simp only [regular,same r valid _ hit,file,Option.map_some]
  · exact List.ne_nil_of_length_pos (snap.sizes f hf).2.2.1
  · intro h
    have := (snap.bytes f hf).2 0 h
    omega

theorem load_regular (stable : Stable obs world) (ok : load obs path = some files) :
    load (regular world) path = some files :=
  load_regular_of_agrees stable ok (fun _ _ _ _ => rfl)

theorem load_transport (stable : Stable obs world) : load obs path = some files ↔
    load (regular world) path = some files ∧ ∃ r, Root.Valid path r ∧
      ∀ f ∈ files, Observed obs (sibling r.dir f.1) f.2 := by
  constructor
  · intro ok
    obtain ⟨r,src,more,first,eq,rest,_⟩ := load_observed ok
    refine ⟨load_regular stable ok,r,first.valid,?_⟩
    intro f hf
    rw [eq] at hf
    rcases List.mem_cons.mp hf with rfl | later
    · rw [first.valid.path_eq]; exact first.observed
    · exact (rest f later).observed
  · rintro ⟨ok,_,valid,reads⟩
    exact load_replace ok valid reads

end FormLang.Stage2.ProofInbox

namespace FormLang.Stage2.ProofGate
open ProofInbox

/-- Replayed captures of the same reachable byte content cannot attest
different executables even with a different seed, descriptor transcript,
unrelated directory entries and independent proof frames. -/
theorem stable_unique {obs obs' path seed seed' t u bs bs' world other}
    (a : receipt seed obs path t bs = true) (b : receipt seed' obs' path u bs' = true)
    (one : Stable obs world) (two : Stable obs' other) (agree : Agrees world other path) :
    seed = seed' ∧ bs = bs' := by
  obtain ⟨s,fs,reads,pass⟩ := checks.mp a
  obtain ⟨r,gs,more,ok⟩ := checks.mp b
  exact receipt_unique (checks.mpr ⟨s,fs,load_regular_of_agrees one reads agree,pass⟩)
    (checks.mpr ⟨r,gs,load_regular two more,ok⟩)

end FormLang.Stage2.ProofGate
