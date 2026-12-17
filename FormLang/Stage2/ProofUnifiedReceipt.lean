import FormLang.Stage2.ProofUnifiedMode

/-! A receipt binds the entire reconstructed seed and the resolver's own
ordered closure to either artifact verifier. Observations are evidence, not
an assertion about the OS. Only the directory interpretation needs `Stable`.
Seed verification is relative to the checkout, not its authentication. -/
namespace FormLang.Stage2.ProofGate
open Artifact (Bytes)
open ProofInbox

variable {files : Files} {seed seed' bs other : Bytes} {obs obs' : Observations}
  {path : Path} {t u : Transcript} {world next : Directory}

def receiptAny (seed : Bytes) (obs : Observations) (path : Path) (t : Transcript) (bs : Bytes) : Bool :=
  LinuxSeed.verify seed && (load obs path).any (fun files => verifyAny files t bs)

theorem checksAny : receiptAny seed obs path t bs = true ↔
    LinuxSeed.verify seed = true ∧ ∃ files, load obs path = some files ∧ verifyAny files t bs = true := by
  rw [receiptAny,Bool.and_eq_true]
  cases load obs path <;> simp

theorem receiptAny_iff : receiptAny seed obs path t bs = true ↔
    (∃ b, LinuxSeed.Shipped b ∧ LinuxSeed.decode seed = some b) ∧
      ∃ files, load obs path = some files ∧
        (verify files t bs = true ∨ ProofVector.verify files t bs = true) := by
  simp only [checksAny,LinuxSeed.verify_iff,verifyAny_iff]

/-- Release evidence for the shared fragment: the cold-stage receipt and
an independent *live* whole-file reconstruction. Neither receipt establishes
execution of the extended parser on inputs outside this fragment. -/
def checkedBuild (core host : Bytes) (obs : Observations) (path : Path) (t : Transcript)
    (bs : Bytes) : Bool :=
  LinuxSeed.Live.verify host && receiptAny core obs path t bs

theorem checkedBuild_iff {core host} : checkedBuild core host obs path t bs = true ↔
    (∃ b, LinuxSeed.Live.Shipped b ∧ LinuxSeed.decode host = some b) ∧
    (∃ b, LinuxSeed.Shipped b ∧ LinuxSeed.decode core = some b) ∧
      ∃ files, load obs path = some files ∧
        (verify files t bs = true ∨ ProofVector.verify files t bs = true) := by
  rw [checkedBuild, Bool.and_eq_true, LinuxSeed.verify_iff, receiptAny_iff]

theorem receiptAny_exclusive (pass : receiptAny seed obs path t bs = true) :
    ∃ files, load obs path = some files ∧
      ((receipt seed obs path t bs = true ∧ ∀ u other, ProofVector.verify files u other = false) ∨
       (ProofVector.verify files t bs = true ∧ ∀ seed' u other, receipt seed' obs path u other = false)) := by
  obtain ⟨valid,fs,reads,ok⟩ := checksAny.mp pass
  refine ⟨fs,reads,?_⟩
  rcases verifyAny_exclusive ok with ⟨scalar,no⟩ | ⟨vector,no⟩
  · exact .inl ⟨checks.mpr ⟨valid,fs,reads,scalar⟩,no⟩
  · refine .inr ⟨vector,?_⟩
    intro seed' u other
    rw [receipt,reads,Option.any_some,no,Bool.and_false]

private theorem same_seed (valid : LinuxSeed.verify seed = true) :
    LinuxSeed.verify seed' = true ↔ seed = seed' := by
  constructor
  · intro ok
    exact Option.some.inj ((beq_iff_eq.mp valid).symm.trans (beq_iff_eq.mp ok))
  · rintro rfl; exact valid

theorem receiptAny_unique (a : receiptAny seed obs path t bs = true)
    (b : receiptAny seed' obs path u other = true) : seed = seed' ∧ bs = other := by
  obtain ⟨s,_,reads,x⟩ := checksAny.mp a
  obtain ⟨r,_,same,y⟩ := checksAny.mp b
  cases Option.some.inj (reads.symm.trans same)
  exact ⟨(same_seed s).mp r,verifyAny_unique x y⟩

theorem Inputs.of_load (stable : Stable obs world) (reads : load obs path = some files) :
    Inputs world path files := by
  refine ⟨load_directory stable reads,?_⟩
  obtain ⟨_,_,more,first,eq,_⟩ := load_observed reads
  obtain ⟨o,got,ok⟩ := first.observed
  exact ⟨_,o.contents,more,by rw [eq,ok.bytes],stable _ _ got ok.same⟩

/-- Recover one actual source closure and one proof snapshot. In every
full-read world agreeing on the initial reachable paths, this decides *all*
seed, transcript and ELF substitutions. No second graph is assumed. -/
theorem receiptAny_replay (pass : receiptAny seed obs path t bs = true) (stable : Stable obs world) :
    ∃ files p s, load obs path = some files ∧ Inputs world path files ∧
      From true files p ∧ Passed true p s t ∧ ∀ next, Agrees world next path →
        ∀ seed' u other, receiptAny seed' (regular next) path u other = true ↔
          seed = seed' ∧ Passed true p s u ∧ bs = other := by
  obtain ⟨valid,fs,reads,ok⟩ := checksAny.mp pass
  obtain ⟨p,s,src,checked,exactly⟩ := verifyAny_replay ok
  refine ⟨fs,p,s,reads,Inputs.of_load stable reads,src,checked,?_⟩
  intro next agree seed' u other
  rw [receiptAny,load_regular_of_agrees stable reads agree,Option.any_some,Bool.and_eq_true,
    same_seed valid,exactly]

theorem receiptAny_transfer (pass : receiptAny seed obs path t bs = true)
    (stable : Stable obs world) (agree : Agrees world next path) :
    receiptAny seed (regular next) path t bs = true := by
  obtain ⟨valid,fs,reads,ok⟩ := checksAny.mp pass
  exact checksAny.mpr ⟨valid,fs,load_regular_of_agrees stable reads agree,ok⟩

/-- In particular identical bytes cannot conceal a change of compiler
mode. Both verifiers are applied to the same *ordered* closure. -/
theorem receiptAny_stable_modes (a : receiptAny seed obs path t bs = true)
    (b : receiptAny seed' obs' path u other = true)
    (one : Stable obs world) (two : Stable obs' next) (agree : Agrees world next path) :
    ∃ files, load obs path = some files ∧ load obs' path = some files ∧
      ((verify files t bs = true ∧ verify files u other = true) ∨
       (ProofVector.verify files t bs = true ∧ ProofVector.verify files u other = true)) := by
  obtain ⟨_,fs,reads,x⟩ := checksAny.mp a
  obtain ⟨_,_,more,y⟩ := checksAny.mp b
  cases Option.some.inj ((load_regular_of_agrees one reads agree).symm.trans (load_regular two more))
  refine ⟨fs,reads,more,?_⟩
  rcases verifyAny_exclusive x with ⟨scalar,no⟩ | ⟨vector,no⟩
  · rw [verifyAny,no,Bool.or_false] at y
    exact .inl ⟨scalar,y⟩
  · rw [verifyAny,no,Bool.false_or] at y
    exact .inr ⟨vector,y⟩

/-- The second capture need not be a full read of its directory. Both
reads must have succeeded, but their descriptors and limits can differ. -/
theorem receiptAny_stable_match (a : receiptAny seed obs path t bs = true)
    (b : receiptAny seed' obs' path u other = true)
    (one : Stable obs world) (two : Stable obs' next) (agree : Agrees world next path) :
    seed = seed' ∧ bs = other ∧ t.Compatible u := by
  obtain ⟨_,_,_,_,_,_,ok,exactly⟩ := receiptAny_replay a one
  have full := receiptAny_transfer b two (next := next) (fun _ _ _ _ => rfl)
  obtain ⟨same,checked,eq⟩ := (exactly next agree _ _ _).mp full
  exact ⟨same,eq,ok.compatible checked⟩

theorem receiptAny_stable_unique (a : receiptAny seed obs path t bs = true)
    (b : receiptAny seed' obs' path u other = true)
    (one : Stable obs world) (two : Stable obs' next) (agree : Agrees world next path) :
    seed = seed' ∧ bs = other := by
  obtain ⟨same,eq,_⟩ := receiptAny_stable_match a b one two agree
  exact ⟨same,eq⟩

end FormLang.Stage2.ProofGate
