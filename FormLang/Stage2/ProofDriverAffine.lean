import FormLang.Stage2.ProofDriver
import FormLang.Stage2.AffineParserGuestSource

/-! Derive the affine part of the independent parser cut from actual slot
14 returns. The single-guest theorem `AffineReturn` concerns bytes, RAM and
steps only. Its zero-length result requires no source or checker success. -/
namespace FormLang.Stage2.ProofDriver
open Artifact (Bytes)
open LinuxSeed
open LinuxExec (Entry view Steps returnIP)
open ProofJobs (Job Cells)
open SelfHost (At)

def AffineCalls (bs : Bytes) (h : RAM) (io : Ports) : Prop :=
  ∀ j ∈ (run h io).seen, j.kind = 5 → ∃ w x start n y,
    Entry w x ∧ Same (view w x).mem (parserInput h j) ∧
    Backend.Rv64.ReachableSafe AffineParserGuest.program.code guestWords 0 (view w x) ∧
    address bs (parser j.kind) = some (imageBase + start) ∧
    Steps bs w.env start x returnIP y n ∧ Same (parsed h io j) (view w y).mem

abbrev AffineReturn : Prop :=
  ∀ {bs : Bytes} {w : LinuxExec.Window} {x y : LinuxExec.State} {start n : Nat} {text image : Cells},
    verify bs = true → Entry w x →
    Backend.Rv64.ReachableSafe AffineParserGuest.program.code guestWords 0 (view w x) →
    image.length ≤ 524288 → text.length ≤ 131072 → (∀ c ∈ text, 0 < c ∧ c < 128) →
    At (view w x).mem 524288 ((image.length :: image) ++ (text ++ [0])) →
    address bs 14 = some (imageBase+start) → Steps bs w.env start x returnIP y n →
    let m := (view w y).mem
    m 524287 = 0 ∨ ∃ f, AffineSource.parse text image = some f ∧
      m 524287 = f.words.length ∧ m 524286 = 0 ∧ At m 2097152 f.words

variable {bs : Bytes} {h : RAM} {io : Ports} {j : Job} {p : ProofSource.Plan}

/-- No checker or caller success premise. On a nonempty publication, the
slot 14 trace itself entails both `affine_frame` and the source match. -/
theorem AffineCalls.publication (calls : AffineCalls bs h io) (verified : verify bs = true)
    (parse : AffineReturn) (bound : header h = true) (valid : j.valid (large (h 12012)) = true)
    (hit : j ∈ (run h io).seen) (kind : j.kind = 5) :
    parsed h io j 524287 = 0 ∨ (precheck h io j = 0 ∧ matchesAffine h io j = true) := by
  obtain ⟨w,x,start,n,y,entry,same,safe,addr,steps,out⟩ := calls j hit kind
  have room := packet_room bound valid
  simp only [packet,kind,show (5 : Nat) ≠ 3 by decide,ite_false,ite_true] at room
  have input : At (view w x).mem 524288 (counted (snapshot h).image ++ (j.text ++ [0])) := by
    apply SelfHost.Stage1.At_frame ((special_input (h := h)).2 kind)
    intro i _ hi
    exact same i (Nat.lt_trans hi (Nat.lt_trans room (by decide)))
  simp only [ProofJobs.Job.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  have size := valid.1.1.2.2.2.2.2.2
  simp [kind] at size
  have ascii : ∀ c ∈ j.text, 0 < c ∧ c < 128 := fun c hc =>
    of_decide_eq_true (List.all_eq_true.mp valid.2 c hc)
  rw [kind] at addr
  have image := (spans bound).1
  rcases parse verified entry safe image size ascii input addr steps with
    zero | ⟨f,line,len,code,words⟩
  · exact .inl ((out _ (by decide)).trans zero)
  obtain ⟨_,_,positive,hi⟩ := AffineSource.publication line
  have here : At (parsed h io j) (src j) f.words := by
    rw [src,ite_eq_left kind]
    apply SelfHost.Stage1.At_frame words
    intro i _ lim
    exact out i (by unfold guestWords; omega)
  have exactFrame := frame_eq here ((out _ (by decide)).trans len)
  have source := (AffineSource.parse_iff ..).mp line
  refine .inr ⟨precheck_iff.mpr ⟨?_,(out _ (by decide)).trans code,?_⟩,
    affine_match_iff.mpr ⟨f,source,exactFrame.symm⟩⟩
  · rw [out _ (by decide),len]; omega
  · rw [exactFrame]; exact affine_source kind source

/-- No affine correspondence hypothesis remains. The logic and term
bindings are still independent source checks on the reached frames. -/
theorem AffineCalls.corresponds (calls : AffineCalls bs h io) (verified : verify bs = true)
    (parse : AffineReturn) (ok : verdict h io = 1)
    (logic : ProofLogic.preflight p.assigned (frames h io 4) = true)
    (terms : ProofTerms.preflight (large (h 12012)) (snapshot h) (ProofTerms.lines p)
      (frames h io 3).head? = true) : Corresponds h io p := by
  refine ⟨?_,logic,terms⟩
  intro j sel
  obtain ⟨seen,kind⟩ := selected.mp sel
  obtain ⟨bound,done⟩ := consumed (verdict_iff.mp ok)
  have valid := List.all_eq_true.mp done.valid j seen
  have nonzero := (precheck_iff.mp (attempt_iff.mp (done.accepted _ seen)).1).1
  exact ((calls.publication verified parse bound valid seen kind).resolve_left nonzero).2

end FormLang.Stage2.ProofDriver
