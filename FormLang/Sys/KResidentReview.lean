import FormLang.Sys.KResidentReviewRows
import FormLang.Sys.KResidentReviewList
import FormLang.Sys.KResidentStreamFraming

/-! The private predictor checks settled account rows in addition to predicting
serial replies. These messages never enter the guest. Bounds apply before a
body is read. No caller identity or storage authority follows from parsing. -/
namespace FormLang.Sys.KResident.Review

/-- One u64 epoch, u64 fuel and at most 17 bucket bytes per enabled owner. -/
def limit := 16 * (16 + 17)

def start? (header initial : Bytes) : Option (Header × Book) := do
  let h ← Stream.header? header
  let m ← decode h.enabled initial
  if accounts m = h.accounts then some (h, m) else none

/-- Use the independently retained bytes, not a list of expected prices.
The predictor has already returned a provisional turn on the proposed body.
It cannot advance to the next one until this check succeeds. Only true means
all owners paid. The false verdict exposes raw diagnostic refusals. -/
def confirm? (h : Header) (s : State) (m : Book) (data retained rows : Bytes) :
    Option (Book × Bool) := do
  if data != retained then none else
    let some (b, []) := readBatch h s retained | none
    let changes ← decode b.mask rows
    apply? m b.submitted changes

theorem start_iff {hdr initial h m} : start? hdr initial = some (h, m) ↔
    h.Valid ∧ hdr = h.bytes ∧ decode h.enabled initial = some m ∧ accounts m = h.accounts := by
  constructor
  · intro ok
    obtain ⟨k,hk,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨n,hn,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    cases ok
    exact ⟨(Stream.header?_iff.mp hk).1,(Stream.header?_iff.mp hk).2,hn,by assumption⟩
  · rintro ⟨valid,eq,rows,acc⟩
    simp [start?,Stream.header?_iff.mpr ⟨valid,eq⟩,rows,acc]

theorem confirm_iff {h s m data retained rows n bit} :
    confirm? h s m data retained rows = some (n,bit) ↔
      ∃ b changes, Batch.Valid h s b ∧ data = b.bytes ∧ retained = data ∧
        decode b.mask rows = some changes ∧ apply? m b.submitted changes = some (n,bit) := by
  constructor
  · intro ok
    by_cases same : data = retained
    · subst retained
      simp only [confirm?,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at ok
      split at ok <;> try contradiction
      rename_i b read
      obtain ⟨valid,body⟩ := readBatch_iff.mp read
      obtain ⟨changes,rows,apply⟩ := Option.bind_eq_some_iff.mp ok
      exact ⟨b,changes,valid,by simpa using body,rfl,rows,apply⟩
    · simp [confirm?,same] at ok
  · rintro ⟨b,changes,valid,rfl,rfl,dec,apply⟩
    have read := (readBatch_iff (bs := b.bytes) (rest := [])).mpr ⟨valid,by simp⟩
    simp [confirm?,read,dec,apply]

#print axioms start_iff
#print axioms confirm_iff
end FormLang.Sys.KResident.Review
