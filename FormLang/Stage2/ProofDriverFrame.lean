import FormLang.Stage2.ProofRealizerFrame
import FormLang.Stage2.ProofLogicGuestGuard
import FormLang.Stage2.AffineSource

/-! Caller-side checks at `invoke`, `term_frame`, `action`, `affine_frame`
and `compare` in `bootstrap/proofs.form`. The tests below run on untrusted
published cells. Their consequences for the independent source parsers do
not require any success, or even termination, of a checker. -/
namespace FormLang.Stage2.ProofDriver
open ProofJobs
open TermQuote (Snapshot)

/-- Only *exactly* 524288 selects the hosted action budget. The byte
budget in that mode is 786432, not the action limit. -/
def large (selector : Nat) := selector == 524288

def parser (kind : Nat) := 4 + kind + kind

theorem slots : (parser 3, parser 3 + 1) = (10,11) ∧
    (parser 4, parser 4 + 1) = (12,13) ∧ (parser 5, parser 5 + 1) = (14,15) := by decide

/-- `action` skips the operand, including when the operand is itself 7 or 8.
An incomplete pair is excluded by the word count before entering the scan. -/
def scan : Cells → Option Nat
  | [] => some 0
  | [_] => none
  | op :: _ :: tail =>
    if op > 8 then none else (scan tail).map fun n => if op < 7 then n else n + 1

private theorem emitted_length {op : Nat} (ok : op ≤ 8) (n : Nat) :
    (TermKernel.emitted op).length + n = if op < 7 then n else n + 1 := by
  by_cases lt : op < 7
  · have emp : TermKernel.emitted op = [] := by unfold TermKernel.emitted; split <;> simp_all <;> omega
    simp [emp,lt]
  · rcases (show op = 7 ∨ op = 8 by omega) with rfl | rfl <;> simp [TermKernel.emitted,Nat.add_comm]

theorem scan_iff {w : Cells} {n : Nat} : scan w = some n ↔
    ProofTerms.Opcodes w ∧ (TermKernel.commits w).length = n := by
  induction w using scan.induct generalizing n with
  | case1 => simp [scan,TermKernel.commits,show ProofTerms.Opcodes [] from .nil]
  | case2 =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | case3 op arg tail bad =>
    rw [scan,ite_eq_left bad]
    constructor
    · intro h; cases h
    · intro h; cases h.1; omega
  | case4 op arg tail ok ih =>
    rw [scan,TermKernel.commits,List.length_append]
    rw [ite_eq_right ok,Option.map_eq_some_iff,emitted_length (Nat.le_of_not_gt ok)]
    constructor
    · rintro ⟨k,hit,rfl⟩
      obtain ⟨valid,rfl⟩ := ih.mp hit
      exact ⟨.pair (Nat.le_of_not_gt ok) valid,rfl⟩
    · rintro ⟨valid,rfl⟩
      cases valid with
      | pair _ rest => exact ⟨_,ih.mpr ⟨rest,rfl⟩,rfl⟩

/-- Bound [base-1] *before* extracting the reported slice. -/
def extent (j : Job) (size words : Nat) : Bool :=
  if j.kind = 3 then decide (3 ≤ words ∧ words ≤ 1048577)
  else if j.kind = 5 then decide (3 ≤ words ∧ words ≤ 3 + size + 2 * j.text.length)
  else decide (8 ≤ words ∧ words ≤ 1024578)

def guardFrame (big : Bool) (image : Cells) (j : Job) (declared : Nat) (w : Cells) : Bool :=
  let n := w[0]?.getD 0
  let b := w[1]?.getD 0
  extent j image.length w.length &&
  if j.kind = 3 then
    decide (declared = j.names.length ∧ n ≤ 524288 ∧ n ≤ budget big ∧
      n + n + 1 = w.length ∧ scan w.tail = some j.names.length)
  else if j.kind = 5 then
    decide (0 < n ∧ n ≤ 131072 ∧ 4 * n = image.length ∧ 0 < b ∧ b ≤ j.text.length ∧
      w.length = 3 + image.length + 2 * b ∧ w[2]?.getD 0 ≤ 26 ∧
      (w.drop 3).take image.length = image)
  else
    decide (0 < n ∧ n ≤ 8192 ∧ 524290 + n + n + n ≤ b ∧ b ≤ 524288 + w.length - 3)

variable {big : Bool} {j : Job} {w image : Cells} {reported : Nat}

/-- For *any* accepted term frame, the parsed name count, counted wire
commits and job heading agree. The subsequent checker count is a separate test. -/
theorem term_guard (kind : j.kind = 3) : guardFrame big image j reported w = true ↔
    let n := w[0]?.getD 0
    (3 ≤ w.length ∧ w.length ≤ 1048577) ∧ reported = j.names.length ∧ n ≤ 524288 ∧
    n ≤ budget big ∧ n + n + 1 = w.length ∧ ProofTerms.Opcodes w.tail ∧
    (TermKernel.commits w.tail).length = j.names.length := by
  simp only [guardFrame,extent,kind,ite_true,Bool.and_eq_true,decide_eq_true_eq,scan_iff]

theorem term_source {s : Snapshot} {p : ProofSource.Plan} {imp root f}
    (plan : ProofSource.Planned big imp root p)
    (source : ProofTerms.SourceFrame big s (ProofTerms.lines p) w f) :
    guardFrame big s.image ⟨3,(ProofTerms.lines p).map ProofSource.Decl.name,
      ProofTerms.text (ProofTerms.lines p)⟩ f.declared w = true := by
  obtain ⟨_,declared,lo,hi,ops,_,count,n,wire,_,cap,bytes,len⟩ := source.guards plan
  have header : w[0]?.getD 0 = n := by rw [wire]; rfl
  apply (term_guard rfl).mpr
  simp only [List.length_map,header]
  exact ⟨⟨lo,hi⟩,declared,cap,bytes,len,ops,count⟩

theorem logic_source {t} (kind : j.kind = 4) (source : ProofLogic.Framed w t) :
    guardFrame big image j reported w = true := by
  obtain ⟨_,lo,hi,pos,cap,lower,upper,len,_⟩ := source
  simp only [guardFrame,extent,kind,show (4 : Nat) ≠ 3 by decide,show (4 : Nat) ≠ 5 by decide,
    ite_false,Bool.and_eq_true,decide_eq_true_eq]
  unfold LogicCheck.base at lower upper
  exact ⟨⟨lo,hi⟩,pos,cap,by omega,by omega⟩

theorem affine_source {f} (kind : j.kind = 5) (source : AffineSource.Source j.text image f) :
    guardFrame big image j reported f.words = true := by
  have parsed := (AffineSource.parse_iff ..).mpr source
  obtain ⟨size,copy,len,hi⟩ := AffineSource.publication parsed
  obtain ⟨pos,cap⟩ := AffineSource.term_count parsed
  simp only [guardFrame,extent,kind,show (5 : Nat) ≠ 3 by decide,ite_false,ite_true,
    Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨by omega,hi⟩,source.bounded.1,source.bounded.2.1,size,pos,cap,len,
    Nat.le_of_lt_succ f.out.isLt,copy⟩

/-- Save at 4000000 and restore at 524288 fit even for an untrusted
parser. In particular the affine count is bounded by the *actual* text. -/
theorem room {words size} (valid : Job.valid big j = true) (imageBound : size ≤ 524288)
    (ok : extent j size words = true) : 0 < words ∧ words ≤ 1048577 := by
  unfold extent at ok
  split at ok
  · exact ⟨Nat.lt_of_lt_of_le (by decide : 0 < 3) (of_decide_eq_true ok).1,(of_decide_eq_true ok).2⟩
  split at ok
  · rename_i kind
    simp only [Job.valid,Bool.and_eq_true,decide_eq_true_eq,kind,show (5 : Nat) ≠ 3 by decide,
      show (5 : Nat) ≠ 4 by decide,ite_false] at valid
    have := of_decide_eq_true ok
    omega
  · have := of_decide_eq_true ok
    omega

end FormLang.Stage2.ProofDriver
