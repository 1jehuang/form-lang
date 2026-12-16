import FormLang.Stage2.ProofDriverFrame
import FormLang.Stage2.ProofRealizerHeap

/-! Word RAM in the two address spaces of `proofs.form`. A guest address
`a` is accessed by the host at `16777216 + a`. The guest window is separate
from the host, port 1 resets that window, and host inputs are immutable as
specified in the header of `proofs.form`. These are caller operations, not
an implementation proof of port 1, host address translation or MMIO. -/
namespace FormLang.Stage2.ProofDriver
open ProofJobs SelfHost SelfHost.Stage1
open TermQuote (Snapshot)

abbrev RAM := Nat → Nat

def read (m : RAM) (addr len : Nat) : Cells := (List.range len).map fun i => m (addr+i)

/-- In increasing address order, as in the save and restore loops. -/
def write (m : RAM) (addr : Nat) : Cells → RAM
  | [] => m
  | c :: cs => write (Isa.upd m addr c) (addr+1) cs

variable {m h : RAM} {addr len i : Nat} {w : Cells} {j : Job}

@[simp] theorem read_length : (read m addr len).length = len := by simp [read]

theorem read_at : At m addr (read m addr len) := by
  intro k inside
  simp only [read,List.getElem_map,List.getElem_range]

theorem read_eq (here : At m addr w) : read m addr w.length = w := by
  apply List.ext_getElem read_length
  intro k a b
  exact (read_at k a).symm.trans (here k b)

theorem write_out (outside : i < addr ∨ addr + w.length ≤ i) : write m addr w i = m i := by
  induction w generalizing m addr with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons] at outside
    rw [write,ih (by omega),Isa.upd,ite_eq_right (by omega)]

theorem write_at : At (write m addr w) addr w := by
  induction w generalizing m addr with
  | nil => exact At_nil _ _
  | cons c cs ih =>
    rw [write,At_cons,write_out (.inl (by omega)),Isa.upd,ite_eq_left rfl]
    exact ⟨rfl,ih⟩

theorem write_preserves {base : Nat} {data : Cells} (here : At m base data)
    (apart : base + data.length ≤ addr ∨ addr + w.length ≤ base) :
    At (write m addr w) base data := At_frame here fun _ lo hi => write_out (by omega)

/-- Nothing here requires a nonempty module, image or quoted span. -/
def header (h : RAM) : Bool :=
  decide (h 12000 ≤ h 12001 ∧ h 12001 ≤ 16777216 ∧ h 12001 - h 12000 ≤ 1048576 ∧
    h 12002 ≤ 16777216 ∧ h 12003 ≤ 524288 ∧ h 12002 + h 12003 ≤ 16777216 ∧
    h 12013 ≤ 131072 ∧ h 12014 ≤ 241664)

def snapshot (h : RAM) : Snapshot :=
  ⟨read h (h 12002) (h 12003), read h 800000 (h 12013), read h 3705120 (h 12014)⟩

theorem spans (ok : header h = true) : (snapshot h).image.length ≤ 524288 ∧
    (snapshot h).source.length ≤ 131072 ∧ (snapshot h).payload.length ≤ 241664 := by
  simp only [snapshot,read_length]
  exact ⟨(of_decide_eq_true ok).2.2.2.2.1,(of_decide_eq_true ok).2.2.2.2.2.2⟩

def counted (w : Cells) := w.length :: w

/-- `copy_image` precedes `copy_text` only for affine. `term_image`,
`term_source` and `term_payload` follow the *copied NUL*, not the last
nonzero character. Words within any of those three spans may be zero. -/
def packet (s : Snapshot) (j : Job) : Cells :=
  if j.kind = 3 then (j.text ++ [0]) ++ (counted s.image ++ (counted s.source ++ counted s.payload))
  else if j.kind = 5 then counted s.image ++ (j.text ++ [0])
  else j.text ++ [0]

/-- Fresh kernel RAM. The only surviving non-payload word is the selector.
`[base - 2]` starts at zero from reset and is explicitly zeroed at stage. -/
def load (selector : Nat) (w : Cells) : RAM :=
  let m := write (fun _ => 0) 524288 w
  Isa.upd (Isa.upd (Isa.upd m 524284 selector) 524286 0) 524287 0

/-- The parser and checker can use the same loader because no prior status
in the cleared window can contribute to either result. -/
structure Fresh (m : RAM) (selector : Nat) (w : Cells) : Prop where
  input : At m 524288 w
  selected : m 524284 = selector
  clean : ∀ i, i ≠ 524284 → (i < 524288 ∨ 524288 + w.length ≤ i) → m i = 0

variable {selector : Nat}

theorem loaded : Fresh (load selector w) selector w := by
  unfold load
  constructor
  · exact At_upd_out (At_upd_out (At_upd_out write_at (by simp)) (by simp)) (by simp)
  · rfl
  · intro i ne out
    simp only [Isa.upd,ne,ite_false,write_out out,ite_self]

theorem Fresh.zero (h : Fresh m selector w) : m 524285 = 0 ∧ m 524286 = 0 ∧ m 524287 = 0 :=
  ⟨h.clean _ (by decide) (.inl (by decide)),h.clean _ (by decide) (.inl (by decide)),
   h.clean _ (by decide) (.inl (by decide))⟩

theorem Fresh.profile (input : Fresh m selector w) :
    TermHeap.profile m = ProofTerms.mode (large selector) := by
  rw [ProofTerms.profile_iff,input.selected,large,beq_iff_eq]

def parserInput (h : RAM) (j : Job) := load (h 12012) (packet (snapshot h) j)

theorem parser_fresh : Fresh (parserInput h j) (h 12012) (packet (snapshot h) j) := loaded

theorem term_input (kind : j.kind = 3) :
    let m := parserInput h j
    let a := 524288 + j.text.length + 1
    let b := a + 1 + h 12003
    let c := b + 1 + h 12013
    At m 524288 (j.text ++ [0]) ∧
      m a = h 12003 ∧ At m (a+1) (snapshot h).image ∧
      m b = h 12013 ∧ At m (b+1) (snapshot h).source ∧
      m c = h 12014 ∧ At m (c+1) (snapshot h).payload := by
  have ok := (parser_fresh (h := h) (j := j)).input
  simp only [packet,kind,ite_true,counted,At_append,At_cons,snapshot,read_length,
    List.length_append,List.length_cons,List.length_nil,Nat.zero_add,and_assoc,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] at ok ⊢
  exact ok

theorem special_input :
    (j.kind = 4 → At (parserInput h j) 524288 (j.text ++ [0])) ∧
    (j.kind = 5 → At (parserInput h j) 524288 (counted (snapshot h).image ++ (j.text ++ [0]))) := by
  have ok := (parser_fresh (h := h) (j := j)).input
  constructor <;> intro k <;> simpa [packet,k] using ok

/-- Even with large text, all three counted windows end below the lexer. -/
theorem packet_room (ok : header h = true) (valid : j.valid (large (h 12012)) = true) :
    524288 + (packet (snapshot h) j).length < 2300000 := by
  obtain ⟨image,source,payload⟩ := spans ok
  simp only [Job.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  have bytes := valid.1.1.2.2.2.2.2.2
  have cap : budget (large (h 12012)) ≤ 786432 := by cases large (h 12012) <;> decide
  have textBound : j.text.length ≤ 786432 := by
    split at bytes
    · exact Nat.le_trans bytes cap
    · split at bytes <;> omega
  unfold packet
  split
  · simp only [counted,List.length_append,List.length_cons,List.length_nil]; omega
  · split <;> simp only [counted,List.length_append,List.length_cons,List.length_nil] <;> omega

/-- The scratch is in host RAM, ending strictly below word 6000000. -/
def save (h : RAM) (w : Cells) := write h 4000000 w

def restore (h : RAM) (w : Cells) :=
  let tmp := save h w
  load (tmp 12012) (read tmp 4000000 w.length)

theorem saved : At (save h w) 4000000 w ∧ ∀ a < 4000000, save h w a = h a :=
  ⟨write_at,fun _ lt => write_out (.inl lt)⟩

theorem restored : restore h w = load (h 12012) w := by
  obtain ⟨atSave,same⟩ := saved (h := h) (w := w)
  rw [restore,same _ (by decide),read_eq atSave]

theorem checker_fresh : Fresh (restore h w) (h 12012) w := by rw [restored]; exact loaded

/-- No stale frame, status, parser heap, or host word can leak into the
checker on a short next call, even when scratch still holds the long tail. -/
theorem independent {h' : RAM} (sel : h 12012 = h' 12012) : restore h w = restore h' w := by
  rw [restored,restored,sel]

end FormLang.Stage2.ProofDriver
