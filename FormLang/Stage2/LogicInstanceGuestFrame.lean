import FormLang.Stage2.LogicInstanceGuestTables
import FormLang.Stage2.ProofLogicFootprint
import FormLang.Stage2.ProofDriverMemory

/-!
# Publication and driver readback

The slice is read at the relocated *physical* address. Both control words
are taken from execution of `publish`; neither is inferred from preflight.
Even unlabelled or unreachable rows are checked for transportable words.
-/
namespace FormLang.Stage2.LogicParserGuest.Instances
open LogicCheck SelfHost SelfHost.Stage1

/-- Exact slice just before the two status stores. -/
def slice (s : St) : Frame := ProofDriver.read s.mem 1048576 (s.regs R.out-524288)

def publish (s : St) := store (store s 524286 0) 524287 (s.regs R.out-524288)

theorem publish_run (s : St) : Run B.publish s B.halt (publish s) :=
  .store (.store (.jump .refl))

theorem publish_status (s : St) : (publish s).mem 524286 = 0 ∧
    (publish s).mem 524287 = s.regs R.out-524288 := by simp [publish,store]

theorem publish_read (s : St) :
    ProofDriver.read (publish s).mem 1048576 ((publish s).mem 524287) = slice s := by
  have atSlice : At (publish s).mem 1048576 (slice s) :=
    At_frame ProofDriver.read_at fun i lo _ =>
      (ite_eq_right (show i ≠ 524287 by omega)).trans (ite_eq_right (by omega))
  have len : (slice s).length = s.regs R.out-524288 := ProofDriver.read_length
  rw [(publish_status s).2,← len,ProofDriver.read_eq atSlice]

theorem slice_length (s : St) : (slice s).length = s.regs R.out-524288 := ProofDriver.read_length

theorem slice_get {s : St} {i : Nat} (hi : i < (slice s).length) :
    (slice s)[i]? = some (s.mem (1048576+i)) := by
  rw [List.getElem?_eq_getElem hi]
  exact congrArg some (ProofDriver.read_at i hi).symm

theorem slice_word {s : St} {p : Nat} (lo : 524288 ≤ p) (hi : p < s.regs R.out) :
    word (slice s) p = some (s.mem (p+524288)) := by
  rw [word,base,ite_eq_left lo,slice_get (by rw [slice_length]; omega),
    show 1048576+(p-524288) = p+524288 by omega]

theorem slice_triple {s : St} {p : Nat} (lo : 524288 ≤ p) (hi : p+3 ≤ s.regs R.out) :
    triple (slice s) p = some (fields s.mem p) := by
  rw [triple,slice_word lo (by omega),slice_word (p := p+1) (by omega) (by omega),
    slice_word (p := p+2) (by omega) (by omega),Nat.add_assoc p 1,Nat.add_assoc p 2]
  rfl

/-- Script evidence passed across `read_formula`. Bounds on argument words
come from the script grammar and actual lexer, not a frame validator. -/
structure Script (s : St) (raw : List Nat) : Prop where
  count : 0 < s.mem 1048576 ∧ s.mem 1048576 ≤ 8192
  length : raw.length = 3 * s.mem 1048576
  first : s.mem 5002 = 524290 + raw.length
  data : At s.mem 1048578 raw
  small : ∀ x ∈ raw, x < 2^64

variable {d : Plan} {core s : St} {p : Nat} {raw : List Nat}

namespace Packing

variable (h : Packing d core s d.stop)
include h

theorem span : base + (slice s).length = s.regs R.out := by
  have := h.low
  have := h.complete.lower
  have := d.bounds
  rw [base,slice_length]; omega

theorem rootWord : (slice s)[1]? = some (d.src.regs R.node) := by
  have := h.span
  have := h.low
  have := h.complete.lower
  have := d.bounds
  unfold base at *
  rw [slice_get (by omega)]
  exact congrArg some h.root

theorem chunk (row : d.RowAt p) (tag : d.tag p = 3) : Chunk d core s p := by
  have hi : p+3 ≤ d.stop := row.2.1
  exact h.done row (by omega) tag

private theorem original_words (row : d.RowAt p) :
    s.mem (p+524288) < 2^64 ∧ s.mem (p+524289) < 2^64 ∧ s.mem (p+524290) < 2^64 := by
  by_cases all : d.tag p = 3
  · have c := h.chunk row all
    have := c.high
    have := h.high
    rw [c.tag,c.count]
    unfold ptr at *
    omega
  · have eq := (h.original row (.inr all)).trans (h.complete.rows row)
    simp only [fields,erased,Plan.tag,Plan.left,Plan.right,Prod.mk.injEq] at eq
    have := d.small row
    rw [eq.1,eq.2.1,eq.2.2]
    split <;> omega

private theorem arena_words (lo : d.first ≤ p) (hi : p < s.regs R.out) :
    s.mem (p+524288) < 2^64 := by
  by_cases after : core.regs R.out ≤ p
  · exact h.small _ (by omega) (by omega)
  by_cases extra : d.stop ≤ p
  · rw [h.copies _ (by omega) (by omega)]
    exact h.complete.added _ (by omega) (by omega)
  let q := d.first + 3 * ((p-d.first)/3)
  have := d.aligned
  have row : d.RowAt q := by
    change d.first ≤ q ∧ q+3 ≤ d.stop ∧ q%3 = d.first%3
    unfold q; omega
  have words := h.original_words row
  have part : p+524288 = q+524288 ∨ p+524288 = q+524289 ∨ p+524288 = q+524290 := by
    unfold q; omega
  rcases part with eq | eq | eq
  · rw [eq]; exact words.1
  · rw [eq]; exact words.2.1
  · rw [eq]; exact words.2.2

theorem payload (sc : Script d.src raw) :
    ∃ tail, slice s = d.src.mem 1048576 :: d.src.regs R.node :: (raw ++ tail) ∧
      ∀ x ∈ tail, x < 2^64 := by
  let tail := ProofDriver.read s.mem (d.first+524288) (s.regs R.out-d.first)
  have first : d.first = 524290+raw.length := sc.first
  have data : At s.mem 1048578 raw :=
    At_frame sc.data fun i lo hi => h.script i lo (by omega)
  have atTail : At s.mem (1048578+raw.length) tail := by
    rw [show 1048578+raw.length = d.first+524288 by omega]
    exact ProofDriver.read_at
  have atAll : At s.mem 1048576 (d.src.mem 1048576 :: d.src.regs R.node :: (raw ++ tail)) :=
    At_cons.mpr ⟨h.count,At_cons.mpr ⟨h.root,At_append.mpr ⟨data,atTail⟩⟩⟩
  refine ⟨tail,?_,?_⟩
  · have := h.low
    have := h.complete.lower
    have := d.bounds
    have size : s.regs R.out - 524288 =
        (d.src.mem 1048576 :: d.src.regs R.node :: (raw ++ tail)).length := by
      simp only [List.length_cons,List.length_append,tail,ProofDriver.read_length]; omega
    rw [slice,size,ProofDriver.read_eq atAll]
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have := List.mem_range.mp hi
    rw [show d.first+524288+i = d.first+i+524288 by omega]
    exact h.arena_words (by omega) (by omega)

theorem framed (sc : Script d.src raw) : ProofLogic.Framed (slice s) raw := by
  obtain ⟨tail,eq,small⟩ := h.payload sc
  have root := d.root
  have lo : d.first ≤ d.src.regs R.node := root.1
  have hi : d.src.regs R.node+3 ≤ d.stop := root.2.1
  have start : d.first = 524290+raw.length := sc.first
  have span := h.span
  have := h.low
  have := h.high
  have := h.complete.lower
  have := d.bounds
  have := sc.count
  have := sc.length
  unfold base at span
  have len : 8 ≤ (slice s).length ∧ (slice s).length ≤ 1024578 := by omega
  unfold ProofLogic.Framed
  refine ⟨?_,len.1,len.2,?_⟩
  · rw [eq]
    intro x hx
    simp only [List.mem_cons,List.mem_append] at hx
    rcases hx with rfl | rfl | entry | rest
    · omega
    · omega
    · exact sc.small _ entry
    · exact small _ rest
  · have zero : (slice s)[0]? = some (d.src.mem 1048576) := by rw [eq]; rfl
    rw [zero,h.rootWord,Option.getD_some,Option.getD_some,h.span]
    exact ⟨sc.count.1,sc.count.2,by unfold base; omega,by omega,sc.length,by simp [eq]⟩

end Packing
end FormLang.Stage2.LogicParserGuest.Instances
