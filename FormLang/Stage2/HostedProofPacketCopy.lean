import FormLang.Stage2.HostedProofRun
import FormLang.Stage2.ProofDriverMemory

/-!
# Copy loops in the hosted proof driver

Each path below consumes the indicated words from host memory and produces
exactly `ProofDriver.write` in the guest window. The consumed suffix stays
intact at each step. In particular a zero image, source or payload word is
ordinary data, unlike the terminator copied by `character`.
-/
namespace FormLang.Stage2.HostedProof.Packet
open ProofDriver ProofJobs SelfHost SelfHost.Stage1

variable {s : St} {m : RAM} {d p i : Nat} {w : Cells}

theorem writeAppend (m : RAM) (d : Nat) (xs ys : Cells) :
    write m d (xs ++ ys) = write (write m d xs) (d + xs.length) ys := by
  induction xs generalizing m d with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, write, write, ih, List.length_cons]
    rw [show d + 1 + xs.length = d + (xs.length + 1) by omega]

/-- The three term loops differ in their branch targets, length source,
start of the host span, and offset from `dst` to the first body word. -/
inductive Span where
  | image | source | payload

namespace Span

def loop : Span → Code
  | .image => B.term_image
  | .source => B.term_source
  | .payload => B.term_payload

def done : Span → Code
  | .image => B.source_header
  | .source => B.payload_header
  | .payload => B.invoke

def src : Span → St → Nat
  | .image, s => s.regs R.image
  | .source, _ => 800000
  | .payload, _ => 3705120

def len : Span → St → RAM → Nat
  | .image, s, _ => s.regs R.size
  | .source, _, m => m 12013
  | .payload, _, m => m 12014

def offset : Span → Nat
  | .image => 2
  | _ => 1

def counter (s : St) (m : RAM) (i : Nat) : St := setReg (serve s m) R.p i

private theorem len_upd (b : Span) (s : St) (m : RAM) (lo : 16777216 ≤ d) (x : Nat) :
    b.len s (Isa.upd m d x) = b.len s m := by
  cases b
  · rfl
  · exact ite_eq_right (show 12013 ≠ d by omega)
  · exact ite_eq_right (show 12014 ≠ d by omega)

private theorem finish (b : Span) (eq : i = b.len s m) :
    Run b.loop (counter s m i) b.done (counter s m i) [] := by
  cases b
  · exact Run.yes (l := .source_header) (decide_eq_true eq) trivial trivial Run.refl
  · exact Run.yes (l := .payload_header) (decide_eq_true eq) trivial
      ⟨trivial,show 12013 < 33554432 by decide⟩ Run.refl
  · exact Run.yes (l := .invoke) (decide_eq_true eq) trivial
      ⟨trivial,show 12014 < 33554432 by decide⟩ Run.refl

private theorem bump (s : St) (m : RAM) (d i x : Nat) :
    setReg (store (counter s m i) d x) R.p (i+1) = counter s (Isa.upd m d x) (i+1) := by
  refine NamedScalar.State.ext ?_ rfl
  funext r
  by_cases h : r = R.p <;> simp [counter, setReg, store, serve, HostPort.setReg,
    HostPort.store, HostPort.serve, h]

private theorem step (b : Span) (ne : i ≠ b.len s m) (rd : b.src s + i < 16777216)
    (lo : 16777216 ≤ s.regs R.dst) (hi : s.regs R.dst + b.offset + i < 33554432) :
    Run b.loop (counter s m i) b.loop
      (counter s (Isa.upd m (s.regs R.dst + b.offset + i) (m (b.src s + i))) (i+1)) [] := by
  have off : s.regs R.dst + b.offset + i ≠ 9999 := by omega
  have base : s.regs R.dst + b.offset < 2^64 := by omega
  have dst : s.regs R.dst + b.offset + i < 2^64 := by omega
  have addr : b.src s + i < 2^64 := by omega
  have low : b.src s + i < 33554432 := by omega
  have inc : i+1 < 2^64 := by omega
  rw [← bump]
  cases b
  · exact Run.no (decide_eq_false ne) trivial trivial
      (Run.store off ⟨⟨trivial,trivial,base⟩,trivial,dst⟩ ⟨⟨trivial,trivial,addr⟩,low⟩ hi
        (Run.assign ⟨trivial,trivial,inc⟩ (Run.jump (l := .term_image) Run.refl)))
  · exact Run.no (decide_eq_false ne) trivial ⟨trivial,show 12013 < 33554432 by decide⟩
      (Run.store off ⟨⟨trivial,trivial,base⟩,trivial,dst⟩ ⟨⟨trivial,trivial,addr⟩,low⟩ hi
        (Run.assign ⟨trivial,trivial,inc⟩ (Run.jump (l := .term_source) Run.refl)))
  · exact Run.no (decide_eq_false ne) trivial ⟨trivial,show 12014 < 33554432 by decide⟩
      (Run.store off ⟨⟨trivial,trivial,base⟩,trivial,dst⟩ ⟨⟨trivial,trivial,addr⟩,low⟩ hi
        (Run.assign ⟨trivial,trivial,inc⟩ (Run.jump (l := .term_payload) Run.refl)))

private theorem suffix (b : Span) (s : St) (data : At m (b.src s + i) w)
    (len : i + w.length = b.len s m) (rd : b.src s + i + w.length ≤ 16777216)
    (lo : 16777216 ≤ s.regs R.dst) (hi : s.regs R.dst + b.offset + i + w.length ≤ 33554432) :
    Run b.loop (counter s m i) b.done
      (counter s (write m (s.regs R.dst + b.offset + i) w) (i + w.length)) [] := by
  induction w generalizing m i with
  | nil => exact b.finish len
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := At_cons.mp data
    rw [List.length_cons] at len rd hi ⊢
    have one := b.step (s := s) (m := m) (i := i) (by omega) (by omega) lo (by omega)
    rw [head] at one
    apply Run.silentThen one
    rw [write, Nat.add_assoc (s.regs R.dst + b.offset),
      show i + (xs.length + 1) = i + 1 + xs.length by omega]
    apply ih
    · rw [← Nat.add_assoc]; exact At_upd_out tail (.inr (by omega))
    · rw [b.len_upd s _ (by omega)]; omega
    · omega
    · omega

theorem copy (b : Span) (s : St) (data : At m (b.src s) w) (len : w.length = b.len s m)
    (rd : b.src s + w.length ≤ 16777216) (lo : 16777216 ≤ s.regs R.dst)
    (hi : s.regs R.dst + b.offset + w.length ≤ 33554432) :
    Run b.loop (counter s m 0) b.done
      (counter s (write m (s.regs R.dst + b.offset) w) w.length) [] := by
  simpa only [Nat.add_zero,Nat.zero_add] using
    b.suffix s (i := 0) data ((Nat.zero_add _).trans len) rd lo hi

end Span

/-- Affine copies use two moving pointers instead of a word index. -/
def moving (s : St) (m : RAM) (d p : Nat) := setReg (setReg (serve s m) R.dst d) R.p p

private theorem move (s : St) (m : RAM) (d p : Nat) :
    setReg (setReg (store (moving s m d p) d (m p)) R.dst (d+1)) R.p (p+1) =
      moving s (Isa.upd m d (m p)) (d+1) (p+1) := by
  refine NamedScalar.State.ext ?_ rfl
  funext r
  by_cases hp : r = R.p <;> by_cases hd : r = R.dst <;>
    simp [moving, setReg, store, serve, HostPort.setReg, HostPort.store, HostPort.serve, hp, hd]

private theorem moveOne (s : St) (m : RAM) (more : p < s.regs R.image + s.regs R.size)
    (rd : s.regs R.image + s.regs R.size ≤ 16777216) (lo : 16777216 ≤ d) (hi : d < 33554432) :
    Run B.copy_image (moving s m d p) B.copy_image (moving s (Isa.upd m d (m p)) (d+1) (p+1)) [] := by
  have bound : s.regs R.image + s.regs R.size < 2^64 := by omega
  have off : d ≠ 9999 := by omega
  have small : p < 33554432 := by omega
  have dst : d+1 < 2^64 := by omega
  have inc : p+1 < 2^64 := by omega
  rw [← move]
  exact Run.no (decide_eq_false (Nat.ne_of_lt more)) trivial ⟨trivial,trivial,bound⟩
    (Run.store off trivial ⟨trivial,small⟩ hi (Run.assign ⟨trivial,trivial,dst⟩
      (Run.assign ⟨trivial,trivial,inc⟩ (Run.jump (l := .copy_image) Run.refl))))

theorem copyImage (s : St) (data : At m p w) (len : p + w.length = s.regs R.image + s.regs R.size)
    (rd : s.regs R.image + s.regs R.size ≤ 16777216) (lo : 16777216 ≤ d)
    (hi : d + w.length ≤ 33554432) :
    Run B.copy_image (moving s m d p) B.copy_text
      (moving s (write m d w) (d + w.length) (p + w.length)) [] := by
  induction w generalizing m d p with
  | nil =>
    have bound : s.regs R.image + s.regs R.size < 2^64 := by omega
    exact Run.yes (l := .copy_text) (decide_eq_true len) trivial ⟨trivial,trivial,bound⟩ Run.refl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := At_cons.mp data
    rw [List.length_cons] at len hi ⊢
    have one := moveOne s m (p := p) (by omega) rd lo (by omega)
    rw [head] at one
    apply Run.silentThen one
    rw [write, show d + (xs.length + 1) = d + 1 + xs.length by omega,
      show p + (xs.length + 1) = p + 1 + xs.length by omega]
    exact ih (At_upd_out tail (.inr (by omega))) (by omega) (by omega) (by omega)

/-- At `parse` the two pointers still address the NUL, even though that
word has already been written to the packet. -/
def reading (s : St) (m : RAM) (d p ch : Nat) :=
  setReg (setReg (setReg (serve s m) R.ch ch) R.dst d) R.stop p

private theorem beginText (s : St) :
    Run B.copy_text s B.character (reading s s.mem (s.regs R.dst) (s.regs R.text) (s.regs R.ch)) [] := by
  have eq : reading s s.mem (s.regs R.dst) (s.regs R.text) (s.regs R.ch) =
      setReg s R.stop (s.regs R.text) := by
    refine NamedScalar.State.ext ?_ rfl
    funext r
    by_cases hc : r = R.ch
    · subst r; rfl
    by_cases hd : r = R.dst
    · subst r; rfl
    simp [reading, setReg, serve, HostPort.setReg, HostPort.serve, hc, hd]
  rw [eq]
  exact Run.assign trivial (Run.label Run.refl)

private theorem storedChar (s : St) (m : RAM) (d p ch : Nat) :
    store (setReg (reading s m d p ch) R.ch (m p)) d (m p) =
      reading s (Isa.upd m d (m p)) d p (m p) := by
  refine NamedScalar.State.ext ?_ rfl
  funext r
  by_cases h : r = R.ch
  · subst r; rfl
  · simp [reading, setReg, store, serve, HostPort.setReg, HostPort.store, HostPort.serve, h]

private theorem advanceChar (s : St) (m : RAM) (d p ch : Nat) :
    setReg (setReg (reading s m d p ch) R.dst (d+1)) R.stop (p+1) =
      reading s m (d+1) (p+1) ch := by
  refine NamedScalar.State.ext ?_ rfl
  funext r
  by_cases hp : r = R.stop <;> by_cases hd : r = R.dst <;>
    simp [reading, setReg, serve, HostPort.setReg, HostPort.serve, hp, hd]

private theorem same {q : Code} {t : St} (eq : s = t) : Run q s q t [] := by
  rw [eq]; exact Run.refl

private theorem character (s : St) (m : RAM) (ch : Nat) (ascii : m p ≤ 127)
    (more : p < s.regs R.end) (rd : s.regs R.end ≤ 16777216)
    (room : p ≤ s.regs R.text + s.regs R.n) (cap : s.regs R.text + s.regs R.n < 2^64)
    (lo : 16777216 ≤ d) (hi : d < 33554432) :
    Run B.character (reading s m d p ch) (if m p = 0 then B.parse else B.character)
      (reading s (Isa.upd m d (m p)) (if m p = 0 then d else d+1)
        (if m p = 0 then p else p+1) (m p)) [] := by
  have off : d ≠ 9999 := by omega
  have small : p < 33554432 := by omega
  refine Run.no (decide_eq_false (Nat.not_le.mpr more)) trivial trivial
    (Run.no (decide_eq_false (Nat.not_lt.mpr room)) trivial ⟨trivial,trivial,cap⟩
      (Run.assign ⟨trivial,small⟩ (Run.no (decide_eq_false (Nat.not_lt.mpr ascii)) trivial trivial
        (Run.store off trivial trivial hi ?_))))
  split
  · rename_i nul
    exact Run.yes (l := .parse) (decide_eq_true nul) trivial trivial (same (storedChar s m d p ch))
  · rename_i nz
    have dst : d+1 < 2^64 := by omega
    have inc : p+1 < 2^64 := by omega
    refine Run.no (decide_eq_false nz) trivial trivial (Run.assign ⟨trivial,trivial,dst⟩
      (Run.assign ⟨trivial,trivial,inc⟩ (Run.jump (l := .character) (same ?_))))
    change setReg (setReg (store (setReg (reading s m d p ch) R.ch (m p)) d (m p))
      R.dst (d+1)) R.stop (p+1) = _
    rw [storedChar, advanceChar]

private theorem chars (s : St) (ch : Nat) (data : At m p (w ++ [0]))
    (ascii : ∀ x ∈ w, 1 ≤ x ∧ x ≤ 127)
    (more : p + w.length < s.regs R.end) (rd : s.regs R.end ≤ 16777216)
    (room : p + w.length ≤ s.regs R.text + s.regs R.n) (cap : s.regs R.text + s.regs R.n < 2^64)
    (lo : 16777216 ≤ d) (hi : d + w.length < 33554432) :
    Run B.character (reading s m d p ch) B.parse
      (reading s (write m d (w ++ [0])) (d + w.length) (p + w.length) 0) [] := by
  induction w generalizing m d p ch with
  | nil =>
    have head := (At_cons.mp data).1
    have stop := character s m ch (p := p) (by rw [head]; decide) more rd room cap lo hi
    simp only [head, ite_true] at stop
    exact stop
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := At_cons.mp data
    obtain ⟨⟨nz,small⟩,rest⟩ := List.forall_mem_cons.mp ascii
    rw [List.length_cons] at more room hi ⊢
    have one := character s m ch (p := p) (head.symm ▸ small) (by omega) rd (by omega) cap lo (by omega)
    have ne : x ≠ 0 := by omega
    simp only [head, ne, ite_false] at one
    apply Run.silentThen one
    rw [List.cons_append, write, show d + (xs.length + 1) = d + 1 + xs.length by omega,
      show p + (xs.length + 1) = p + 1 + xs.length by omega]
    apply ih _ _ rest (by omega) (by omega) (by omega) (by omega)
    exact At_upd_out tail (.inr (by simp only [List.length_append,List.length_cons,List.length_nil]; omega))

theorem copyText (s : St) (data : At s.mem (s.regs R.text) (w ++ [0]))
    (ascii : ∀ x ∈ w, 1 ≤ x ∧ x ≤ 127)
    (more : s.regs R.text + w.length < s.regs R.end) (rd : s.regs R.end ≤ 16777216)
    (len : w.length ≤ s.regs R.n) (cap : s.regs R.text + s.regs R.n < 2^64)
    (lo : 16777216 ≤ s.regs R.dst) (hi : s.regs R.dst + w.length < 33554432) :
    Run B.copy_text s B.parse (reading s (write s.mem (s.regs R.dst) (w ++ [0]))
      (s.regs R.dst + w.length) (s.regs R.text + w.length) 0) [] :=
  Run.silentThen (beginText s) (chars s _ data ascii more rd (Nat.add_le_add_left len _) cap lo hi)

end FormLang.Stage2.HostedProof.Packet
