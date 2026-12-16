import FormLang.Stage2.LinuxPackIteration

/-! Stream a list of bounded source values over two disjoint, translated
virtual byte ranges. Only the actual packed span needs mapping, not a
rounded-up scratch range. Prefix induction leaves the remaining memory,
translation hits and registers ready for another iteration or rejection. -/
namespace FormLang.Stage2.LinuxPack
open Backend.X64 (XSt)
open Backend.Rv64 (le)
open HostPacking (Width)

def Mapped (p : Layout) (x : XSt) (a len : Nat) (wr : Bool) : Prop :=
  ∀ i < len, Hit (a+i) (p.ptr (a+i)) wr x.m

structure Buffers (p : Layout) (x : XSt) (s d input output : Nat) : Prop where
  src : Mapped p x s input false
  dst : Mapped p x d output true
  apart : s+input ≤ d ∨ d+output ≤ s

variable {p : Layout} {l : Loop} {x y : XSt} {s d n k m i j v : Nat} {wr : Bool}
  {ws pre rest : List Nat}

theorem Mapped.first (h : Mapped p x s n wr) (pos : 0 < n) : Hit s (p.ptr s) wr x.m := h 0 pos

theorem Mapped.drop (h : Mapped p x s (k+n) wr) (st : Stable x y) :
    Mapped p y (s+k) n wr := by
  intro i hi
  rw [Nat.add_assoc]; exact st.hit (h (k+i) (by omega))

theorem Buffers.keep (h : Buffers p x s d i j) (st : Stable x y) : Buffers p y s d i j :=
  ⟨fun a b => st.hit (h.src a b),fun a b => st.hit (h.dst a b),h.apart⟩

theorem Buffers.drop (h : Buffers p x s d (k+i) (m+j)) (st : Stable x y) :
    Buffers p y (s+k) (d+m) i j := by
  have apart := h.apart
  exact ⟨h.src.drop st,h.dst.drop st,by omega⟩

structure Batch (p : Layout) (l : Loop) (x : XSt) (s d : Nat) (ws : List Nat) : Prop where
  cursor : Cursor x s d ws.length
  buffers : Buffers p x s d (l.input * ws.length) (l.output * ws.length)
  srcAlign : s % l.input = 0
  dstAlign : d % l.output = 0
  srcRoom : s + l.input * ws.length < 2^64
  dstRoom : d + l.output * ws.length < 2^64
  fit : ∀ w ∈ ws, w < 256^l.input
  source : Holds p x s (wire l.input ws)

private theorem lane (hw : Width k) (aligned : s%k = 0) : s%8+k ≤ 8 := by
  rcases hw with rfl | rfl | rfl <;> omega

theorem Batch.head (h : Batch p l x s d (v :: ws)) : Access p l x s d ws.length v := by
  have ps := l.widths.1.pos
  have pd := l.widths.2.pos
  have sr := h.srcRoom
  have dr := h.dstRoom
  simp only [List.length_cons,Nat.mul_succ] at sr dr
  refine ⟨h.cursor,h.buffers.src.first ?_,h.buffers.dst.first ?_,lane l.widths.1 h.srcAlign,
    lane l.widths.2 h.dstAlign,by omega,by omega,h.fit _ (by simp),?_⟩
  · rw [List.length_cons,Nat.mul_succ]; omega
  · rw [List.length_cons,Nat.mul_succ]; omega
  · have source := h.source
    rw [wire_cons,Holds.append] at source
    exact source.1

theorem Batch.tail (h : Batch p l x s d (v :: ws)) (st : Stable x y)
    (c : Cursor y (s+l.input) (d+l.output) ws.length) (patch : Patch p x y d (le v l.output)) :
    Batch p l y (s+l.input) (d+l.output) ws := by
  have buffers := h.buffers
  have sr := h.srcRoom
  have dr := h.dstRoom
  simp only [List.length_cons,Nat.mul_succ] at buffers sr dr
  rw [Nat.add_comm _ l.input,Nat.add_comm _ l.output] at buffers
  refine ⟨c,buffers.drop st,?_,?_,by omega,by omega,fun w mem => h.fit w (by simp [mem]),?_⟩
  · rw [Nat.add_mod_right,h.srcAlign]
  · rw [Nat.add_mod_right,h.dstAlign]
  · have source := h.source
    rw [wire_cons,Holds.append,le_length] at source
    apply patch.keeps source.2
    have apart := buffers.apart
    rw [wire_length,le_length]; omega

/-- Exact successful prefix effect, with no assumption that the suffix
fits the destination width. -/
theorem Batch.prefix (h : Batch p l x s d (pre ++ rest)) (ok : ∀ w ∈ pre, w < 256^l.output) :
    ∃ z, Steps (l.pc (pre ++ rest).length) x (l.pc rest.length) z ∧ Stable x z ∧
      Batch p l z (s+l.input*pre.length) (d+l.output*pre.length) rest ∧
      Patch p x z d (wire l.output pre) := by
  induction pre generalizing x s d with
  | nil =>
    rw [List.nil_append] at h ⊢
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero]
    exact ⟨x,.refl,.refl x,h,.empty ..⟩
  | cons v pre ih =>
    rw [List.forall_mem_cons] at ok
    rw [List.cons_append] at h ⊢
    obtain ⟨y,first,st,c,patch⟩ := h.head.success ok.1
    obtain ⟨z,more,stable,final,written⟩ := ih (h.tail st c patch) ok.2
    rw [List.length_cons,show l.pc ((pre ++ rest).length+1) = l.first from rfl,
      List.length_cons,Nat.mul_succ,Nat.mul_succ,Nat.add_comm _ l.input,Nat.add_comm _ l.output,
      ← Nat.add_assoc,← Nat.add_assoc d,wire_cons]
    refine ⟨z,first.trans more,st.trans stable,final,patch.append ?_⟩
    rw [le_length]; exact written

theorem Batch.finish (h : Batch p l x s d ws) (ok : ∀ w ∈ ws, w < 256^l.output) :
    ∃ z, Steps (l.pc ws.length) x l.done z ∧ Stable x z ∧
      Cursor z (s+l.input*ws.length) (d+l.output*ws.length) 0 ∧
      Patch p x z d (wire l.output ws) := by
  have init : Batch p l x s d (ws ++ []) := by rw [List.append_nil]; exact h
  obtain ⟨z,steps,st,final,patch⟩ := init.prefix ok
  rw [List.append_nil] at steps
  exact ⟨z,steps,st,final.cursor,patch⟩

/-- Failure at *any* first oversized element. No following source value
is loaded. RCX still includes the rejected element. -/
theorem Batch.fault (h : Batch p l x s d (pre ++ v :: rest))
    (ok : ∀ w ∈ pre, w < 256^l.output) (bad : 256^l.output ≤ v) :
    ∃ z, Steps l.first x 0x16d z ∧ Stable x z ∧
      Cursor z (s+l.input*pre.length+l.input) (d+l.output*pre.length+(l.failedBytes v).length)
        (rest.length+1) ∧
      Patch p x z d (wire l.output pre ++ l.failedBytes v) := by
  obtain ⟨_,steps,st,batch,patch⟩ := h.prefix ok
  obtain ⟨z,last,stable,c,wrote⟩ := batch.head.fault bad
  have nz : (pre ++ v :: rest).length ≠ 0 := by simp
  rw [Loop.pc,ite_eq_right nz] at steps
  refine ⟨z,steps.trans last,st.trans stable,c,patch.append ?_⟩
  rw [wire_length]; exact wrote

end FormLang.Stage2.LinuxPack
