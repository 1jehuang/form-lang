import FormLang.Stage2.HostedDriverTableRow
import FormLang.Stage2.HostPortExpr

/-! Fold the table by induction, not by reducing the RAM update function
on the literal file. Increasing IDs both justify the freshness loads and
protect all already-installed pointers and lengths. The scan never writes
at or beyond the next row, including the final NUL. -/
namespace FormLang.Stage2.HostedDriver.Table
open SelfHost SelfHost.Stage1

def raw (rs : List Row) := rs.flatMap Row.raw

theorem raw_cons (r : Row) (rs : List Row) : raw (r :: rs) = r.raw ++ raw rs := rfl

theorem raw_append (rs ss : List Row) : raw (rs ++ ss) = raw rs ++ raw ss :=
  List.flatMap_append

/-- Strict increase from `prev` is checked between adjacent rows only. -/
inductive Ordered : Nat → List Row → Prop where
  | nil {prev} : Ordered prev []
  | cons {prev r rs} (valid : Row.Valid r) (gt : prev < r.id) (rest : Ordered r.id rs) :
      Ordered prev (r :: rs)

variable {r : Row} {rs : List Row} {m a : Mem} {s t : St} {prev p : Nat}

theorem Ordered.member (h : Ordered prev rs) (hr : r ∈ rs) :
    r.Valid ∧ prev < r.id ∧ r.id < 1000 := by
  induction h with
  | nil => contradiction
  | cons valid gt rest ih =>
    rcases List.mem_cons.mp hr with rfl | mem
    · exact ⟨valid,gt,valid.bound⟩
    · obtain ⟨v,lo,hi⟩ := ih mem
      exact ⟨v,Nat.lt_trans gt lo,hi⟩

theorem Ordered.unique (h : Ordered prev rs) : (rs.map Row.id).Nodup := by
  induction h with
  | nil => exact .nil
  | cons valid gt rest ih =>
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih⟩
    intro same
    obtain ⟨r,mem,eq⟩ := List.mem_map.mp same
    exact (Nat.ne_of_gt (rest.member mem).2.1) eq

/-- No truncation: the value words are followed immediately by the NUL
that replaced this row's LF. -/
structure Stored (m : Mem) (r : Row) (ptr : Nat) : Prop where
  pointer : m (1000+r.id) = ptr
  length : m (2000+r.id) = r.value.length
  words : At m ptr (r.value ++ [0])

private theorem installed (h : r.Valid) (input : At m p r.raw) (lo : 300000 ≤ p) :
    Stored (r.install m p) r (p+4) := by
  have small := h.bound
  rw [Row.raw,At_cons,At_cons,At_cons,At_cons,At_append] at input
  have body := input.2.2.2.2.1
  unfold Row.install
  constructor
  · simp only [upd_apply]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left trivial]
  · simp only [upd_apply]
    rw [ite_eq_right (by omega),ite_eq_left trivial]
  · exact At_snoc (At_upd_out (At_upd_out body (.inl (by omega))) (.inl (by omega))) 0

private theorem unchanged (i : Nat) (ptr : i ≠ 1000+r.id) (len : i ≠ 2000+r.id)
    (lf : i ≠ p+4+r.value.length) : r.install m p i = m i := by
  simp only [Row.install,upd_apply,ite_eq_right lf,ite_eq_right len,ite_eq_right ptr]

/-- The frame includes the two frozen table prefixes, all earlier text
and all text beyond the current suffix. -/
def Frame (m a : Mem) (prev p endPos : Nat) : Prop :=
  ∀ i, (i ≤ 1000+prev ∨ 2000 ≤ i) → (i ≤ 2000+prev ∨ 3000 ≤ i) →
    (i < p ∨ endPos ≤ i) → a i = m i

private theorem keep {endPos : Nat} (h : r.Valid) (lo : 300000 ≤ p)
    (written : Stored m r (p+4)) (frame : Frame m a r.id (p + r.raw.length) endPos) :
    Stored a r (p+4) := by
  have small := h.bound
  rw [Row.size] at frame
  refine ⟨(frame _ (by omega) (by omega) (by omega)).trans written.pointer,
    (frame _ (by omega) (by omega) (by omega)).trans written.length, At_frame written.words ?_⟩
  intro i low high
  rw [List.length_append,List.length_singleton] at high
  exact frame i (by omega) (by omega) (by omega)

structure Complete (m : Mem) (prev p : Nat) (rs : List Row) (t : St) : Prop where
  cursor : t.regs R.p = p + (raw rs).length
  bounded : HostPort.Bounded t.mem
  frame : Frame m t.mem prev p (p + (raw rs).length)
  layout : ∀ pre r post, rs = pre ++ r :: post → Stored t.mem r (p + (raw pre).length + 4)

private theorem prepend (valid : r.Valid) (gt : prev < r.id) (lo : 300000 ≤ p)
    (input : At m p r.raw) (tail : Complete (r.install m p) r.id (p+r.raw.length) rs t) :
    Complete m prev p (r :: rs) t := by
  have size : p + (raw (r :: rs)).length = p + r.raw.length + (raw rs).length := by
    rw [raw_cons,List.length_append,Nat.add_assoc]
  refine ⟨tail.cursor.trans size.symm,tail.bounded,?_,?_⟩
  · intro i ptr len text
    have small := valid.bound
    have pos := r.size
    rw [size] at text
    exact (tail.frame i (by omega) (by omega) (by omega)).trans
      (unchanged i (by omega) (by omega) (by omega))
  · intro pre x post split
    cases pre with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj split
      exact keep valid lo (installed valid input lo) tail.frame
    | cons y ys =>
      obtain ⟨rfl,eq⟩ := List.cons.inj split
      rw [raw_cons,List.length_append,← Nat.add_assoc]
      exact tail.layout ys x post eq

/-- The terminal load comes from the input NUL, even when there are gaps
in the ID sequence or stale data in the length table. -/
theorem Ordered.run (h : Ordered prev rs) (hp : s.regs R.p = p) (lo : 300000 ≤ p)
    (hi : p + (raw rs).length ≤ 332768) (input : At s.mem p (raw rs ++ [0]))
    (empty : ∀ i, prev < i → i < 1000 → s.mem (1000+i) = 0) (bounded : HostPort.Bounded s.mem) :
    ∃ t, Run B.line s B.options t [] ∧ Complete s.mem prev p rs t := by
  induction h generalizing s p with
  | nil =>
    have stop : s.mem (s.regs R.p) = 0 := by rw [hp]; exact (At_cons.mp input).1
    have addr : s.regs R.p < 33554432 := by omega
    refine ⟨s, Run.yes (l := .options) (decide_eq_true stop) ⟨trivial,addr⟩ trivial Run.refl,
      hp, bounded, fun _ _ _ _ => rfl, ?_⟩
    intro pre r post eq
    simp at eq
  | @cons prev r rs valid gt _ ih =>
    rw [raw_cons,List.length_append,← Nat.add_assoc] at hi
    rw [raw_cons,List.append_assoc,At_append] at input
    have small := valid.bound
    have size := r.size
    obtain ⟨u,one,mem,pu⟩ := Row.run valid (by omega) hp lo (by omega) input.1 (empty _ gt small)
    have next : At u.mem (p+r.raw.length) (raw rs ++ [0]) := by
      rw [mem]
      exact At_frame input.2 fun i low _ => unchanged i (by omega) (by omega) (by omega)
    have fresh : ∀ i, r.id < i → i < 1000 → u.mem (1000+i) = 0 := by
      intro i after lt
      rw [mem,unchanged _ (by omega) (by omega) (by omega)]
      exact empty i (by omega) lt
    have fits : HostPort.Bounded u.mem := by
      rw [mem]
      exact ((bounded.upd _ (by omega)).upd _ (by omega)).upd _ (by decide)
    obtain ⟨t,path,tail⟩ := ih pu (by omega) hi next fresh fits
    rw [mem] at tail
    exact ⟨t,one.thenSilent path,prepend valid gt lo input.1 tail⟩

end FormLang.Stage2.HostedDriver.Table
