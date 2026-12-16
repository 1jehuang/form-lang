import FormLang.Stage2.LogicParserGuestPool
import FormLang.Stage2.LogicParserGuestRaw

/-! Compositional scan invariant. At most one token and at most one
five-word node are charged per input byte. In particular both stores are
strictly below the start of the next workspace, including on the last byte.
No token or character remaining in the input is assumed valid. -/
namespace FormLang.Stage2.LogicParserGuest
open SelfHost SelfHost.Stage1
open LogicSource (Bytes)

structure Ready (s : St) (a : Names) : Prop where
  pool : ∃ f, Pool s.mem (s.regs R.heap) f a
  pc : 524288 ≤ s.regs R.pc
  tok : 2600000 ≤ s.regs R.tok
  count : s.regs R.tok + 524288 ≤ 2600000 + s.regs R.pc
  space : s.regs R.heap + 5 * 524288 ≤ 3000000 + 5 * s.regs R.pc
  status : s.mem 524286 = 1 ∧ s.mem 524287 = 0

structure Moved (s t : St) (a b : Names) (len : Nat) (xs : List Raw) : Prop where
  ready : Ready t b
  pc : t.regs R.pc = s.regs R.pc + len
  tok : t.regs R.tok = s.regs R.tok + xs.length
  size : xs.length ≤ len
  frame : ∀ i, 5001 ≤ i → i < s.regs R.tok → t.mem i = s.mem i
  ext : Extends a b
  valid : ∀ x ∈ xs, x.Valid b
  out : At t.mem (s.regs R.tok) (xs.map (Raw.word b))

variable {s t u : St} {m : Mem} {a b d f : Names} {n k i : Nat} {x : Raw} {xs ys : List Raw}

theorem Ready.room (r : Ready s a) (le : s.regs R.pc ≤ 786432) : s.regs R.tok < 3000000 := by
  have := r.count; omega

theorem Ready.emit (r : Ready s a) (le : s.regs R.pc ≤ 786432) (pos : 0 < n)
    (pc : t.regs R.pc = s.regs R.pc + n) (tok : t.regs R.tok = s.regs R.tok + 1)
    (space : t.regs R.heap ≤ s.regs R.heap + 5 * n) (pool : Pool m (t.regs R.heap) f b)
    (same : Below s.mem m) (write : t.mem = Isa.upd m (s.regs R.tok) (x.word b))
    (ext : Extends a b) (live : x.Valid b) : Moved s t a b n [x] := by
  have lo := r.pc
  have start := r.tok
  have bound := r.space
  have count := r.count
  have frame : ∀ i, 5001 ≤ i → i < s.regs R.tok → t.mem i = s.mem i := by
    intro i lower upper
    rw [write,Isa.upd,ite_eq_right (by omega),same i lower (Nat.lt_trans upper (r.room le))]
  refine ⟨⟨⟨f,?_⟩,by omega,by omega,by omega,by omega,?_⟩,pc,tok,pos,frame,ext,
    List.forall_mem_singleton.mpr live,?_⟩
  · rw [write]; exact pool.store (by omega) (r.room le) _
  · rw [frame _ (by decide) (by omega),frame _ (by decide) (by omega)]
    exact r.status
  · rw [write,List.map_cons,At_cons]; exact ⟨ite_eq_left rfl, At_nil _ _⟩

theorem Ready.skip (r : Ready s a) (pc : t.regs R.pc = s.regs R.pc + 1)
    (tok : t.regs R.tok = s.regs R.tok) (heap : t.regs R.heap = s.regs R.heap)
    (mem : t.mem = s.mem) : Moved s t a a 1 [] := by
  have := r.pc
  have := r.tok
  have := r.space
  have := r.count
  refine ⟨⟨?_,by omega,by omega,by omega,by omega,by rw [mem]; exact r.status⟩,
    pc,tok,by decide,fun i _ _ => congrFun mem i,Extends.refl,by simp,At_nil _ _⟩
  rw [mem,heap]; exact r.pool

theorem Ready.stay (r : Ready s a) : Moved s s a a 0 [] :=
  ⟨r,rfl,rfl,by decide,fun _ _ _ => rfl,Extends.refl,by simp,At_nil _ _⟩

theorem Moved.input {cs : Bytes} (move : Moved s t a b n xs) (r : Ready s a)
    (data : At s.mem i cs) (lo : 5001 ≤ i) (hi : i + cs.length ≤ 2600000) : At t.mem i cs := by
  have := r.tok
  exact At_frame data (fun j jl jh => move.frame j (by omega) (by omega))

theorem Extends.words (ext : Extends a b) (live : ∀ x ∈ xs, x.Valid a) :
    (∀ x ∈ xs, x.Valid b) ∧ xs.map (Raw.word b) = xs.map (Raw.word a) :=
  ⟨fun x hx => (ext.word (live x hx)).1, List.map_congr_left fun x hx => (ext.word (live x hx)).2⟩

theorem Moved.trans (l : Moved s t a b n xs) (r : Moved t u b d k ys)
    (start : 5001 ≤ s.regs R.tok) : Moved s u a d (n+k) (xs ++ ys) := by
  obtain ⟨valid,eq⟩ := Extends.words r.ext l.valid
  have tok := l.tok
  refine ⟨r.ready,by rw [r.pc,l.pc,Nat.add_assoc],
    by rw [r.tok,l.tok,List.length_append,Nat.add_assoc],
    by rw [List.length_append]; exact Nat.add_le_add l.size r.size,?_,Extends.trans (f := a) (g := b) (k := d) l.ext r.ext,
    List.forall_mem_append.mpr ⟨valid,r.valid⟩,?_⟩
  · intro i lo hi; rw [r.frame i lo (by omega),l.frame i lo hi]
  · rw [List.map_append,eq,At_append,List.length_map,← tok]
    exact ⟨At_frame l.out (fun i lo hi => r.frame i (by omega) (by rw [List.length_map] at hi; omega)),
      r.out⟩

/-- A malformed character or missing marker branches directly to the
real halt label, leaving the published length at zero. -/
def Failed (p : Cursor) (s : St) :=
  ∃ t, Run p s B.halt t ∧ t.mem 524286 ≠ 0 ∧ t.mem 524287 = 0

theorem Failed.before {p q} (bad : Failed q t) (first : Run p s q t) : Failed p s := by
  obtain ⟨u,last,status⟩ := bad; exact ⟨u,first.trans last,status⟩

theorem Success.not_failed {p} (ok : Success p s u) : ¬ Failed p s := by
  rintro ⟨t,path,status,_⟩; exact ok.reject path status

end FormLang.Stage2.LogicParserGuest
