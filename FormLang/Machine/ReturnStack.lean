import FormLang.Machine.Observable
import FormLang.Machine.Edges
import FormLang.Machine.ProcRAM

namespace FormLang.Machine.ReturnStack
open Proc Observable

theorem frameGap (p d e u v : Word) (lo : 8 ≤ d) (hi : d ≤ 4611686018427387904)
    (he : e ≤ 8) (hu : u < 8) (hv : v < 8) : p-d+u ≠ p+e+v := by
  change 8 ≤ d.toNat at lo
  change d.toNat ≤ 4611686018427387904 at hi
  change e.toNat ≤ 8 at he
  change u.toNat < 8 at hu
  change v.toNat < 8 at hv
  intro eq
  have hn := congrArg UInt64.toNat eq
  simp only [UInt64.toNat_add, UInt64.toNat_sub] at hn
  omega

private theorem away (m : RAM) (p d e x : Word) (hd : 8 ≤ d) (h : d ≤ 48)
    (he : e ≤ 8) : readLE (writeLE m (p-d) x 8) (p+e) 8 = readLE m (p+e) 8 := by
  apply read_write_away
  intro i hi j hj
  apply frameGap _ _ _ _ _ hd (UInt64.le_trans h (by decide)) he <;> rw [UInt64.lt_iff_toNat_lt] <;>
    simp [UInt64.toNat_ofNat] <;> omega

theorem saves (r : Regs) (f : Frame) (i : Nat) (rs : List Reg)
    (h : i + rs.length ≤ 6) (e : Word) (he : e ≤ 8) :
    (saveArgs r f i rs).bp = f.bp ∧
    readLE (saveArgs r f i rs).mem (f.bp+e) 8 = readLE f.mem (f.bp+e) 8 := by
  induction rs generalizing f i with
  | nil => exact ⟨rfl,rfl⟩
  | cons a rs ih =>
    simp only [List.length_cons] at h
    obtain ⟨b,m⟩ := ih (f.write i (r a)) (i+1) (by omega)
    refine ⟨b,m.trans (away f.mem f.bp (8 * UInt64.ofNat (i+1)) e (r a) ?_ ?_ he)⟩
    all_goals rw [UInt64.le_iff_toNat_le]; simp [UInt64.toNat_mul, UInt64.toNat_ofNat]; omega

def Saved (f g : Frame) (pc : Nat) : Prop :=
  g.bp+8+8 = f.sp ∧ readLE g.mem g.bp 8 = f.bp ∧
  readLE g.mem (g.bp+8) 8 = UInt64.ofNat pc

theorem setup {f : Frame} {pc q next k : Nat} {vs : List Val} {r t : Regs} {x y : Out}
    (c : (Stmt.call q vs).eval pc f r = some x)
    (a : (Stmt.enter vs.length k).eval next x.frame t = some y) : Saved f y.frame pc := by
  simp only [Stmt.eval, Option.some.injEq] at c a
  subst x y
  let z := f.push (UInt64.ofNat pc)
  let g : Frame := ⟨writeLE z.mem (z.sp-8) z.bp 8,z.sp-8,z.sp-8-frameSize k⟩
  have l : 0 + (args.take vs.length).length ≤ 6 := by simp [args]; omega
  obtain ⟨b,m⟩ := saves t g 0 _ l 8 (by decide)
  have n := (saves t g 0 _ l 0 (by decide)).2
  rw [UInt64.add_zero] at n
  change Saved f (saveArgs t g 0 (args.take vs.length)) pc
  unfold Saved
  rw [b,m,n]
  have u : g.bp+8 = z.sp := UInt64.sub_add_cancel _ _
  rw [u]
  have w := away z.mem z.sp 8 0 z.bp (by decide) (by decide) (by decide)
  rw [UInt64.add_zero] at w
  exact ⟨(push_pop f _).2, read_write_q z.mem _ z.bp, w.trans (push_pop f _).1⟩

/-- Local boundary obligation across arbitrary code, including nested calls.
No guarantee here that stores respect it, that execution terminates, or that
other caller memory survives. SP may change freely before leave. -/
def Preserves (g h : Frame) : Prop :=
  h.bp = g.bp ∧ ∀ e : Word, e = 0 ∨ e = 8 →
    ∀ i < 8, h.mem (g.bp+e+UInt64.ofNat i) = g.mem (g.bp+e+UInt64.ofNat i)

private theorem same (m n : RAM) (p : Word) (k : Nat)
    (h : ∀ i < k, m (p+UInt64.ofNat i) = n (p+UInt64.ofNat i)) :
    readLE m p k = readLE n p k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    have a : m p = n p := by simpa using h 0 (by omega)
    rw [readLE, readLE, a, ih]
    intro i hi
    rw [UInt64.add_assoc, UInt64.add_comm 1]
    simpa only [UInt64.ofNat_add, UInt64.ofNat_one] using h (i+1) (by omega)

theorem restore {f g h : Frame} {pc fall : Nat} {v : Val} {r : Regs} {o : Out}
    (s : Saved f g pc) (p : Preserves g h) (bound : pc < 2^64)
    (l : (Stmt.leave v).eval fall h r = some o) :
    o.pc = pc ∧ o.frame.bp = f.bp ∧ o.frame.sp = f.sp ∧
    o.outputs = [(.ax,v.get h)] := by
  simp only [Stmt.eval, Option.some.injEq] at l
  subst o
  have b := same _ _ _ _ (p.2 0 (.inl rfl))
  rw [UInt64.add_zero] at b
  have a := same _ _ _ _ (p.2 8 (.inr rfl))
  simp only [p.1,a,b,s.1,s.2.1,s.2.2,and_self]
  exact ⟨show pc % 2^64 = pc from Nat.mod_eq_of_lt bound,trivial⟩

private theorem supplied (rs : List Reg) (ws : List Word) (r : Reg)
    (m : r ∈ rs.take ws.length) : ∃ w, (rs.zip ws).lookup r = some w := by
  induction rs generalizing ws with
  | nil => simp at m
  | cons a rs ih =>
    cases ws with
    | nil => simp at m
    | cons w ws =>
      by_cases e : r = a
      · subst r; simp
      · simpa [List.lookup,beq_eq_false_iff_ne.mpr e] using ih ws (by simpa [e] using m)

/-- Ordinary matching entry only. Edge acceptance alone also permits raw targets.
The continuation must fit a word since the operational push truncates. -/
theorem resume {ss raw} {s t : Site} {q k fall : Nat} {vs : List Val}
    {f h : Frame} {r u : Regs} {x y o : Out} {v : Val}
    (ok : Edges.accept ss raw = true) (mem : s ∈ ss) (sc : s.stmt = .call q vs)
    (bound : s.fall < 2^64) (c : s.stmt.eval s.fall f r = some x)
    (target : t.pc = q) (te : t.stmt = .enter vs.length k)
    (a : Observable.eval t x = some y) (p : Preserves y.frame h)
    (l : (Stmt.leave v).eval fall h u = some o) :
    vs.length ≤ 6 ∧ Step t x y ∧ o.pc = s.fall ∧ o.frame.bp = f.bp ∧
    o.frame.sp = f.sp ∧ Edges.Within ss s.owner o.pc true ∧
    ∃ z ∈ ss, z.owner = s.owner ∧ z.pc = o.pc ∧ Visible z o ∧
      ∀ i, z.stmt = .capture i → Step z o ⟨z.fall,o.frame.write i (v.get h),[]⟩ := by
  have post := Edges.closed ok mem c
  rw [sc] at c
  simp only [Edges.Post,sc] at post
  have vis : Visible t x := by
    intro d m
    simp only [needs,te] at m
    simp only [Stmt.eval, Option.some.injEq] at c
    subst x
    exact supplied args (vs.map (Val.get f)) d (by simpa using m)
  refine ⟨post.2.1,⟨post.1.trans target.symm,vis,a⟩,?_⟩
  unfold Observable.eval at a
  rw [te] at a
  obtain ⟨pc,b,sp,out⟩ := restore (setup c a) p bound l
  have within := post.2.2.2
  rw [← pc] at within
  refine ⟨pc,b,sp,within,?_⟩
  obtain ⟨z,m,w,d,no,_⟩ := within
  have vz : Visible z o := by
    intro j hj
    cases e : z.stmt <;> simp [needs,e] at hj
    · exact False.elim (no _ _ e)
    · subst j; simp [out]
  refine ⟨z,m,w,d,vz,fun i e => ⟨d.symm,vz,?_⟩⟩
  simp [Observable.eval,e,Stmt.eval,regs,out]

end FormLang.Machine.ReturnStack
