import FormLang.Stage2.LogicRadixGuestContract

/-! Moving an interner across unrelated guest stores. In addition to ordinary
framing, `Tree.move` supports a changed table outside the selected key band
and changes to other roots and branches. -/
namespace FormLang.Stage2.LogicParserGuest.Radix

/-- An overapproximation of the branches of a subtree. The strict lower
bound excludes its parent's test even in the right subtree. -/
structure Inside (m owner : RAM) (h a n lo p : Nat) : Prop where
  start : 10000000 ≤ p
  bound : p + 4 ≤ h
  aligned : p % 4 = 0
  root : owner p = a
  low : lo < m p
  high : m p < lo + 2^n

section
variable {m owner f m' owner' g : RAM} {h a n lo p h' : Nat} {d : Bool}

theorem Branch.inside (b : Branch m owner h a n lo p) : Inside m owner h a (n+1) lo p := by
  have pos := Nat.two_pow_pos n
  exact ⟨b.start,b.bound,b.aligned,b.root,by rw [b.threshold]; omega,
    by rw [b.threshold,Nat.pow_succ]; omega⟩

theorem Inside.up (b : Inside m owner h a n (base n lo d) p) : Inside m owner h a (n+1) lo p := by
  have l := b.low
  have pos := Nat.two_pow_pos n
  have u := b.high
  refine ⟨b.start,b.bound,b.aligned,b.root,?_,?_⟩
  · unfold base at l; split at l <;> omega
  · rw [Nat.pow_succ]; unfold base at u; split at u <;> omega

theorem Tree.move (tr : Tree m owner h a f n lo p) (growth : h ≤ h')
    (same : ∀ b, Inside m owner h a n lo b → owner' b = owner b ∧
      ∀ j, b ≤ j → j < b+4 → m' j = m j)
    (table : ∀ k, band n lo k → g k = f k) : Tree m' owner' h' a g n lo p := by
  induction tr with
  | tip pos lt eq => exact .tip pos lt ((table _ ⟨Nat.le_refl _,Nat.lt_succ_self _⟩).trans eq)
  | skip sub empty ih =>
    refine .skip (ih (fun b bi => same b bi.up) (fun k bk => table k bk.up)) ?_
    exact fun k bk => (table k bk.up).trans (empty k bk)
  | @fork n lo p b _ ih =>
    obtain ⟨own,words⟩ := same p b.inside
    refine .fork ⟨b.start,Nat.le_trans b.bound growth,b.aligned,own.trans b.root,
      (words _ (by omega) (by omega)).trans b.threshold,
      (words _ (by omega) (by omega)).trans b.bit⟩ ?_
    intro d
    rw [words (link p d) (by unfold link; split <;> omega) (by unfold link; split <;> omega)]
    exact ih d (fun b bi => same b bi.up) (fun k bk => table k bk.up)

end

variable {addr : Names} {s t : St} {f : Table} {a k p : Nat}

theorem Root.move (r : Root addr s a) (pub : ∀ p, Public s p → Public t p)
    (priv : ∀ p, Private s p → Private t p) : Root addr t a := by
  cases r with
  | head => exact .head
  | unit => exact .unit
  | name live => exact .name live
  | formula row => exact .formula (pub _ row)
  | list row => exact .list (priv _ row)

theorem Item.move (it : Item s a k p) (pub : Public s p → Public t p)
    (priv : Private s p → Private t p)
    (same : ∀ i, p+524288 ≤ i → i < p+524291 → t.mem i = s.mem i) : Item t a k p := by
  have x := same (p+524288) (by omega) (by omega)
  have y := same (p+524289) (by omega) (by omega)
  have z := same (p+524290) (by omega) (by omega)
  refine ⟨by rw [x]; exact it.tag,y.trans it.left,by rw [z]; exact it.right,
    by rw [x,z]; exact it.key,?_⟩
  rw [x]
  have := it.arena
  by_cases eq : s.mem (p+524288) = 5
  · rw [ite_eq_left eq] at this ⊢; exact priv this
  · rw [ite_eq_right eq] at this ⊢; exact pub this

theorem Inv.frame (inv : Inv addr s f) (n : t.regs R.n = s.regs R.n)
    (idx : t.regs R.indices = s.regs R.indices) (out : t.regs R.out = s.regs R.out)
    (heap : t.regs R.heap = s.regs R.heap) (same : ∀ i, ¬ Local i → t.mem i = s.mem i) :
    Inv addr t f := by
  have first := same 5002 (by unfold Local; omega)
  have lists := same 5003 (by unfold Local; omega)
  have pub : Public t = Public s := by unfold Public; rw [first,out]
  have priv : Private t = Private s := by unfold Private; rw [lists]
  have move := inv.layout
  refine ⟨inv.names,⟨by rw [first]; exact move.first,by rw [out,first,n,idx]; exact move.count,
    by rw [n]; exact move.limit,by rw [lists]; exact move.lists,by rw [heap]; exact move.heap⟩,
    ?_,?_,?_,?_,?_⟩
  · rw [same _ (by unfold Local; omega),same 524287 (by unfold Local; omega)]
    exact inv.pending
  · intro i hi
    rw [same _ (by unfold Local; omega)]; exact inv.powers i hi
  · intro a k nz
    obtain ⟨root,it⟩ := inv.rows nz
    exact ⟨root.move (by rw [pub]; exact fun _ x => x) (by rw [priv]; exact fun _ x => x),
      it.move (by rw [pub]; exact id) (by rw [priv]; exact id)
        fun i lo _ => same _ (by unfold Local; omega)⟩
  · rw [pub,priv]; exact inv.full
  · obtain ⟨owner,all⟩ := inv.forest
    refine ⟨owner,fun a r => ?_⟩
    rw [heap,same _ (by unfold Local; omega)]
    rcases all a (r.move (by rw [pub]; exact fun _ x => x) (by rw [priv]; exact fun _ x => x))
      with empty | tree
    · exact .inl empty
    · exact .inr (tree.move (Nat.le_refl _) (fun b bi => ⟨rfl, fun j lo _ =>
        same j (by have := bi.start; unfold Local; omega)⟩) (fun _ _ => rfl))

theorem Inv.set (inv : Inv addr s f) (r : Fin 23) (v : Nat)
    (keep : r ≠ R.n ∧ r ≠ R.indices ∧ r ≠ R.out ∧ r ≠ R.heap) :
    Inv addr (setReg s r v) f :=
  inv.frame (ite_eq_right keep.1.symm) (ite_eq_right keep.2.1.symm)
    (ite_eq_right keep.2.2.1.symm) (ite_eq_right keep.2.2.2.symm) fun _ _ => rfl

theorem Inv.store (inv : Inv addr s f) (i v : Nat) (place : Local i) :
    Inv addr (store s i v) f := inv.frame rfl rfl rfl rfl fun j outside =>
  ite_eq_right (show j ≠ i from fun eq => outside (eq.symm ▸ place))

def TotalCut (addr : Names) : Prop := ∀ {s : St} {f : Table}, Inv addr s f →
  Root addr s (s.regs R.a) → s.regs R.tag ≤ 5 → s.regs R.b < 1943216 →
  (∃ t, Run B.intern s B.halt t ∧ t.mem 524286 ≠ 0 ∧ t.mem 524287 = 0) ∨
    ∃ t g, Run B.intern s B.result t ∧ Inv addr t g ∧ Returns s t f g

def InternCut (addr : Names) : Prop := ∀ {s u : St} {f : Table}, Inv addr s f →
  Root addr s (s.regs R.a) → s.regs R.tag ≤ 5 → s.regs R.b < 1943216 → Success B.intern s u →
    ∃ t g, Run B.intern s B.result t ∧ Success B.result t u ∧ Inv addr t g ∧ Returns s t f g

theorem TotalCut.success (cut : TotalCut addr) : InternCut addr := by
  intro s u f inv root tag b ok
  rcases cut inv root tag b with ⟨_,path,err,_⟩ | ⟨t,g,path,post⟩
  · exact False.elim (ok.reject path err)
  · exact ⟨t,g,path,ok.after path,post⟩

end FormLang.Stage2.LogicParserGuest.Radix
