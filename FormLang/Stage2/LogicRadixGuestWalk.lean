import FormLang.Stage2.LogicRadixGuestSearch

/-! Actual named guest paths through `descend`, `leaf`, `differ`, `lower`
and `same`. The second descent stops at `fork`, even when the pointer it
finds is a leaf. The first reaches `leaf` with bit zero. -/
namespace FormLang.Stage2.LogicParserGuest.Radix

structure Intact (s t : St) : Prop where
  regs : ∀ r, Kept r → t.regs r = s.regs r
  mem : t.mem = s.mem
  out : t.regs R.out = s.regs R.out
  n : t.regs R.n = s.regs R.n
  heap : t.regs R.heap = s.regs R.heap

variable {s t u : St} {m : RAM} {k y n lo i c limit j l : Nat}

theorem Intact.refl : Intact s s := ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl⟩

theorem Intact.trans (st : Intact s t) (tu : Intact t u) : Intact s u :=
  ⟨fun r h => (tu.regs r h).trans (st.regs r h),tu.mem.trans st.mem,tu.out.trans st.out,
    tu.n.trans st.n,tu.heap.trans st.heap⟩

theorem Intact.set (st : Intact s t) (r : Fin 23) (v : Nat)
    (scratch : r = R.q ∨ r = R.ch ∨ r = R.key ∨ r = R.name ∨ r = R.bit ∨ r = R.slot ∨ r = R.node) :
    Intact s (setReg t r v) := by
  have avoid : ∀ i, Kept i → i ≠ r := by
    intro i ok
    unfold Kept at ok
    rcases scratch with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all only [not_false_eq_true, Ne]
  refine st.trans ⟨fun i ok => ite_eq_right (avoid i ok),rfl,?_,?_,?_⟩ <;>
    rcases scratch with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def loadNode (s : St) := setReg s R.node (s.mem (s.regs R.slot))

private def turn (s : St) (d : Bool) :=
  let t := setReg (loadNode s) R.slot (s.mem (s.regs R.slot) + 2)
  if d then setReg t R.slot (s.mem (s.regs R.slot) + 3) else t

private theorem descend {d : Bool} (big : 10000000 ≤ s.mem (s.regs R.slot))
    (next : s.regs R.bit ≤ s.mem (s.mem (s.regs R.slot) + 1))
    (choice : side (s.regs R.key) (s.mem (s.mem (s.regs R.slot))) = d) :
    Run B.descend s B.descend (turn s d) := by
  cases d
  · exact .assign (.no (decide_eq_false (Nat.not_lt.mpr big))
      (.no (decide_eq_false (Nat.not_lt.mpr next)) (.assign (.yes
        (decide_eq_true (side_left.mp choice)) .refl))))
  · exact .assign (.no (decide_eq_false (Nat.not_lt.mpr big))
      (.no (decide_eq_false (Nat.not_lt.mpr next)) (.assign (.no
        (decide_eq_false (Nat.not_lt.mpr (side_right.mp choice))) (.assign (.jump .refl))))))

private theorem turn.ok (s : St) (d : Bool) :
    Intact s (turn s d) ∧ (turn s d).regs R.slot = link (s.mem (s.regs R.slot)) d ∧
    (turn s d).regs R.key = s.regs R.key ∧ (turn s d).regs R.bit = s.regs R.bit ∧
    (turn s d).regs R.name = s.regs R.name := by
  have first : Intact s (loadNode s) := Intact.refl.set _ _ (by decide)
  cases d
  · exact ⟨first.set _ _ (by decide),rfl,rfl,rfl,rfl⟩
  · exact ⟨(first.set R.slot _ (by decide)).set _ _ (by decide),rfl,rfl,rfl,rfl⟩

private theorem stop_run (hit : s.mem (s.regs R.slot) < 10000000 ∨
    s.mem (s.mem (s.regs R.slot)+1) < s.regs R.bit) :
    Run B.descend s (if s.regs R.bit = 0 then B.leaf else B.fork) (loadNode s) := by
  by_cases lt : s.mem (s.regs R.slot) < 10000000
  · split
    · exact .assign (.yes (decide_eq_true lt) .refl)
    · rename_i ne; exact .assign (.yes (decide_eq_true lt) (.yes (decide_eq_true ne) .refl))
  · have early := hit.resolve_left lt
    rw [ite_eq_right (show s.regs R.bit ≠ 0 by omega)]
    exact .assign (.no (decide_eq_false lt) (.yes (decide_eq_true early) .refl))

theorem Scan.run (walk : Scan m k limit j l) (ram : s.mem = m) (slot : s.regs R.slot = j)
    (input : s.regs R.key = k) (bit : s.regs R.bit = limit) :
    ∃ t, Run B.descend s (if limit = 0 then B.leaf else B.fork) t ∧ Intact s t ∧
      t.regs R.slot = l ∧ t.regs R.node = m l ∧ t.regs R.key = k ∧ t.regs R.bit = limit ∧
      t.regs R.name = s.regs R.name := by
  induction walk generalizing s with
  | stop hit =>
    refine ⟨loadNode s,?_,Intact.refl.set _ _ (by decide),slot,?_,input,bit,rfl⟩
    · rw [← bit]; apply stop_run; rw [ram,slot,bit]; exact hit
    · change s.mem (s.regs R.slot) = _; rw [ram,slot]
  | @step j l p d loc big next choice _ ih =>
    obtain ⟨intact,linkEq,keyEq,bitEq,nameEq⟩ := turn.ok s d
    have head : Run B.descend s B.descend (turn s d) := by
      apply descend <;> rw [ram,slot,loc]
      · exact big
      · rwa [bit]
      · rwa [input]
    rw [ram,slot,loc] at linkEq
    obtain ⟨t,path,post,toSlot,node,k',b',c'⟩ := ih (intact.mem.trans ram) linkEq
      (keyEq.trans input) (bitEq.trans bit)
    exact ⟨t,head.trans path,intact.trans post,toSlot,node,k',b',c'.trans nameEq⟩

private abbrev mid (s : St) := s.regs R.q + s.mem (s.regs R.bit)
private abbrev test (s : St) := setReg s R.name (mid s)
private def advance (s : St) (d : Bool) := if d then setReg (test s) R.q (mid s) else test s

private theorem different (ne : side (s.regs R.key) (mid s) ≠ side (s.regs R.ch) (mid s)) :
    Run B.differ s B.find (test s) := by
  cases kd : side (s.regs R.key) (mid s) <;> cases yd : side (s.regs R.ch) (mid s)
  · exact (ne (kd.trans yd.symm)).elim
  · exact .assign (.yes (decide_eq_true (side_left.mp kd))
      (.yes (decide_eq_true (side_right.mp yd)) .refl))
  · exact .assign (.no (decide_eq_false (Nat.not_lt.mpr (side_right.mp kd)))
      (.yes (decide_eq_true (side_left.mp yd)) .refl))
  · exact (ne (kd.trans yd.symm)).elim

private theorem equal {d : Bool} (kd : side (s.regs R.key) (mid s) = d)
    (yd : side (s.regs R.ch) (mid s) = d) : Run B.differ s B.same (advance s d) := by
  cases d
  · exact .assign (.yes (decide_eq_true (side_left.mp kd))
      (.no (decide_eq_false (Nat.not_le.mpr (side_left.mp yd))) (.label .refl)))
  · exact .assign (.no (decide_eq_false (Nat.not_lt.mpr (side_right.mp kd)))
      (.no (decide_eq_false (Nat.not_lt.mpr (side_right.mp yd))) (.assign (.jump .refl))))

private theorem advance.ok (s : St) (d : Bool) :
    Intact s (advance s d) ∧ (advance s d).regs R.bit = s.regs R.bit ∧
    (advance s d).regs R.key = s.regs R.key ∧ (advance s d).regs R.ch = s.regs R.ch ∧
    (advance s d).regs R.q = if d then mid s else s.regs R.q := by
  have first : Intact s (test s) := Intact.refl.set _ _ (by decide)
  cases d
  · exact ⟨first,rfl,rfl,rfl,rfl⟩
  · exact ⟨first.set _ _ (by decide),rfl,rfl,rfl,rfl⟩

private theorem mid_eq (pw : Powers s.mem) (cap : n+1 ≤ 24)
    (bit : s.regs R.bit = 5010+(n+1)-1) (q : s.regs R.q = lo) : mid s = lo+2^n := by
  unfold mid; rw [q,bit,show 5010+(n+1)-1 = 5010+n by omega,pw _ cap]

theorem Diff.run (diff : Diff k y n lo i c) (pw : Powers s.mem) (cap : n ≤ 24)
    (input : s.regs R.key = k) (old : s.regs R.ch = y)
    (bit : s.regs R.bit = 5010+n-1) (q : s.regs R.q = lo) :
    ∃ t, Run B.differ s B.find t ∧ Intact s t ∧ t.regs R.key = k ∧
      t.regs R.bit = 5010+i ∧ t.regs R.name = c := by
  induction diff generalizing s with
  | @split n lo ne =>
    have name := mid_eq pw cap bit q
    refine ⟨test s,different ?_,Intact.refl.set _ _ (by decide),input,?_,name⟩
    · rwa [input,old,name]
    · change s.regs R.bit = _; omega
  | @same n lo d i c kd yd diff ih =>
    have name := mid_eq pw cap bit q
    have path : Run B.differ s B.same (advance s d) :=
      equal (by rwa [input,name]) (by rwa [old,name])
    obtain ⟨pre,bitEq,keyEq,chEq,qEq⟩ := advance.ok s d
    have lt := diff.lt
    have more : (advance s d).regs R.bit ≠ 5010 := by omega
    let x := setReg (advance s d) R.bit ((advance s d).regs R.bit - 1)
    have next : Run B.same (advance s d) B.differ x :=
      .no (decide_eq_false more) (.assign (.jump .refl))
    have keep : Intact s x := pre.set _ _ (by decide)
    have qi : x.regs R.q = base n lo d := by
      change (advance s d).regs R.q = _; rw [qEq,q,name]; rfl
    have bi : x.regs R.bit = 5010+n-1 := by change (advance s d).regs R.bit - 1 = _; omega
    obtain ⟨t,tail,post,res⟩ := ih (s := x) (by rwa [keep.mem]) (by omega)
      (keyEq.trans input) (chEq.trans old) bi qi
    exact ⟨t,path.trans (next.trans tail),keep.trans post,res⟩

end FormLang.Stage2.LogicParserGuest.Radix
