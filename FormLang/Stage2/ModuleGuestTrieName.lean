import FormLang.Stage2.ModuleGuestTrieWalk

/-!
`readName` on the source slice justifies the leading spaces, nonempty
identifier walk and trailing spaces. Both punctuation bytes stop the
identifier before the exclusive line bound. The last step here reaches
`punctuation`, leaving the declaration/dependency dispatch to the caller.
-/
namespace FormLang.Stage2.ModuleGuest.Trie
open ProofJobs ProofSource SelfHost SelfHost.Stage1
open ImportsGuest.Trie (Dict)

variable {s : St} {xs lead gap n rest : Cells} {punct : Nat} {d : Dict}

private theorem parts (ok : readName xs punct = some (n,rest)) :
    n ≠ [] ∧ n.all identChar = true ∧ ∃ lead gap, lead.all space = true ∧ gap.all space = true ∧
      xs = lead ++ (n ++ (gap ++ punct :: rest)) := by
  unfold readName at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i c tail found
  split at ok <;> try contradiction
  rename_i good
  obtain ⟨ne,rfl⟩ := good
  cases ok
  refine ⟨ne,List.all_takeWhile,xs.takeWhile space,((strip xs).dropWhile identChar).takeWhile space,
    List.all_takeWhile,List.all_takeWhile,?_⟩
  rw [←found]
  simp only [strip,List.takeWhile_append_dropWhile]

private def testSpace (before : Bool) := if before then B.name_space else B.separator
private def nonSpace (before : Bool) := if before then B.read_name else B.punctuation
private def shift (s : St) (n : Nat) := setReg s R.p (s.regs R.p + n)

private theorem skipSpaces (before : Bool) (spaces : xs.all space = true)
    (data : At s.mem (s.regs R.p) xs) (stop : s.regs R.p + xs.length < s.regs R.stop)
    (next : 32 < s.mem (s.regs R.p + xs.length)) :
    Run (testSpace before) s (nonSpace before) (shift s xs.length) := by
  induction xs generalizing s with
  | nil =>
    have zero : shift s 0 = s := by
      refine NamedScalar.State.ext ?_ rfl
      funext i
      by_cases eq : i = R.p
      · subst i; rfl
      · exact ite_eq_right eq
    rw [List.length_nil,zero]
    cases before <;> exact .no (decide_eq_false (Nat.not_le_of_gt stop)) (.yes (decide_eq_true next) .refl)
  | cons c cs ih =>
    obtain ⟨hd,tl⟩ := At_cons.mp data
    obtain ⟨ok,good⟩ := Bool.and_eq_true_iff.mp spaces
    have small : ¬ s.mem (s.regs R.p) > 32 := by rw [hd]; exact Nat.not_lt.mpr (of_decide_eq_true ok)
    rw [List.length_cons] at stop next ⊢
    have step : Run (testSpace before) s (testSpace before) (shift s 1) := by
      have below : ¬ s.regs R.p ≥ s.regs R.stop := by omega
      cases before <;> exact .no (decide_eq_false below) (.no (decide_eq_false small) (.assign (.jump .refl)))
    have eq : s.regs R.p + (cs.length + 1) = s.regs R.p + 1 + cs.length := by omega
    have join : shift (shift s 1) cs.length = shift s (cs.length + 1) := by
      refine NamedScalar.State.ext ?_ rfl
      funext i
      by_cases e : i = R.p
      · subst i; exact eq.symm
      · simp only [shift,setReg,ite_eq_right e]
    rw [eq] at stop next
    rw [←join]
    exact step.trans (ih (s := shift s 1) good tl stop next)

private def enter (s : St) (k : Nat) :=
  setReg (setReg (shift s k) R.start (s.regs R.p + k)) R.link 5000

private theorem spell (heap : Heap d (s.regs R.heap) s.mem)
    (room : d n ≠ 0 ∨ s.regs R.heap + 6*n.length ≤ 8500000) (lo : 8500000 ≤ s.regs R.p)
    (ne : n ≠ []) (ok : n.all identChar = true) (spaces : lead.all space = true)
    (init : At s.mem (s.regs R.p) lead) (name : At s.mem (s.regs R.p + lead.length) n)
    (stop : s.regs R.p + lead.length + n.length ≤ s.regs R.stop) :
    ∃ e t, Run B.name_space s B.identifier t ∧ Walk d e (enter s lead.length) t n n.length := by
  cases n with
  | nil => contradiction
  | cons c cs =>
    have big : 32 < s.mem (s.regs R.p + lead.length) := by
      rw [(At_cons.mp name).1]
      have good := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
      omega
    have before : s.regs R.p + lead.length < s.regs R.stop := by rw [List.length_cons] at stop; omega
    have start : Run B.name_space s B.identifier (enter s lead.length) :=
      (skipSpaces true spaces init before big).trans (.assign (.assign (.label .refl)))
    obtain ⟨e,t,run,w⟩ := letters (s := enter s lead.length) (x := []) (c := c) (cs := cs)
      heap (.inl rfl) rfl (Nat.le_trans lo (Nat.le_add_right _ _)) room stop name ok
    exact ⟨e,t,start.trans run,w⟩

private def stopped (s : St) := setReg (setReg s R.ch (s.mem (s.regs R.p))) R.link (s.regs R.p)

private theorem stopName (below : s.regs R.p < s.regs R.stop) (ne : s.regs R.p ≠ s.regs R.start)
    (ch : s.mem (s.regs R.p) ≤ 32 ∨ s.mem (s.regs R.p) = 58 ∨ s.mem (s.regs R.p) = 59) :
    Run B.identifier s B.separator (stopped s) := by
  let b := s.mem (s.regs R.p)
  have done : Run B.name_done (setReg s R.ch b) B.separator (stopped s) :=
    .no (decide_eq_false ne) (.assign (.label .refl))
  refine .no (decide_eq_false (Nat.ne_of_lt below)) (.assign (.no (decide_eq_false
    (show b ≠ 95 by omega)) ?_))
  by_cases low : b < 48
  · exact .yes (decide_eq_true low) done
  exact .no (decide_eq_false low) (.no (decide_eq_false (show ¬ b ≤ 57 by omega))
    (.yes (decide_eq_true (show b < 65 by omega)) done))

private theorem finish (kind : punct = 58 ∨ punct = 59) (ok : gap.all space = true)
    (data : At s.mem (s.regs R.p) (gap ++ punct :: rest)) (ne : s.regs R.p ≠ s.regs R.start)
    (stop : s.regs R.p + gap.length < s.regs R.stop) :
    Run B.identifier s B.punctuation (shift (stopped s) gap.length) := by
  obtain ⟨spaces,tail⟩ := At_append.mp data
  have big : 32 < s.mem (s.regs R.p + gap.length) := by rw [(At_cons.mp tail).1]; omega
  refine Run.trans (stopName (by omega) ne ?_) (skipSpaces false ok spaces stop big)
  cases gap with
  | nil => rw [(At_cons.mp data).1]; exact .inr kind
  | cons c cs => rw [(At_cons.mp spaces).1]; exact .inl (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1)

structure Scan (d e : Dict) (s t : St) (n rest : Cells) (punct : Nat) : Prop where
  run : Run B.name_space s B.punctuation t
  heap : Heap e (t.regs R.heap) t.mem
  growth : Growth d e s.mem t.mem
  bound : t.regs R.heap ≤ s.regs R.heap + 6*n.length
  hit : d n ≠ 0 → t.mem = s.mem ∧ t.regs R.heap = s.regs R.heap
  regs : ∀ r, r ≠ R.p → r ≠ R.ch → r ≠ R.node → r ≠ R.link → r ≠ R.start → r ≠ R.heap →
    t.regs r = s.regs r
  present : e n ≠ 0
  node : t.regs R.node = e n
  char : t.mem (t.regs R.p) = punct
  pos : s.regs R.p ≤ t.regs R.start
  name : At t.mem (t.regs R.start) n
  link : t.regs R.link = t.regs R.start + n.length
  gap : t.regs R.link ≤ t.regs R.p
  body : At t.mem (t.regs R.p + 1) rest
  stop : t.regs R.p + 1 + rest.length = s.regs R.stop

/-- The scanner either has room for the whole name or looks up an
already interned name. It does not require any other input validity. -/
theorem scan (heap : Heap d (s.regs R.heap) s.mem)
    (room : d n ≠ 0 ∨ s.regs R.heap + 6*n.length ≤ 8500000)
    (kind : punct = 58 ∨ punct = 59) (parsed : readName xs punct = some (n,rest))
    (lo : 8500000 ≤ s.regs R.p) (stop : s.regs R.p + xs.length = s.regs R.stop)
    (data : At s.mem (s.regs R.p) xs) : ∃ e t, Scan d e s t n rest punct := by
  obtain ⟨ne,good,lead,gap,spaces,blank,rfl⟩ := parts parsed
  obtain ⟨initial,tail⟩ := At_append.mp data
  obtain ⟨name,remain⟩ := At_append.mp tail
  simp only [List.length_append,List.length_cons] at stop
  obtain ⟨e,t,path,w⟩ := spell heap room lo ne good spaces initial name (by omega)
  have p : t.regs R.p = s.regs R.p + lead.length + n.length := w.p
  have start : t.regs R.start = s.regs R.p + lead.length :=
    w.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have limit : t.regs R.stop = s.regs R.stop :=
    w.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have growth : Growth d e s.mem t.mem := w.growth
  have input : At t.mem (t.regs R.p) (gap ++ punct :: rest) := by
    rw [p]
    exact At_frame remain fun i l _ => growth.frame i (by omega) (.inr (by omega))
  have pos := List.length_pos_iff.mpr ne
  have last := finish kind blank input (by omega) (by omega)
  obtain ⟨byte,body⟩ := At_cons.mp (At_append.mp input).2
  refine ⟨e,_,path.trans last,w.heap,growth,w.bound,w.hit,?_,w.present,w.node,byte,?_,?_,?_,
    Nat.le_add_right _ _,body,?_⟩
  · intro r q ch node link st h
    have same := w.regs r q ch node link h
    simp only [shift,stopped,enter,setReg,ite_eq_right q,ite_eq_right ch,ite_eq_right link,
      ite_eq_right st] at same ⊢
    exact same
  · change s.regs R.p ≤ t.regs R.start; omega
  · change At t.mem (t.regs R.start) n
    rw [start]
    exact At_frame name fun i l _ => growth.frame i (by omega) (.inr (by omega))
  · change t.regs R.p = t.regs R.start + n.length; omega
  · change t.regs R.p + gap.length + 1 + rest.length = s.regs R.stop; omega

end FormLang.Stage2.ModuleGuest.Trie
