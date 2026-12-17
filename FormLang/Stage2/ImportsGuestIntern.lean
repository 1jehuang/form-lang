import FormLang.Stage2.ImportsGuestSibling

/-! One spelling, two stopping conventions. Snapshot stems end at a zero
byte. A reference ends at the exclusive `stop` from the line scanner,
without reading a byte there. Both paths use the actual shared trie. -/
namespace FormLang.Stage2.ImportsGuest.Trie
open ProofJobs ProofImports SelfHost SelfHost.Stage1

private def Legal (s : St) (c : Nat) : Prop :=
  s.regs R.mode = 0 ∨ c = 95 ∨ 97 ≤ c ∧ c ≤ 122 ∨ 65 ≤ c ∧ c ≤ 90 ∨
    s.regs R.p ≠ s.regs R.start ∧ 48 ≤ c ∧ c ≤ 57

variable {s : St} {d : Dict} {x name : Cells} {c : Nat}

private theorem test (limit : s.regs R.p < s.regs R.limit) (stop : s.regs R.p < s.regs R.stop)
    (read : s.mem (s.regs R.p) = c) (byte : 1 ≤ c ∧ c ≤ 255) (legal : Legal s c) :
    Run B.letter s B.accepted (setReg s R.ch c) := by
  subst c
  let ch := s.mem (s.regs R.p)
  change 1 ≤ ch ∧ ch ≤ 255 at byte
  unfold Legal at legal
  change s.regs R.mode = 0 ∨ ch = 95 ∨ 97 ≤ ch ∧ ch ≤ 122 ∨ 65 ≤ ch ∧ ch ≤ 90 ∨
    s.regs R.p ≠ s.regs R.start ∧ 48 ≤ ch ∧ ch ≤ 57 at legal
  refine Run.no (decide_eq_false (Nat.not_le_of_gt limit))
    (Run.no (decide_eq_false (Nat.ne_of_lt stop)) (Run.assign ?_))
  refine Run.no (decide_eq_false (show ch ≠ 0 by omega))
    (Run.no (decide_eq_false (Nat.not_lt_of_ge byte.2)) ?_)
  by_cases root : s.regs R.mode = 0
  · exact Run.yes (l := .accepted) (decide_eq_true root) Run.refl
  refine Run.no (decide_eq_false root) ?_
  by_cases under : ch = 95
  · exact Run.yes (l := .accepted) (decide_eq_true under) Run.refl
  refine Run.no (decide_eq_false under) (Run.no (decide_eq_false (show ¬ch > 122 by omega)) ?_)
  by_cases lower : ch ≥ 97
  · exact Run.yes (l := .accepted) (decide_eq_true lower) Run.refl
  refine Run.no (decide_eq_false lower) (Run.no (decide_eq_false (show ¬ch > 90 by omega)) ?_)
  by_cases upper : ch ≥ 65
  · exact Run.yes (l := .accepted) (decide_eq_true upper) Run.refl
  refine Run.no (decide_eq_false upper) (Run.no (decide_eq_false (show s.regs R.p ≠ s.regs R.start by omega)) ?_)
  exact Run.no (decide_eq_false (show ¬ch > 57 by omega))
    (Run.no (decide_eq_false (show ¬ch < 48 by omega)) (Run.label Run.refl))

private theorem single (inv : Inv d (s.regs R.heap) s.mem) (live : Parent d x)
    (link : s.regs R.link = first d x) (limit : s.regs R.p < s.regs R.limit)
    (stop : s.regs R.p < s.regs R.stop) (read : s.mem (s.regs R.p) = c)
    (byte : 1 ≤ c ∧ c ≤ 255) (legal : Legal s c) :
    ∃ e t, Run B.letter s B.letter t ∧ Advance d e s t 1 ∧ Located e t (x ++ [c]) := by
  have step := test limit stop read byte legal
  obtain ⟨e,t,hit,grow,found⟩ := accepted (s := setReg s R.ch c) inv live link
  have idle : Advance d d s (setReg s R.ch c) 0 :=
    .stationary ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl rfl
  exact ⟨e,t,step.trans hit,idle.trans grow,found⟩

private theorem letters {cs : Cells} (inv : Inv d (s.regs R.heap) s.mem) (live : Parent d x)
    (link : s.regs R.link = first d x) (range : 2700000 ≤ s.regs R.start ∧ s.regs R.start ≤ s.regs R.p)
    (limit : s.regs R.limit = 4797152) (room : s.regs R.p + (c :: cs).length ≤ s.regs R.limit)
    (stop : s.regs R.p + (c :: cs).length ≤ s.regs R.stop) (input : At s.mem (s.regs R.p) (c :: cs))
    (bytes : Bytes (c :: cs)) (head : Legal s c)
    (tail : s.regs R.mode = 0 ∨ cs.all ProofSource.identChar = true) :
    ∃ e t, Run B.letter s B.letter t ∧ Advance d e s t (c :: cs).length ∧ Located e t (x ++ c :: cs) := by
  induction cs generalizing c s d x with
  | nil =>
    rw [List.length_cons] at room stop
    exact single inv live link (by omega) (by omega) (At_cons.mp input).1 (bytes _ (.head _)) head
  | cons b bs ih =>
    rw [List.length_cons] at room stop
    obtain ⟨read,rest⟩ := At_cons.mp input
    obtain ⟨e,t,step,grow,next⟩ := single inv live link (by omega) (by omega) read (bytes _ (.head _)) head
    have p := grow.p
    have start := grow.start
    have valid : Legal t b ∧ (t.regs R.mode = 0 ∨ bs.all ProofSource.identChar = true) := by
      rcases tail with root | id
      · exact ⟨.inl (grow.mode.trans root),.inl (grow.mode.trans root)⟩
      · simp only [List.all_cons,Bool.and_eq_true,ProofSource.identChar,decide_eq_true_eq] at id
        exact ⟨by unfold Legal; omega,.inr id.2⟩
    have data : At t.mem (t.regs R.p) (b :: bs) := by
      rw [p]
      exact At_frame rest fun i lo hi => grow.same i (by omega) (by omega)
    have down : t.regs R.link = first e (x ++ [c]) := by
      rw [first,ite_eq_right (by simp)]; exact next.link
    obtain ⟨f,u,run,more,done⟩ := ih next.inv (.inr next.present) down (by omega)
      (grow.limit.trans limit) (by rw [grow.limit]; omega) (by rw [grow.stop]; omega) data
      (List.forall_mem_cons.mp bytes).2 valid.1 valid.2
    rw [List.append_assoc,List.singleton_append] at done
    exact ⟨f,u,step.trans run,by rw [List.length_cons,Nat.add_comm]; exact grow.trans more,done⟩

/-- The shared `intern` loop has read the entire nonempty spelling and
located its node. In root mode only byte bounds, not an identifier, are required. -/
theorem intern (inv : Inv d (s.regs R.heap) s.mem) (start : s.regs R.start = s.regs R.p)
    (range : 2700000 ≤ s.regs R.p) (limit : s.regs R.limit = 4797152)
    (room : s.regs R.p + name.length < s.regs R.limit)
    (stop : s.regs R.p + name.length ≤ s.regs R.stop) (input : At s.mem (s.regs R.p) name)
    (bytes : Bytes name) (ne : name ≠ []) (ok : s.regs R.mode = 0 ∨ identifier name = true) :
    ∃ e t, Run B.intern s B.letter t ∧ Advance d e s t name.length ∧ Located e t name := by
  cases name with
  | nil => contradiction
  | cons c cs =>
    let u := setReg s R.link 5000
    have enter : Run B.intern s B.letter u := Run.assign (Run.label Run.refl)
    have idle : Advance d d s u 0 := .stationary ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl rfl
    have valid : Legal u c ∧ (u.regs R.mode = 0 ∨ cs.all ProofSource.identChar = true) := by
      rcases ok with root | id
      · exact ⟨.inl root,.inl root⟩
      · simp only [identifier,Bool.and_eq_true,decide_eq_true_eq] at id
        exact ⟨by unfold Legal; omega,.inr id.2⟩
    obtain ⟨e,t,run,grow,found⟩ := letters (s := u) (x := []) inv (.inl rfl) rfl
      (show 2700000 ≤ s.regs R.start ∧ s.regs R.start ≤ s.regs R.p by omega) limit
      (Nat.le_of_lt room) stop input bytes valid.1 valid.2
    exact ⟨e,t,enter.trans run,by simpa only [Nat.zero_add] using idle.trans grow,found⟩

theorem end_ref (below : s.regs R.p < s.regs R.limit) (stop : s.regs R.p = s.regs R.stop) :
    Run B.letter s B.lookup s :=
  Run.no (decide_eq_false (Nat.not_le_of_gt below)) (Run.yes (l := .lookup) (decide_eq_true stop) Run.refl)

theorem end_stem (below : s.regs R.p < s.regs R.limit) (stop : s.regs R.stop = s.regs R.limit)
    (zero : s.mem (s.regs R.p) = 0) : Run B.letter s B.indexed_name (setReg s R.ch 0) := by
  refine Run.no (decide_eq_false (Nat.not_le_of_gt below))
    (Run.no (decide_eq_false (show s.regs R.p ≠ s.regs R.stop by omega)) (Run.assign ?_))
  change Run _ (setReg s R.ch (s.mem (s.regs R.p))) _ _
  rw [zero]
  exact Run.yes (l := .indexed_name) rfl Run.refl

end FormLang.Stage2.ImportsGuest.Trie
