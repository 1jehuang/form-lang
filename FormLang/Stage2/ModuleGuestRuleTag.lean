import FormLang.Stage2.ModuleGuestRuleSpaces
import FormLang.Stage2.ModuleGuestRootKeyword

/-! `marker` records the position of `by`, skips the separator, and calls
the shared keyword scanner. On a miss it is the saved split, not the end
of the scanned word, that becomes the next search cursor. -/
namespace FormLang.Stage2.ModuleGuest.Rules
open ProofJobs ProofSource SelfHost SelfHost.Stage1

variable {s t u : St} {xs w : Cells} {pos n : Nat} {pc first : Cursor}
  {result : Option (Nat × Cells)}

def dest : Option (Nat × Cells) → Cursor
  | none => B.by
  | some (k,_) => if k = 3 then B.term else if k = 5 then B.affine else B.logic

def Post (pos : Nat) (t : St) : Option (Nat × Cells) → Prop
  | none => t.regs R.p = pos
  | some (_,args) => t.regs R.split = pos ∧ t.regs R.split ≤ t.regs R.p ∧
    At t.mem (t.regs R.p) args ∧ t.regs R.p + args.length = t.regs R.stop

structure Probe (pc : Cursor) (s t : St) (pos : Nat) (result : Option (Nat × Cells)) : Prop where
  run : Run pc s (dest result) t
  frame : Frame s t
  post : Post pos t result

theorem Probe.prepend (out : Probe pc t u pos result) (run : Run first s pc t)
    (frame : Frame s t) : Probe first s u pos result :=
  ⟨run.trans out.run,frame.trans out.frame,out.post⟩

private theorem token_bound (w : Cells) : (token w).length ≤ w.length := by
  have h : token w ++ w.dropWhile (!space ·) = w := List.takeWhile_append_dropWhile
  have := congrArg List.length h
  rw [List.length_append] at this; omega

private theorem hit (key : Root.RuleKey w s t) (start : s.regs R.split ≤ s.regs R.p)
    (data : At s.mem (s.regs R.p) w) (stop : s.regs R.p + w.length = s.regs R.stop)
    (ptr : t.regs R.p = s.regs R.p + n) (len : n ≤ w.length) (k : Nat) :
    Post (s.regs R.split) t (some (k,w.drop n)) := by
  have sep := key.regs R.split (by decide) (by decide) (by decide) (by decide)
  have limit := key.regs R.stop (by decide) (by decide) (by decide) (by decide)
  refine ⟨sep,by omega,?_,?_⟩
  · have bytes : At s.mem (s.regs R.p) (w.take n ++ w.drop n) := by rwa [List.take_append_drop]
    have rest := (At_append.mp bytes).2
    rw [List.length_take,Nat.min_eq_left len] at rest
    rw [key.mem,ptr]; exact rest
  · rw [List.length_drop]; omega

private theorem dispatch (key : Root.RuleKey (strip xs) s t)
    (start : s.regs R.split ≤ s.regs R.p) (data : At s.mem (s.regs R.p) (strip xs))
    (stop : s.regs R.p + (strip xs).length = s.regs R.stop) :
    ∃ u, Probe B.keyword s u (s.regs R.split) (tag xs) := by
  have frame : Frame s t := ⟨key.mem,fun i p c k b _ => key.regs i p c b k⟩
  unfold tag
  dsimp only
  split
  · rename_i term
    have yes := key.term.mpr term
    have len : 4 ≤ (strip xs).length := by
      have bound : ((strip xs).take 4).length ≤ (strip xs).length := by
        rw [List.length_take]; exact Nat.min_le_right _ _
      rw [term.1] at bound; exact bound
    exact ⟨t,key.run.trans (.yes (decide_eq_true yes) .refl),frame,
      hit key start data stop (key.term_p yes) len 3⟩
  rename_i nt
  have miss := decide_eq_false (mt key.term.mp nt)
  have len := token_bound (strip xs)
  split
  · rename_i affine
    have yes := key.affine.mpr affine
    rw [affine] at len
    exact ⟨t,key.run.trans (.no miss (.yes (decide_eq_true yes) .refl)),frame,
      hit key start data stop (key.affine_p yes) len 5⟩
  rename_i na
  have missA := decide_eq_false (mt key.affine.mp na)
  split
  · rename_i logic
    have yes := key.logic.mpr logic
    rw [logic] at len
    exact ⟨t,key.run.trans (.no miss (.no missA (.yes (decide_eq_true yes) .refl))),frame,
      hit key start data stop (key.logic_p yes) len 4⟩
  rename_i nl
  have missL := decide_eq_false (mt key.logic.mp nl)
  exact ⟨setReg t R.p (t.regs R.split),
    key.run.trans (.no miss (.no missA (.no missL (.assign (.jump .refl))))),
    frame.trans ⟨rfl,fun _ p _ _ _ _ => ite_eq_right p⟩,
    key.regs R.split (by decide) (by decide) (by decide) (by decide)⟩

theorem readTag (ne : strip xs ≠ []) (ok : ∀ c ∈ xs, c ≤ 127)
    (line : s.regs R.line < s.regs R.p) (data : At s.mem (s.regs R.p + 3) xs)
    (stop : s.regs R.p + 3 + xs.length = s.regs R.stop) :
    ∃ t, Probe B.marker s t (s.regs R.p) (tag xs) := by
  let mark := setReg s R.split (s.regs R.p)
  let u := setReg (setReg mark R.p (s.regs R.p + 2)) R.p (s.regs R.p + 3)
  have beginTag : Run B.marker s (spaceTest true) u := .assign (.assign (.label (.assign .refl)))
  obtain ⟨v,sp⟩ := spaces (s := u) true ne data stop
  have frame : Frame s v := by
    refine ⟨sp.mem,?_⟩
    intro i p _ _ _ d
    rw [sp.regs i p]
    simp only [u,mark,setReg,ite_eq_right p,ite_eq_right d]
  have pos : s.regs R.p + 3 ≤ v.regs R.p := sp.pos
  have diff : v.regs R.p ≠ v.regs R.line := by rw [frame.line]; omega
  have splitAt : v.regs R.split = s.regs R.p := sp.regs _ (by decide)
  obtain ⟨w,key⟩ := Root.ruleKeyword diff (strip_ok ok) sp.data sp.stop
  obtain ⟨t,out⟩ := dispatch key (by omega) sp.data sp.stop
  rw [splitAt] at out
  exact ⟨t,out.prepend (beginTag.trans sp.run) frame⟩

end FormLang.Stage2.ModuleGuest.Rules
