import FormLang.Stage2.TermGuestCuts
import FormLang.Stage2.TermRewriteGuestMemo

/-!
# One charged dispatch of the named term rewriter

`Next` is the cut before invoking any recursive job. The successful edges
carry the actual residual named path, the updated stack pointer and fuel,
and the input registers of the child. In particular a miss enters the left
child with both frames written, not with a promise about the right child.
-/
namespace FormLang.Stage2.TermGuest.Rewrite
open TermMemo hiding Run Saved
open TermHeap

/-- Preserve the caller's non-scratch registers, with an explicit new top. -/
structure Edge (p : Cursor) (s : St) (q : Cursor) (t : St) (k c : Nat) : Prop where
  path : Run p s q t
  saved : CallSaved (setReg s R.k k) t
  fuel : t.regs R.fuel + c = s.regs R.fuel

structure Visit (p : Cursor) (s : St) (w : World) (j : Job) (t : St) (k c : Nat) : Prop
    extends Edge p s (atJob j) t k c where
  loaded : Loaded t w
  args : Arguments t j

inductive Next (s : St) (w : World) : Job → Prop where
  | reject {j} : Rejected (atJob j) s → Next s w j
  | done {j} : Completed s w j → Next s w j
  | tail {j j' t} : route w.mem (s.regs R.lift) j = .tail j' →
      Visit (atJob j) s w j' t (s.regs R.k) 1 → Next s w j
  | miss {x t} : route w.mem (s.regs R.lift) (.rewrite x) = .memo → lookup w.mem x = none →
      s.regs R.k < 2499994 →
      Visit B.rewrite s (descend w (s.regs R.k) x) (leftJob (save w.mem (s.regs R.k) x) x)
        t (s.regs R.k + 12) 1 → Next s w (.rewrite x)

variable {s : St} {w : World}

private def spent (s : St) := setReg s R.fuel (s.regs R.fuel - 1)
private def tagged (s : St) := setReg (spent s) R.tag (s.mem (s.regs R.node))

private def savedKey (s : St) : St :=
  {setReg (located (tagged s)) R.k (s.regs R.k+6) with
    mem := saveReturn s.mem (s.regs R.k) (key s)}

private def pushed (s : St) : St :=
  let k := s.regs R.k
  let m := save s.mem k (key s)
  let t := setReg (savedKey s) R.k (k+12)
  {setReg t R.node (m (s.regs R.node+1)) with mem := m}

private theorem saveFirst (s : St) (room : s.regs R.k < 2499994) :
    Run B.miss (located (tagged s)) (B.miss.drop 8) (savedKey s) := by
  refine .no (decide_eq_false (Nat.not_le_of_gt room)) ?_
  exact .store (.store (.store (.store (.store (.store (.assign .refl))))))

/-- The load of the second child is after the first seven stores, and
that of the first child is after all twelve stores. -/
private theorem push (s : St) (room : s.regs R.k < 2499994) :
    Run B.miss (located (tagged s)) B.rewrite (pushed s) := by
  refine (saveFirst s room).trans ?_
  exact .store (.store (.store (.store (.store (.store (.assign (.assign (.jump .refl))))))))

private theorem memo (loaded : Loaded s w) (charge : s.regs R.fuel - 1 + 1 = s.regs R.fuel)
    (path : Run B.rewrite s probe (tagged s))
    (via : route w.mem (s.regs R.lift) (.rewrite (key s)) = .memo) :
    Next s w (.rewrite (key s)) := by
  have check := runProbe (tagged s)
  change (match lookup s.mem (key s) with
    | some r => Run probe (tagged s) B.result (setReg (located (tagged s)) R.node r)
    | none => Run probe (tagged s) B.miss (located (tagged s))) at check
  rw [loaded.mem] at check
  cases hit : lookup w.mem (key s) with
  | some r =>
    rw [hit] at check
    exact .done ⟨_, w, r, 1, path.trans check, ⟨loaded.mem,loaded.heap,loaded.slots⟩,
      ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩, rfl, charge, .hit via hit⟩
  | none =>
    rw [hit] at check
    by_cases room : s.regs R.k < 2499994
    · refine .miss (t := pushed s) via hit room
        ⟨⟨path.trans (check.trans (push s room)),
          ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,charge⟩,
          ⟨?_,loaded.heap,loaded.slots⟩,?_,rfl,rfl,rfl⟩
      · exact congrArg (fun m => save m (s.regs R.k) (key s)) loaded.mem
      · exact congrArg (fun m => save m (s.regs R.k) (key s) (s.regs R.node+1)) loaded.mem
    · exact .reject ⟨_, path.trans (check.trans (.yes (decide_eq_true (Nat.le_of_not_lt room))
        .refl)), rfl⟩

private theorem notDifferent {a b : Nat} (eq : a = b) : ¬ a ≠ b := fun ne => ne eq

private def variableArgs (s : St) :=
  setReg (setReg (tagged s) R.a (s.mem (s.regs R.node+1))) R.b 0

private theorem variableStep (loaded : Loaded s w) (charge : s.regs R.fuel - 1 + 1 = s.regs R.fuel)
    (path : Run B.rewrite s B.var (tagged s))
    (high : ¬s.mem (s.regs R.node+5) ≤ s.regs R.cut) (tag : s.mem (s.regs R.node) = 1) :
    Next s w (.rewrite (key s)) := by
  let a := s.mem (s.regs R.node+1)
  by_cases shift : s.regs R.sub = 0
  · refine .tail (j' := .intern ⟨1,a+s.regs R.lift,0⟩)
      (t := setReg (variableArgs s) R.a (a+s.regs R.lift)) ?_
      ⟨⟨path.trans (.assign (.assign (.no (decide_eq_false (notDifferent shift))
        (.assign (.jump .refl))))), ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,charge⟩,
        ⟨loaded.mem,loaded.heap,loaded.slots⟩, tag,rfl,rfl⟩
    simp [route, key, ← loaded.mem, high, tag, shift, a]
  have sub : Run B.rewrite s B.substitute (variableArgs s) :=
    path.trans (.assign (.assign (.yes (decide_eq_true shift) .refl)))
  by_cases exactVar : s.mem (s.regs R.node+1) = s.regs R.cut+1
  · let t := setReg (variableArgs s) R.node (s.regs R.sub)
    have ins : Run B.rewrite s B.insert.tail t := sub.trans (.yes (decide_eq_true exactVar)
      (.assign .refl))
    by_cases zero : s.regs R.cut = 0
    · refine .done ⟨t,w,s.regs R.sub,1, ins.trans (.yes (decide_eq_true zero) .refl),
        ⟨loaded.mem,loaded.heap,loaded.slots⟩, ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,
        rfl,charge,.ret (lift := s.regs R.lift) ?_⟩
      simp only [route,key,← loaded.mem,ite_eq_right high,ite_eq_right (notDifferent tag),
        ite_eq_right shift,ite_eq_right (notDifferent exactVar)]
      exact ite_eq_left zero
    · refine .tail (j' := .rewrite ⟨s.regs R.sub,0,0,s.regs R.cut⟩)
        (t := setReg (setReg (setReg t R.lift (s.regs R.cut)) R.cut 0) R.sub 0) ?_
        ⟨⟨ins.trans (.no (decide_eq_false zero) (.assign (.assign (.assign (.jump .refl))))),
          ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,charge⟩,
          ⟨loaded.mem,loaded.heap,loaded.slots⟩,rfl,rfl,rfl,rfl⟩
      simp only [route,key,← loaded.mem,ite_eq_right high,ite_eq_right (notDifferent tag),
        ite_eq_right shift,ite_eq_right (notDifferent exactVar)]
      exact ite_eq_right zero
  · refine .tail (j' := .intern ⟨1,a-1,0⟩) (t := setReg (variableArgs s) R.a (a-1)) ?_
      ⟨⟨sub.trans (.no (decide_eq_false exactVar) (.assign (.jump .refl))),
        ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,charge⟩,
        ⟨loaded.mem,loaded.heap,loaded.slots⟩,tag,rfl,rfl⟩
    simp only [route,key,← loaded.mem,ite_eq_right high,ite_eq_right (notDifferent tag),
      ite_eq_right shift,ite_eq_left exactVar,a]

private theorem dispatch (loaded : Loaded s w) : Next s w (.rewrite (key s)) := by
  by_cases empty : s.regs R.fuel = 0
  · exact .reject ⟨s,.yes (decide_eq_true empty) .refl,rfl⟩
  have charge : s.regs R.fuel - 1 + 1 = s.regs R.fuel := by omega
  have start : Run B.rewrite s B.rewrite.tail.tail (spent s) :=
    .no (decide_eq_false empty) (.assign .refl)
  by_cases low : s.mem (s.regs R.node+5) ≤ s.regs R.cut
  · refine .done ⟨spent s,w,s.regs R.node,1,start.trans (.yes (decide_eq_true low) .refl),
      ⟨loaded.mem,loaded.heap,loaded.slots⟩,⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,
      rfl,charge,.ret (lift := s.regs R.lift) ?_⟩
    simp only [route,key,← loaded.mem,ite_eq_left low]
  by_cases tag : s.mem (s.regs R.node) = 1
  · exact variableStep loaded charge (start.trans (.no (decide_eq_false low)
      (.assign (.yes (decide_eq_true tag) .refl)))) low tag
  · refine memo loaded charge (start.trans (.no (decide_eq_false low)
      (.assign (.no (decide_eq_false tag) .refl)))) ?_
    simp only [route,key,← loaded.mem,ite_eq_right low,ite_eq_left tag]

/-- Both job starts expose exactly one charge before a recursive transfer. -/
theorem next (intern : InternerCut) {d : Nat} {j : Job} (loaded : Loaded s w)
    (ready : Ready w d) (ok : Admissible w.len j) (args : Arguments s j)
    (op : s.regs R.op ≠ 9) : Next s w j := by
  cases j with
  | intern tr =>
    rcases intern loaded ready ok args op with bad | done | ⟨t,x,path,post,keep,fuel,job,via⟩
    · exact .reject bad
    · exact .done done
    · exact .tail via ⟨⟨path,⟨⟨keep.pc,keep.stop,keep.sp,keep.floor,keep.ctx,keep.globals,
        keep.k⟩,keep.op,keep.arg⟩,fuel⟩,post,job⟩
  | rewrite x =>
    have eq : key s = x := Key.ext args.1 args.2.1 args.2.2.1 args.2.2.2
    rw [← eq]; exact dispatch loaded

end FormLang.Stage2.TermGuest.Rewrite
