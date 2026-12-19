import FormLang.Stage2.HostedProofFrame

/-!
# Saving and restoring the checker frame in `bootstrap/proofs.form`

Both loops test their counter *after* copying a word. The frame checks
supply the nonempty extent. Only the validated frame and host selector
enter the fresh guest window. `Reset` and `Dispatch` describe the service
events, not their implementations. Checker replies are arbitrary.
-/
namespace FormLang.Stage2.HostedProof.Restore
open SelfHost SelfHost.Stage1 ProofDriver ProofJobs

variable {s : St} {m h : RAM} {i a n : Nat} {w : Cells} {io : Ports} {j : Job}

private def counter (s : St) (m : RAM) (i : Nat) : St := setReg (serve s m) R.p i

private theorem replace (s : St) (m u : RAM) (i k : Nat) :
    setReg (serve (counter s m i) u) R.p k = counter s u k := by
  refine NamedScalar.State.ext ?_ rfl
  funext r
  by_cases eq : r = R.p <;> simp [counter,setReg,serve,HostPort.setReg,HostPort.serve,eq]

private inductive Leg where
  | save | restore

namespace Leg

private def label : Leg → Label
  | .save => .save
  | .restore => .restore

private def done : Leg → Code
  | .save => B.reset
  | .restore => B.select_checker

private def fromAddr : Leg → St → Nat
  | .save, s => s.regs R.src
  | .restore, _ => 4000000

private def toAddr : Leg → St → Nat
  | .save, _ => 4000000
  | .restore, s => s.regs R.base

private theorem branch (l : Label) (rest : Code) (s : St) :
    Run (.branch ⟨.reg R.p,.lt,.reg R.words⟩ l.bytes :: rest) s
      (if s.regs R.p < s.regs R.words then l.cursor else rest) s [] := by
  split
  · rename_i more
    exact Run.yes (l := l) (decide_eq_true more) trivial trivial Run.refl
  · rename_i stop
    exact Run.no (decide_eq_false stop) trivial trivial Run.refl

private theorem step (b : Leg) (s : St) (m : RAM) (i : Nat)
    (rd : b.fromAddr s + i < 33554432) (off : b.toAddr s + i ≠ 9999)
    (wr : b.toAddr s + i < 33554432) :
    Run b.label.cursor (counter s m i)
      (if i+1 < s.regs R.words then b.label.cursor else b.done)
      (counter s (Isa.upd m (b.toAddr s + i) (m (b.fromAddr s + i))) (i+1)) [] := by
  have read : b.fromAddr s + i < 2^64 := by omega
  have dst : b.toAddr s + i < 2^64 := by omega
  have inc : i+1 < 2^64 := by omega
  rw [← replace s m _ i (i+1)]
  cases b
  · exact Run.store off ⟨trivial,trivial,dst⟩ ⟨⟨trivial,trivial,read⟩,rd⟩ wr
      (Run.assign ⟨trivial,trivial,inc⟩ (branch .save B.reset _))
  · exact Run.store off ⟨trivial,trivial,dst⟩ ⟨⟨trivial,trivial,read⟩,rd⟩ wr
      (Run.assign ⟨trivial,trivial,inc⟩ (branch .restore B.select_checker _))

/-- At the back edge, `w` is the unread suffix. The two directions use
opposite halves of the separation condition. -/
private theorem suffix (b : Leg) (s : St) (data : At m (b.fromAddr s + i) w)
    (len : i + w.length = s.regs R.words) (rd : b.fromAddr s + i + w.length ≤ 33554432)
    (lo : 9999 < b.toAddr s) (wr : b.toAddr s + i + w.length ≤ 33554432)
    (apart : b.toAddr s + w.length ≤ b.fromAddr s ∨ b.fromAddr s + w.length ≤ b.toAddr s) :
    Run (if i < s.regs R.words then b.label.cursor else b.done) (counter s m i) b.done
      (counter s (write m (b.toAddr s + i) w) (i + w.length)) [] := by
  induction w generalizing m i with
  | nil =>
    rw [ite_eq_right (show ¬ i < s.regs R.words from Nat.not_lt.mpr (Nat.le_of_eq len.symm))]
    exact Run.refl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := At_cons.mp data
    rw [List.length_cons] at len rd wr apart ⊢
    rw [ite_eq_left (show i < s.regs R.words by omega)]
    have one := b.step s m i (by omega) (by omega) (by omega)
    rw [head] at one
    apply Run.silentThen one
    rw [write, Nat.add_assoc (b.toAddr s), show i + (xs.length + 1) = i + 1 + xs.length by omega]
    apply ih
    · rw [← Nat.add_assoc]; exact At_upd_out tail (by omega)
    all_goals omega

private theorem copy (b : Leg) (s : St) (data : At m (b.fromAddr s) w)
    (len : s.regs R.words = w.length) (pos : 0 < w.length)
    (rd : b.fromAddr s + w.length ≤ 33554432) (lo : 9999 < b.toAddr s)
    (wr : b.toAddr s + w.length ≤ 33554432)
    (apart : b.toAddr s + w.length ≤ b.fromAddr s ∨ b.fromAddr s + w.length ≤ b.toAddr s) :
    Run b.label.cursor (counter s m 0) b.done (counter s (write m (b.toAddr s) w) w.length) [] := by
  simpa only [len,ite_eq_left pos,Nat.add_zero,Nat.zero_add] using
    b.suffix s (i := 0) data ((Nat.zero_add _).trans len.symm) rd lo wr apart

end Leg

private structure Copied (h : RAM) (io : Ports) (j : Job) (a n : Nat) (s : St) : Prop
    extends Active h j a n s where
  staged : Guest s.mem (write (fun _ => 0) 524288 (frame h io j))
  parser : s.regs R.parser = ProofDriver.parser j.kind
  error : s.mem 12006 = 3

private theorem result_frame {u : RAM}
    (same : ∀ k, k < 16777216 → k ≠ 9999 → (k < 4000000 ∨ 6000000 ≤ k) → u k = m k) :
    SameResults m u := by
  intro k hk
  unfold ResultCell at hk
  exact same k (by omega) (by omega) (by omega)

/-- The parser window is needed only up to the reset. The second loop
reads from the host scratch that survived that very reset. -/
private theorem transfer (ctx : Context h j a n) (ok : precheck h io j = 0)
    (pre : Stage h io j a n s) :
    ∃ t r, Reset r ∧ Run B.stage s B.select_checker t [r] ∧ SameResults s.mem t.mem ∧ Copied h io j a n t := by
  obtain ⟨pos,rd,scratch,room⟩ := frame_room ctx.layout.bounded ctx.valid ok
  let w := frame h io j
  have len : w.length = (frame h io j).length := rfl
  let tmp := save s.mem w
  let fresh := reply tmp 1 (fun _ => 0)
  have here : At s.mem (s.regs R.src) w := by
    intro k hk
    rw [pre.src,Nat.add_assoc,pre.result _ (by omega)]
    exact frame_at k hk
  have first : Run B.stage s B.reset (counter s tmp w.length) [] := by
    refine Run.assign trivial (Run.label (Leg.copy .save s here pre.words pos ?_ ?_ ?_ (.inl ?_)))
    all_goals simp only [Leg.fromAddr,Leg.toAddr,pre.src]; omega
  have clear : Run B.reset (counter s tmp w.length) B.restore (counter s fresh 0)
      [⟨1,Isa.upd tmp 9999 1,fresh⟩] := by
    rw [← replace s tmp fresh w.length 0]
    exact Run.port rfl fresh trivial trivial (Run.assign trivial (Run.label Run.refl))
  have data : At fresh 4000000 w := by
    refine At_frame (saved (h := s.mem) (w := w)).1 ?_
    intro k lo hi
    exact reply_low _ _ _ (by omega) (by omega)
  have last : Run B.restore (counter s fresh 0) B.select_checker
      (counter s (write fresh (s.regs R.base) w) w.length) [] := by
    refine Leg.copy .restore s data pre.words pos ?_ ?_ ?_ (.inr ?_)
    all_goals simp only [Leg.fromAddr,Leg.toAddr,pre.live.regs.base]; omega
  rw [pre.live.regs.base] at last
  have same (k : Nat) (hi : k < 16777216) (off : k ≠ 9999)
      (out : k < 4000000 ∨ 6000000 ≤ k) : write fresh 17301504 w k = s.mem k := by
    rw [write_out (.inl (by omega)),show fresh k = tmp k from reply_low _ _ _ hi off]
    exact write_out (by omega)
  refine ⟨_,_,reset tmp,Run.silentThen first (Run.thenSilent clear last),
    result_frame same,
    pre.toActive.transport (fun k hi off _ => same k hi off) ?_,
    (guest_reply tmp 1 (fun _ => 0)).write 524288 w,pre.parser,?_⟩
  · intro r hr
    have ne : r ≠ R.p := by rintro rfl; revert hr; decide
    exact ite_eq_right ne
  · exact (same _ (by decide) (by decide) (by decide)).trans pre.error

private def configure (m : RAM) (b : Nat) : RAM :=
  Isa.upd (Isa.upd (Isa.upd m (b-4) (m 12012)) (b-2) 0) (b-1) 0

private theorem select (s : St) (g : RAM) (base : s.regs R.base = 17301504)
    (small : s.regs R.parser + 1 < 2^64) :
    let input := configure s.mem (s.regs R.base)
    let cmd := s.regs R.parser + 1
    let after := reply input cmd g
    Run B.select_checker s B.verdict (serve s after) [⟨cmd,Isa.upd input 9999 cmd,after⟩] := by
  have off (k : Nat) (le : k ≤ 4) : s.regs R.base - k ≠ 9999 := by omega
  have bound (k : Nat) : s.regs R.base - k < 33554432 := by omega
  exact Run.store (off 4 (by decide)) ⟨trivial,trivial⟩ ⟨trivial,show 12012 < 33554432 by decide⟩
    (bound 4) (Run.store (off 2 (by decide)) ⟨trivial,trivial⟩ trivial (bound 2)
      (Run.store (off 1 (by decide)) ⟨trivial,trivial⟩ trivial (bound 1)
        (Run.port rfl _ trivial ⟨trivial,trivial,small⟩ Run.refl)))

/-- The selector and both zero status cells are written by the caller.
`Dispatch.input` describes the whole mapped window, not just the frame. -/
private theorem call (ctx : Context h j a n) (pre : Copied h io j a n s) :
    ∃ t c, Dispatch (parser j.kind + 1) (restore h (frame h io j)) (checked h io j) c ∧
      Run B.select_checker s B.verdict t [c] ∧ SameResults s.mem t.mem ∧ Active h j a n t ∧
      Guest t.mem (checked h io j) ∧ t.mem 12006 = 3 := by
  have small : s.regs R.parser + 1 < 2^64 := by
    have good := ctx.valid
    simp only [Job.valid,Bool.and_eq_true,decide_eq_true_eq] at good
    rw [pre.parser,parser]; omega
  have path := select s (checked h io j) pre.live.regs.base small
  dsimp only at path
  rw [pre.live.regs.base,pre.parser] at path
  have input : Guest (configure s.mem 17301504) (restore h (frame h io j)) := by
    rw [restored,← pre.live.keep.sel]
    exact ((pre.staged.upd 524284 (s.mem 12012)).upd 524286 0).upd 524287 0
  have low (k : Nat) (hi : k < 16777216) (off : k ≠ 9999) :
      reply (configure s.mem 17301504) (parser j.kind + 1) (checked h io j) k = s.mem k := by
    rw [reply_low _ _ _ hi off,configure,Isa.upd,ite_eq_right (by omega),
      Isa.upd,ite_eq_right (by omega),Isa.upd,ite_eq_right (by omega)]
  exact ⟨_,_,dispatch input _ _,path,
    result_frame (fun k hi off _ => low k hi off),
    pre.toActive.transport (fun k hi off _ _ => low k hi off) (fun _ _ => rfl),
    guest_reply _ _ _,(low _ (by decide) (by decide)).trans pre.error⟩

/-- A successful precheck licenses only the transfer, not the verdict.
The checker can reject, or it can set the verdict word and still fail the
term commit-count test. In the latter case the prior frame error survives. -/
theorem stage {h : RAM} {j : Job} {a n : Nat} {s : St} (io : Ports) (ctx : Context h j a n)
    (ok : precheck h io j = 0) (pre : Stage h io j a n s) :
    ∃ t r c, Reset r ∧ Dispatch (parser j.kind + 1) (restore h (frame h io j)) (checked h io j) c ∧
      SameResults s.mem t.mem ∧
      ((attempt h io j = none ∧ Run B.stage s B.accepted t [r,c] ∧ Active h j a n t) ∨
       (checked h io j 524287 ≠ 1 ∧ Run B.stage s B.check_error t [r,c] ∧ CheckError h io j a n t) ∨
       (attempt h io j = some (badFrame j) ∧ Run B.stage s B.halt t [r,c] ∧
        Stopped h j a n (badFrame j) t)) := by
  obtain ⟨u,r,resetEvent,first,savedResults,copied⟩ := transfer ctx ok pre
  obtain ⟨t,c,checkerEvent,second,calledResults,active,result,err⟩ := call ctx copied
  refine ⟨t,r,c,resetEvent,checkerEvent,savedResults.trans calledResults,?_⟩
  have path : Run B.stage s B.verdict t [r,c] := Run.trans first second
  have base := active.live.regs.base
  have bound (k : Nat) : t.regs R.base - k < 33554432 := by omega
  have verdict : t.mem (t.regs R.base - 1) = checked h io j 524287 := by
    rw [base]; exact result 524287 (by decide)
  by_cases bit : checked h io j 524287 = 1
  case neg =>
    have reject : t.mem (t.regs R.base - 1) ≠ 1 := by rw [verdict]; exact bit
    exact .inr (.inl ⟨bit,Run.thenSilent path (Run.yes (l := .check_error) (decide_eq_true reject)
      ⟨⟨trivial,trivial⟩,bound 1⟩ trivial Run.refl),⟨active,result⟩⟩)
  have positive : Run B.stage s B.verdict.tail t [r,c] := Run.thenSilent path
    (Run.no (decide_eq_false (not_not_intro (verdict.trans bit))) ⟨⟨trivial,trivial⟩,bound 1⟩
      trivial Run.refl)
  by_cases term : j.kind = 3
  case neg =>
    have other : t.regs R.kind ≠ 3 := by rw [active.live.kind]; exact term
    exact .inl ⟨attempt_iff.mpr ⟨ok,bit,fun eq => (term eq).elim⟩,Run.thenSilent positive
      (Run.yes (l := .accepted) (decide_eq_true other) trivial trivial Run.refl),active⟩
  have compare : Run B.stage s (B.verdict.drop 2) t [r,c] := Run.thenSilent positive
    (Run.no (decide_eq_false (not_not_intro (active.live.kind.trans term))) trivial trivial Run.refl)
  have count : t.mem (t.regs R.base - 2) = checked h io j 524286 := by
    rw [base]; exact result 524286 (by decide)
  by_cases total : checked h io j 524286 = j.names.length
  · have equal := (count.trans total).trans active.live.count.symm
    exact .inl ⟨attempt_iff.mpr ⟨ok,bit,fun _ => total⟩,Run.thenSilent compare
      (Run.no (decide_eq_false (not_not_intro equal)) ⟨⟨trivial,trivial⟩,bound 2⟩ trivial
        (Run.label Run.refl)),active⟩
  · have wrong : t.mem (t.regs R.base - 2) ≠ t.regs R.count := by
      rw [count,active.live.count]; exact total
    exact .inr (.inr ⟨partial_commit term ok bit total,Run.thenSilent compare
      (Run.yes (l := .halt) (decide_eq_true wrong) ⟨⟨trivial,trivial⟩,bound 2⟩ trivial Run.refl),
      active.stopped err⟩)

end FormLang.Stage2.HostedProof.Restore
