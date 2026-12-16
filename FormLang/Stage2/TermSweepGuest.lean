import FormLang.Stage2.TermSweepGuestMove
import FormLang.Stage2.TermInternerGuestLink
import FormLang.Stage2.TermGuestEntry

/-!
# From `sweep` to the next `read` in `bootstrap/term.form`

The low-fuel branch changes only `p`. A paid sweep reaches `cold` with
the exact reindexed memory, not merely with a graph isomorphic to the
result. The actual cold path then gives a metered reset at `read`.
The proof starts at the named program's sweep cursor. It requires no old
slot count, clean table, successful compaction, or executed guest path.
-/
namespace FormLang.Stage2.TermGuest
open TermMemo TermCompact TermHeap

namespace Sweep

variable {s : St} {m : Mem} {n g : Nat}

/-- The shared `bucket` and `link_node` code is entered with `op = 9`
throughout. Every iteration reads the newly updated memory and `slots`.
The final `node` register itself witnesses exhaustion of the new arena. -/
theorem reindex_run (pos : 0 < n) (heap : s.regs R.heap = addr n)
    (node : s.regs R.node = addr 0) (op : s.regs R.op = 9) (zero : s.regs R.slots = 0)
    (init : s.mem = (reindex m 0).1) :
    ∃ t, Run B.reindex s B.cold t ∧ Frame s t ∧ t.regs R.heap = addr n ∧
      t.regs R.node = addr n ∧ t.regs R.op = 9 ∧ t.regs R.slots = (reindex m n).2 ∧
      t.mem = (reindex m n).1 := by
  let I (i : Nat) (u : St) := Frame s u ∧ u.regs R.heap = addr n ∧ u.regs R.node = addr i ∧
    u.regs R.op = 9 ∧ u.regs R.slots = (reindex m i).2 ∧ u.mem = (reindex m i).1
  have loop : ∃ t, Run B.reindex s (B.next_index.drop 2) t ∧ I n t := by
    refine scan I pos ⟨.refl,heap,node,op,zero,init⟩ ?_
    rintro i u _ ⟨fr,top,atNode,mode,slots,mem⟩
    obtain ⟨v,linked,installed,count,steady⟩ := reindex_one mode atNode
    have saved : Frame u v := by
      constructor
      · constructor <;> apply steady <;> decide
      all_goals apply steady <;> decide
    have top' : v.regs R.heap = addr n := by rw [← top]; apply steady <;> decide
    have cur : v.regs R.node = addr i := by rw [← atNode]; apply steady <;> decide
    have op9 : v.regs R.op = 9 := by rw [← mode]; apply steady <;> decide
    rw [mem,slots] at installed count
    refine ⟨setReg v R.node (v.regs R.node+6),
      linked.trans (.assign (test (l := .reindex) (node_test cur top'))),
      fr.trans (saved.trans sweepFrame%),top',?_,op9,count,installed⟩
    change v.regs R.node + 6 = _
    rw [cur,addr_next]
  obtain ⟨t,path,post⟩ := loop
  exact ⟨t,path.trans (.jump .refl),post⟩

/-- The raw memory equality is stronger than `mem`: even key words that
the next loop overwrites must still have their precise pre-clear values. -/
structure AtCold (s t : St) (n g : Nat) (o : Output) : Prop where
  frame : Frame (setReg s R.fuel o.fuel) t
  mem : cold t.mem = o.mem
  heap : t.regs R.heap = o.heap
  slots : t.regs R.slots = o.slots
  op : t.regs R.op = 9
  node : t.regs R.node = o.heap
  raw : ∃ z, compact s.mem n g = some (z,o.heap) ∧
    (t.mem,t.regs R.slots) = reindex z (count o.heap)

/-- Exact physical result before clearing the memo. The output is built
from the registers and memory of the witnessed execution, including the
heap pointer used as the limit of the reindex loop. -/
theorem paid_run (input : Input m n g) (mem : s.mem = m) (heap : s.regs R.heap = addr n)
    (globals : s.regs R.globals = g) (enough : 6*n ≤ s.regs R.fuel) :
    ∃ o t, collect m n g (s.regs R.fuel) = some o ∧ Run B.sweep s B.cold t ∧
      AtCold s t n g o := by
  subst m
  let fuel := s.regs R.fuel - 6*n
  let u := setReg (setReg (setReg s R.p (6*n)) R.fuel fuel) R.node 2600000
  have start : Run B.sweep s B.unmark u := paid heap enough
  have keep : Frame (setReg s R.fuel fuel) u := sweepFrame%
  obtain ⟨v,z,k,path,fr,done,next,top,node,op,zero,init⟩ :=
    compact_run (s := u) input heap rfl globals
  obtain ⟨t,tail,saved,top',last,mode,slots,linked⟩ := reindex_run next.pos top node op zero init
  change compact s.mem n g = some (z,addr k) at done
  refine ⟨⟨cold t.mem,t.regs R.heap,t.regs R.slots,fuel⟩,t,?_,start.trans (path.trans tail),
    keep.trans (fr.trans saved),rfl,rfl,rfl,mode,last.trans top'.symm,z,?_,?_⟩
  · have charge : addr n - 2600000 = 6*n := Nat.add_sub_cancel_left _ _
    simp only [collect,charge,ite_eq_right (Nat.not_lt_of_ge enough),done,
      Option.bind_eq_bind,Option.bind_some,count_addr]
    rw [linked,top',slots]; rfl
  · rw [top']; exact done
  · dsimp only
    rw [top',count_addr,linked,slots]

/-- The two edges are selected by the actual partial function. For `none`
the entire state except `p` is unchanged, even with hostile scratch RAM. -/
theorem agrees (input : Input m n g) (mem : s.mem = m) (heap : s.regs R.heap = addr n)
    (globals : s.regs R.globals = g) :
    (collect m n g (s.regs R.fuel) = none ∧ Run B.sweep s B.reject (setReg s R.p (6*n))) ∨
    ∃ o t, collect m n g (s.regs R.fuel) = some o ∧ Run B.sweep s B.cold t ∧
      AtCold s t n g o := by
  by_cases low : s.regs R.fuel < 6*n
  · exact .inl ⟨collect_reject low,unpaid heap low⟩
  exact .inr (paid_run input mem heap globals (Nat.le_of_not_lt low))

theorem Frame.saved {t : St} {fuel : Nat} (h : Frame (setReg s R.fuel fuel) t) : Saved s t :=
  ⟨h.pc,h.stop,h.sp,h.floor,h.ctx,h.globals,h.k⟩

/-- The actual post-clear path through `read` also recovers the complete
`TermHeap.Reset`: elapsed time zero, preserved globals and input words,
rebuilt chains, empty lookup for every future key and exact fuel charge. -/
theorem reset_run {w : World} {ds : List TermKernel.Decl} {d : Nat}
    (layout : Layout w ⟨ds,[],[]⟩ d) (pos : 0 < ds.length)
    (mem : s.mem = w.mem) (heap : s.regs R.heap = addr w.len)
    (globals : s.regs R.globals = ds.length) (enough : 6*w.len ≤ s.regs R.fuel) :
    ∃ o t, collect w.mem w.len ds.length (s.regs R.fuel) = some o ∧
      Run B.sweep s B.read t ∧ Loaded t o.world ∧ Frame (setReg s R.fuel o.fuel) t ∧
      t.regs R.fuel + 6*w.len = s.regs R.fuel ∧ Reset w ds (s.regs R.fuel) o := by
  obtain ⟨o,u,done,path,cut⟩ := paid_run (layout.input pos) mem heap globals enough
  have post := layout.reset pos done
  let t := setReg {u with mem := cold u.mem} R.p 2598404
  have final : Frame (setReg s R.fuel o.fuel) t := cut.frame.trans sweepFrame%
  have left : t.regs R.fuel = o.fuel := final.fuel
  refine ⟨o,t,done,path.trans (cold_run u),⟨cut.mem,?_,?_⟩,final,?_,post⟩
  · change u.regs R.heap = addr (count o.heap)
    rw [cut.heap,post.collected.heap,count_addr]
  · change u.regs R.slots = min (count o.heap) 25000
    rw [cut.slots,post.collected.slots,post.collected.heap,count_addr]
  · rw [left,post.collected.charge]

end Sweep

/-- Discharge the collector obligation used by the outer action loop. -/
theorem sweep : SweepCut := by
  intro s w ds d load layout pos globals
  rcases Sweep.agrees (layout.input pos) load.mem load.heap globals with
    ⟨_,reject⟩ | ⟨o,t,done,path,cut⟩
  · exact .inl ⟨_,reject,rfl⟩
  · exact .inr ⟨o,t,done,path,cut.frame.saved,cut.mem,cut.heap,cut.slots,cut.frame.fuel⟩

end FormLang.Stage2.TermGuest
