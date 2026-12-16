import FormLang.Stage2.TermGuestReturn

/-!
# From one action continuation to two completed calls

A call need not return. Rejection at either site propagates to the actual
reject block. A `Fits` failure points to a reachable out-of-word register.
The successful branch reconstructs `TermHeap.Push` from the two runs,
including the exact continuation tags, writes and dynamic fuel charge.
-/
namespace FormLang.Stage2.TermGuest
open TermMemo TermHeap

variable {s t : St} {p : Cursor} {w : World} {d : Nat} {f : Follow} {tr : Triple}

private theorem push_run (calls : CallCut) (loaded : Loaded s w) (ready : Ready w d)
    (top : s.regs R.k = 1600000) (normal : s.regs R.op ≠ 9)
    (lo : 100000 ≤ s.regs R.sp) (hi : s.regs R.sp ≤ 524282)
    (args : Arguments s (.intern tr)) (ok : Admissible w.len (.intern tr))
    (live : Follow.Live s f) (valid : f.Valid w (s.regs R.sp)) :
    let x := invoke s f.code
    Rejected B.intern x ∨ Overflow B.intern x ∨ ∃ t u c lift,
      Run B.intern x B.read t ∧ lift < 2^64 ∧ Push w (s.regs R.sp) (f.cont lift) (.intern tr) u c ∧
      c ≤ s.regs R.fuel ∧ AtRead t u (bank s).push (s.regs R.pc) (s.regs R.endPC) (s.regs R.fuel-c) := by
  intro x
  let p := s.regs R.sp
  have one : Loaded x (put w 1600000 f.code) := by
    refine ⟨?_,loaded.heap,loaded.slots⟩
    change Isa.upd s.mem (s.regs R.k) f.code = _
    rw [top,loaded.mem]; rfl
  have k : x.regs R.k = 1600001 := congrArg (·+1) top
  have initial := ready.put (.inr rfl) f.code
  have start : Arguments x (.intern tr) := ⟨args.1,args.2.1,args.2.2⟩
  have resume : Follow.Live x f := by
    cases f with
    | sort | function => exact live
    | localVar => exact ⟨live.1,live.2⟩
    | app => trivial
  rcases calls one initial ok start normal (by omega) (by omega) with
    bad | wide | ⟨l,u,a,c,first,after,saved,node,spent,call⟩
  · exact .inl bad
  · exact .inr (.inl wide)
  rw [k] at call
  have post := call.returns initial ok (by decide) (by decide)
  have tag : dispatch u.mem 1600001 = f.code := post.keeps 1600000 (by decide) (by decide)
  let lift := l.regs R.lift
  by_cases small : lift < 2^64
  · have old := ((put_old w f.code (by decide : 1600000 < 2600000)).trans post.toOld).trans
      (put_old u a (show p < 2600000 by unfold p; omega))
    have stable (q : Nat) (low : Low q) (ne : q ≠ p) : (put u p a).mem q = w.mem q :=
      (ite_eq_right ne).trans ((post.low q low).trans (ite_eq_right (by unfold Low at low; omega)))
    have secondArgs := valid old stable lift small
    have secondReady := (post.ready.put (.inl (.inr (show 100000 ≤ p ∧ p < 1600000 by
      unfold p; omega))) a).put (.inr rfl) 0
    have restored : l.regs R.k = 1600001 := saved.k.trans k
    have atP : l.regs R.sp = p := saved.sp
    obtain ⟨r,restart,next,keep,same,params⟩ := Follow.next (Follow.preserved resume saved)
      after restored node atP tag
    have trace := first.trans restart
    have back : r.regs R.k = 1600001 := keep.k.trans restored
    have ordinary : r.regs R.op ≠ 9 := by
      have eq : r.regs R.op = s.regs R.op := keep.op.trans saved.op
      exact eq ▸ normal
    rcases calls next secondReady secondArgs params ordinary (by omega) (by omega) with
      ⟨_,bad,g⟩ | ⟨_,_,_,wide,big⟩ | ⟨v,z,b,e,second,last,frame,out,debit,other⟩
    · exact .inl ⟨_,trace.trans bad,g.trans (keep.globals.trans saved.globals)⟩
    · exact .inr (.inl ⟨_,_,_,trace.trans wide,big⟩)
    rw [back] at other
    have stop : dispatch z.mem 1600001 = 0 :=
      (other.returns secondReady secondArgs (by decide) (by decide)).keeps 1600000 (by decide) (by decide)
    have dest : v.regs R.sp = p+1 := frame.sp.trans keep.sp
    obtain ⟨t,endRun,result⟩ := Follow.done last (frame.k.trans back) out dest stop
    have pushed : Push w p (f.cont lift) (.intern tr) (put z (p+1) b) (c+e) := by
      refine .both ?_ ?_ other
      · rw [f.code_eq]; exact call
      · rw [tag]; exact f.resume lift _ _
    change l.regs R.fuel + c = s.regs R.fuel at spent
    have paid : v.regs R.fuel + (c+e) = s.regs R.fuel := by omega
    refine .inr (.inr ⟨t,_,c+e,lift,trace.trans (second.trans endRun),small,pushed,
      by omega,⟨result.toLoaded,?_,?_,?_,result.sp,?_,?_,?_,result.k⟩⟩)
    · exact result.globals.trans (frame.globals.trans (keep.globals.trans saved.globals))
    · exact result.ctx.trans (frame.ctx.trans (keep.ctx.trans saved.ctx))
    · exact result.floor.trans (frame.floor.trans (keep.floor.trans saved.floor))
    · exact result.pc.trans (frame.pc.trans (keep.pc.trans saved.pc))
    · exact result.stop.trans (frame.stop.trans (keep.stop.trans saved.stop))
    · exact result.fuel.trans (by omega)
  · exact .inr (.inl ⟨B.result,l,R.lift,first,Nat.le_of_not_lt small⟩)

/-- Before pushing the action code, the operand and context cursors may
have moved, but no memory or guest budget has yet been changed. -/
structure Prepared (p : Cursor) (s t : St) (tr : Triple) (f : Follow) : Prop where
  start : Run p s B.intern (invoke t f.code)
  args : Arguments t (.intern tr)
  live : Follow.Live t f
  mem : t.mem = s.mem
  heap : t.regs R.heap = s.regs R.heap
  slots : t.regs R.slots = s.regs R.slots
  pc : t.regs R.pc = s.regs R.pc
  stop : t.regs R.endPC = s.regs R.endPC
  globals : t.regs R.globals = s.regs R.globals
  fuel : t.regs R.fuel = s.regs R.fuel
  k : t.regs R.k = s.regs R.k
  op : t.regs R.op = s.regs R.op

theorem Active.pushed {σ : TermKernel.State} (h : Active s w σ d) (calls : CallCut)
    (setup : Prepared p s t tr f) (lo : 100000 ≤ t.regs R.sp) (hi : t.regs R.sp ≤ 524282)
    (regular : s.regs R.op < 7) (ok : Admissible w.len (.intern tr))
    (valid : f.Valid w (t.regs R.sp))
    (action : ∀ ⦃u c lift⦄, lift < 2^64 → Push w (t.regs R.sp) (f.cont lift) (.intern tr) u c →
      Action w (bank s) (s.regs R.op) (s.regs R.arg) u (bank t).push c) : Worked p s w := by
  have loaded : Loaded t w := ⟨setup.mem.trans h.mem,setup.heap.trans h.heap,setup.slots.trans h.slots⟩
  rcases push_run calls loaded h.layout.ready (setup.k.trans h.k) (by rw [setup.op]; omega)
      lo hi setup.args ok setup.live valid with
    ⟨_,bad,g⟩|⟨_,_,_,wide,big⟩|⟨y,u,c,lift,run,fit,push,paid,state⟩
  · exact .inl ⟨_,setup.start.trans bad,g.trans setup.globals⟩
  · exact .inr (.inl ⟨_,_,_,setup.start.trans wide,big⟩)
  rw [setup.pc,setup.stop,setup.fuel] at state
  rw [setup.fuel] at paid
  exact .inr (.inr ⟨y,u,_,c,by rw [afterOp,ite_eq_left regular]; exact setup.start.trans run,
    action fit push,paid,state⟩)

end FormLang.Stage2.TermGuest
