import FormLang.Stage2.DispatchSafe

/-! The worklist compiler uses a three-word stack item. A live item first
pops, then pushes at most three successors. Nine words of slack suffice
without constraining the depth or shape of any particular source tree. -/
namespace FormLang.Stage2.StageSafe
open Isa SelfHost SelfHost.Stage1 SafeLink

private theorem pop_ok (s : MSt) (lo : 0x1200 ≤ s.regs 8 - 3) (hi : s.regs 8 ≤ Resource.memoryEnd) :
    OK pop s := by
  unfold Resource.memoryEnd at hi
  simp [pop,OK,SafeAt,Stage1.li,subI,ldI,addI,lrun,execB,Resource.memoryEnd]; omega

private theorem jump_ok (s : MSt) (hi : s.regs 9 + 4 ≤ Resource.memoryEnd)
    (lo : 0x1200 ≤ s.regs 9) : OK cJmp s := by
  unfold Resource.memoryEnd at hi
  simp [cJmp,emitW,OK,SafeAt,Stage1.li,stI,addI,lrun,execB,Resource.memoryEnd]; omega

private theorem active {ctx : Ctx} {n : Nat} {s : MSt}
    (inv : Inv ctx n s) (room : ctx.SB + 3*n + 9 ≤ Resource.memoryEnd)
    (nz : s.regs 19 ≠ 0) : ∃ t, Run mainBody s t := by
  have bounded := Resource.cursors inv
  obtain ⟨items,done,_,g,valid,out,live⟩ := inv
  cases items with
  | nil => simp at live; contradiction
  | cons it rest =>
    have ⟨_,sp,_,_,pos,_,endp,order,_⟩ := g
    rw [List.length_cons] at sp
    have top := good_top g
    -- The input copy follows the output buffer and the stack follows the copy.
    have outBase : 0x1200 ≤ OUT := by decide
    have dstBase := Nat.le_trans outBase bounded.2.2.1
    have copyBase : 0x1200 ≤ ctx.Bb := by omega
    have base : s.regs 8 - 3 = ctx.SB + 3 * rest.length := by omega
    have spBase : 0x1200 ≤ s.regs 8 - 3 := by omega
    have down := Run.lf (show LoopFree pop = true from rfl) (pop_ok s spBase (by omega))
    have dest : s.regs 9 + it.out.length ≤ Resource.memoryEnd := by
      have len := congrArg List.length out
      simp only [outW_cons,List.length_append] at len
      omega
    cases it with
    | comp a p =>
      simp only [Item.enc,At_cons,At_nil,and_true] at top
      have tag : (lrun pop s).regs 12 = 0 := by lsimp; rw [base,top.1]
      have addr : (lrun pop s).regs 11 = a := by lsimp; rw [base,top.2.1]
      have src := valid a p List.mem_cons_self
      obtain ⟨t,run⟩ := cComp_safe p (lrun pop s) (by rw [addr]; change At s.mem a (ser p); exact good_read g src)
        (by rw [addr]; exact Nat.le_trans src.2.2 (by omega)) dest (by lsimp; omega)
        (by rw [addr]; exact Nat.le_trans copyBase src.2.1) dstBase spBase
      exact ⟨_,.seq down (.seq (.ifz_z tag run) (.basic trivial))⟩
    | jmp a b =>
      simp only [Item.enc,At_cons,At_nil,and_true] at top
      have tag : (lrun pop s).regs 12 ≠ 0 := by lsimp; rw [base,top.1]; decide
      have run := Run.lf (show LoopFree cJmp = true from rfl) (jump_ok (lrun pop s) dest dstBase)
      exact ⟨_,.seq down (.seq (.ifz_nz tag run) (.basic trivial))⟩

theorem work_safe {ctx : Ctx} {n : Nat} {s : MSt}
    (inv : Inv ctx n s) (room : ctx.SB + 3*n + 9 ≤ Resource.memoryEnd) :
    ∃ t, Run (.whilenz 19 mainBody) s t ∧ At t.mem OUT ctx.tot ∧
      t.regs 9 = OUT + ctx.tot.length := by
  induction n using Nat.strongRecOn generalizing s with
  | _ n ih =>
    by_cases stop : s.regs 19 = 0
    · obtain ⟨items,done,_,g,_,out,live⟩ := inv
      cases items with
      | nil =>
        simp at out
        rw [← out]
        exact ⟨s,.w_z stop,g.2.2.2.2.2.1,g.2.2.2.2.1⟩
      | cons => simp at live; omega
    obtain ⟨t,run⟩ := active inv room stop
    obtain ⟨_,ev⟩ := run.eval
    obtain ⟨u,_,ref,m,lt,next⟩ := main_step inv stop
    have eq := (ref.det ev).1
    subst u
    obtain ⟨v,tail,post⟩ := ih m lt next (by omega)
    exact ⟨v,.w_nz stop run tail,post⟩

end FormLang.Stage2.StageSafe
