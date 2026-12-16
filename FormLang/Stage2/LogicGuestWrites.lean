import FormLang.Stage2.LogicGuestMemory

/-! Exact scratch writes, in source order. Even a rejected tactic may
write through the sentinel slot. We prove input and prefix preservation
unconditionally, and the new stack representation only on success. -/
namespace FormLang.Stage2.LogicGuest
open Isa SelfHost SelfHost.Stage1 LogicCheck

private theorem Context.low {d m xs k v} (h : Context d m xs) (lo : k < 24001) :
    Context d (upd m k v) xs := ⟨At_upd_out h.saved (.inl lo),h.valid⟩

namespace Job
variable (j : Job)

def appendMem (x : Nat) : Mem :=
  upd (upd j.m (24000+(j.g.ctx.length+1)) x) (j.addr+1) (j.g.ctx.length+1)

def introMem (a b : Nat) : Mem := upd (j.appendMem a) j.addr b

def casesMem (a b : Nat) : Mem :=
  upd (upd (upd j.m (24000+(j.g.ctx.length+1)) a) (24000+(j.g.ctx.length+2)) b)
    (j.addr+1) (j.g.ctx.length+2)

def splitMem (a b : Nat) : Mem :=
  upd (upd (upd (upd j.m j.addr b) (50000+j.addr+2) (j.m (50000+j.addr)))
    (j.addr+2) a) (j.addr+2+1) j.g.ctx.length

def generalizeMem (q : Nat) : Mem :=
  upd (upd (upd j.m (80000+(j.used+1)) (leader j.g.scope)) (50000+j.addr) (j.used+1)) j.addr q

abbrev Local (m : Mem) : Prop := Keeps j.addr j.g.ctx.length j.used j.m m

theorem kept_input {m} (h : j.Local m) : At m base j.d.frame :=
  At_frame j.ram.input (fun i ge _ => h i (by simp [ge]))

private theorem saveTarget {m} (h : j.Local m) (x : Nat) : j.Local (upd m j.addr x) := by
  have := j.bounds
  exact h.write (by unfold base; omega)

private theorem saveDepth {m} (h : j.Local m) (x : Nat) : j.Local (upd m (j.addr+1) x) := by
  have := j.bounds
  exact h.write (by unfold base; omega)

private theorem saveCtx {m} (h : j.Local m) (x : Nat) {i : Nat} (lo : 1 ≤ i) (hi : i ≤ 2) :
    j.Local (upd m (24000+(j.g.ctx.length+i)) x) := by
  have := j.bounds
  exact h.write (by unfold base; omega)

theorem apply_local (a : Nat) : j.Local (upd j.m j.addr a) := j.saveTarget Keeps.refl a

theorem append_local (x : Nat) : j.Local (j.appendMem x) :=
  j.saveDepth (j.saveCtx Keeps.refl x (Nat.le_refl _) (by decide)) _

theorem intro_local (a b : Nat) : j.Local (j.introMem a b) := j.saveTarget (j.append_local a) b

theorem cases_local (a b : Nat) : j.Local (j.casesMem a b) :=
  j.saveDepth (j.saveCtx (j.saveCtx Keeps.refl a (Nat.le_refl _) (by decide)) b
    (by decide) (Nat.le_refl _)) _

theorem split_local (a b : Nat) : j.Local (j.splitMem a b) := by
  have := j.bounds
  unfold splitMem
  exact (((j.apply_local b).write (by unfold base; omega)).write
    (by unfold base; omega)).write (by unfold base; omega)

theorem generalize_local (q : Nat) : j.Local (j.generalizeMem q) := by
  have := j.bounds
  unfold generalizeMem
  refine j.saveTarget ?_ q
  apply Keeps.write
  · exact Keeps.refl.write (by unfold base; omega)
  · unfold base; omega

variable {j} {a b q : Nat}

theorem apply_ram (ok : j.live = true) (pa : j.d.ptr a) :
    Ram j.d (upd j.m j.addr a) j.left j.used ({j.g with target := a} :: j.rest) := by
  have old := (j.top ok).1
  have saved := j.apply_local a
  refine j.replace ok saved (by omega) (by dsimp; omega)
    ⟨⟨by simp, pa, ?_, old.ctx.keep saved (Nat.le_refl _)⟩, ?_, old.chain.keep saved (Nat.le_refl _)⟩
  · simpa [upd_apply] using old.depth
  · simpa [upd_apply] using old.start

theorem append_ram (ok : j.live = true) (pq : j.d.ptr q) :
    Ram j.d (j.appendMem q) j.left j.used ({j.g with ctx := j.g.ctx ++ [q]} :: j.rest) := by
  have old := (j.top ok).1
  have saved := j.append_local q
  have := j.bounds
  refine j.replace ok saved (by omega) (by simp)
    ⟨⟨?_,old.valid,?_,(old.ctx.push pq).low (by omega)⟩,?_,old.chain.keep saved (Nat.le_refl _)⟩
  · simp (disch := omega) [appendMem, ite_eq_right, old.target]
  · simp [appendMem]
  · simp (disch := omega) [appendMem, ite_eq_right, old.start]

theorem intro_ram (ok : j.live = true) (pa : j.d.ptr a) (pb : j.d.ptr b) :
    Ram j.d (j.introMem a b) j.left j.used (⟨b,j.g.ctx ++ [a],j.g.scope⟩ :: j.rest) := by
  have old := (j.top ok).1
  have saved := j.intro_local a b
  have := j.bounds
  refine j.replace ok saved (by omega) (by simp) ⟨⟨by simp [introMem],pb,?_,
    ((old.ctx.push pa).low (by omega)).low (by omega)⟩,?_,old.chain.keep saved (Nat.le_refl _)⟩
  · simp [introMem, appendMem]
  · simp (disch := omega) [introMem, appendMem, ite_eq_right, old.start]

theorem cases_ram (ok : j.live = true) (pa : j.d.ptr a) (pb : j.d.ptr b) :
    Ram j.d (j.casesMem a b) j.left j.used ({j.g with ctx := j.g.ctx ++ [a,b]} :: j.rest) := by
  have old := (j.top ok).1
  have saved := j.cases_local a b
  have := j.bounds
  have ctx := (old.ctx.push pa).push pb
  simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
    List.cons_append, List.nil_append] at ctx
  refine j.replace ok saved (by omega) (by simp)
    ⟨⟨?_,old.valid,?_,ctx.low (by omega)⟩,?_,old.chain.keep saved (Nat.le_refl _)⟩
  · simp (disch := omega) [casesMem, ite_eq_right, old.target]
  · simp [casesMem]
  · simp (disch := omega) [casesMem, ite_eq_right, old.start]

theorem split_ram (ok : j.live = true) (pa : j.d.ptr a) (pb : j.d.ptr b) :
    Ram j.d (j.splitMem a b) j.left j.used
      ({j.g with target := a} :: {j.g with target := b} :: j.rest) := by
  have old := (j.top ok).1
  have saved := j.split_local a b
  have := j.bounds
  have ctx := old.ctx.keep saved (Nat.le_refl _)
  have chain := old.chain.keep saved (Nat.le_refl _)
  have waiting : Slot j.d (j.splitMem a b) j.used j.addr {j.g with target := b} := by
    refine ⟨⟨?_,pb,?_,ctx⟩,?_,chain⟩
    all_goals simp (disch := omega) [splitMem, ite_eq_right, old.depth, old.start]
  have right := j.replace ok saved (by omega) (by dsimp; omega) waiting
  have room := j.ram.room
  rw [j.actual ok, List.length_cons] at room
  have limit := j.head.2
  refine ⟨right.toFixed, by simp; omega, right.count, ?_⟩
  rw [Stack, sp_cons, sp_cons, ← j.here ok]
  refine ⟨⟨⟨?_,pa,?_,ctx⟩,?_,chain⟩,by dsimp; omega, ?_⟩
  · simp [splitMem]
  · simp [splitMem]
  · simp (disch := omega) [splitMem, ite_eq_right, old.start, ← Nat.add_assoc]
  · rw [Stack, sp_cons, ← j.here ok]
    exact ⟨waiting, Nat.le_refl _, (show Stack _ _ _ _ (_ :: _) from right.stack).2.2⟩

theorem generalize_ram (ok : j.live = true) (pq : j.d.ptr q) :
    Ram j.d (j.generalizeMem q) j.left (j.used+1)
      (⟨q,j.g.ctx,(j.used+1)::j.g.scope⟩ :: j.rest) := by
  have old := (j.top ok).1
  have saved := j.generalize_local q
  have := j.bounds
  refine j.replace ok saved (by omega) (by dsimp; omega)
    ⟨⟨by simp [generalizeMem], pq, ?_, old.ctx.keep saved (Nat.le_refl _)⟩, ?_,
     Nat.succ_pos _, Nat.le_refl _, ?_, old.chain.keep saved (Nat.le_succ _)⟩
  · simp (disch := omega) [generalizeMem, ite_eq_right, old.depth]
  · simp [generalizeMem, leader]
  · simp (disch := omega) [generalizeMem, ite_eq_right]

end Job
end FormLang.Stage2.LogicGuest
