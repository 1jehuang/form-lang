import FormLang.Stage2.TermHeapCollect

/-!
# Complete returning action loops, including every collection point

`Trace` consumes no list or syntax. `pc` and `end` are actual word offsets,
opcodes and arguments are reread at each step, and the new state can have
an entirely different heap after a commit. `Trace.refines` reconstructs the
input list in the *entry* memory and a run of the existing checker at the
initial budget. There is no per-action fuel reset.
-/
namespace FormLang.Stage2.TermHeap
open TermMemo TermCompact TermKernel

/-- The only place the implementation can enter `unmark`, after a commit.
The skip case also covers the final pair even if the watermark is reached. -/
inductive Boundary (s : World) (g op pc stop fuel : Nat) : World → Nat → Prop where
  | skip : op < 7 ∨ addr s.len < s.mem 9902 ∨ pc = stop → Boundary s g op pc stop fuel s fuel
  | sweep {o : Output} : 7 ≤ op → s.mem 9902 ≤ addr s.len → pc ≠ stop →
      collect s.mem s.len g fuel = some o → Boundary s g op pc stop fuel o.world o.fuel

/-- An index for the common `read` entry. `Push.returns` restores the
single action continuation, so no continuation stack is live at `read`. -/
inductive Trace (stop : Nat) : Nat → World → Regs → Nat → World → Regs → Nat → Prop where
  | done {s r fuel} : Trace stop stop s r fuel s r fuel
  | pair {pc} {s t u v : World} {r q out : Regs} {fuel k next left} :
      pc ≠ stop → r.sp ≤ 524282 → Action s r (s.mem pc) (s.mem (pc+1)) t q k → k ≤ fuel →
      Boundary t q.globals (s.mem pc) (pc+2) stop (fuel-k) u next →
      Trace stop (pc+2) u q next v out left → Trace stop pc s r fuel v out left

def pairs (m : Mem) : Nat → Nat → List Nat
  | _, 0 => []
  | pc, n+1 => m pc :: m (pc+1) :: pairs m (pc+2) n

variable {s t u v : World} {r out : Regs} {σ τ : State} {pc stop fuel left k d op arg n : Nat}

theorem pairs_length (m pc n) : (pairs m pc n).length = 2*n := by
  induction n generalizing pc with
  | zero => rfl
  | succ n ih => rw [pairs,List.length_cons,List.length_cons,ih]; omega

theorem InputSame.trans (l : InputSame s t) (r : InputSame t u) : InputSame s u :=
  fun a lo hi => (r a lo hi).trans (l a lo hi)

theorem InputSame.pairs (h : InputSame s u) (lo : 524288 ≤ pc) (hi : pc+2*n ≤ 1600000) :
    pairs u.mem pc n = pairs s.mem pc n := by
  induction n generalizing pc with
  | zero => rfl
  | succ n ih =>
    rw [TermHeap.pairs,TermHeap.pairs,h pc lo (by omega),h (pc+1) (by omega) (by omega),
      ih (by omega) (by omega)]

private theorem committed (ok : step d σ op arg = some τ) (ge : 7 ≤ op) :
    ∃ ds, τ = ⟨ds,[],[]⟩ ∧ 0 < ds.length := by
  obtain ⟨bound,zero,_⟩ := command_guard ok
  have eq := zero (by omega)
  subst arg
  obtain ⟨kind,rfl⟩ : ∃ kind : Kind, op = kind.opcode := by
    by_cases seven : op = 7
    · exact ⟨.defn,seven⟩
    · exact ⟨.thm,show op = 8 by omega⟩
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := commit_iff.mp ok
  exact ⟨_,rfl,by simp⟩

/-- The empty stacks, positive root count and complete root pointer
invariant are consequences of the last wire action, not sweep premises. -/
theorem Boundary.resume (edge : Boundary s τ.globals.length op pc stop fuel u left)
    (ok : step d σ op arg = some τ) (h : Layout s τ d) :
    left ≤ fuel ∧ Layout u τ d ∧ InputSame s u := by
  cases edge with
  | skip => exact ⟨Nat.le_refl _,h,fun _ _ _ => rfl⟩
  | sweep ge _ _ done =>
    obtain ⟨ds,rfl,pos⟩ := committed ok ge
    have post := h.reset pos done
    have := post.collected.charge
    exact ⟨by omega,post.layout.mono (Nat.zero_le _),post.window⟩

/-- Every visited pair comes from the original frame. The residual
counter determines the final bound on all expanded cache derivations. -/
theorem Trace.refines (path : Trace stop pc s r fuel v out left) (h : Layout s σ d)
    (init : regs σ = r) (lo : 524288 ≤ pc) (hi : stop ≤ 1600000) :
    ∃ n τ, stop = pc+2*n ∧ TermKernel.run (d+fuel) σ (pairs s.mem pc n) = .ok τ ∧
      regs τ = out ∧ left ≤ fuel ∧ Layout v τ (d+(fuel-left)) ∧ InputSame s v := by
  induction path generalizing σ d with
  | done => exact ⟨0,σ,rfl,rfl,init,Nat.le_refl _,by simpa using h,fun _ _ _ => rfl⟩
  | @pair pc s t u v r q out fuel k next left _ cap action charge edge _ ih =>
    subst r
    obtain ⟨mid,ok,eq,now,same,_⟩ := action.refines h cap
    subst q
    obtain ⟨le,after,frame⟩ := edge.resume ok now
    have cur := after.mono (show d+k ≤ d+(fuel-next) by omega)
    obtain ⟨n,τ,endpc,tail,eq,remaining,layout,window⟩ := ih cur rfl (by omega)
    have intact := same.trans frame
    refine ⟨n+1,τ,by omega,?_,eq,by omega,?_,intact.trans window⟩
    · rw [show d+(fuel-next)+next = d+fuel by omega,
        intact.pairs (by omega) (by omega)] at tail
      rw [pairs,TermKernel.run,step_mono (Nat.add_le_add_left charge d) ok]
      exact tail
    · rw [show d+(fuel-next)+(next-left) = d+(fuel-left) by omega] at layout
      exact layout

end FormLang.Stage2.TermHeap
