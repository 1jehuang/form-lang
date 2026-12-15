import FormLang.Sys.KReadyProgressOrder

/-!
# Progress of actual KReady calls

A window is a finite list of completed, serialized `schedule` invocations.
The environment preserves the **resulting** CUR between calls, supplies the
arguments and ring, and keeps the target ready until picked. There is no
stability assumption on peer readiness. In particular, invocation, readiness,
and eventual execution of selected work are distinct. These bounds charge
only the scheduler, not any caller or time between invocations.
-/
namespace FormLang.Sys.KReady.Progress
open Isa Kernel

structure Call where
  input : MSt
  output : MSt
  cost : Cost Res

/-- Decode the successful return register. Not an owner on a miss. -/
def Call.owner (x : Call) := (x.output.regs 17 - TT) / 4

def Call.Picks (x : Call) (j : Nat) := Selected x.input x.output j

/-- One CUR load and exactly two loads per probe (link and flag). -/
def Call.probes (x : Call) := (x.cost.get .load - 1) / 2

structure Call.Valid (x : Call) (N D : Nat) : Prop where
  count : x.input.regs 0 = N
  off : x.input.regs 1 = D
  links : Ring N x.input.mem
  ran : Ran x.input x.output x.cost

inductive Window (N D : Nat) : Nat → List Call → Prop where
  | nil {ptr} : Window N D ptr []
  | cons {ptr x xs} : x.Valid N D → x.input.mem CUR = ptr →
      Window N D (x.output.mem CUR) xs → Window N D ptr (x :: xs)

/-- Readiness need only persist through the first selection, not beyond it. -/
def Waiting (D j : Nat) : List Call → Prop
  | [] => True
  | x :: xs => flag x.input.mem D j ≠ 0 ∧ (¬ x.Picks j → Waiting D j xs)

def probes (xs : List Call) := (xs.map Call.probes).sum

def cost : List Call → Cost Res
  | [] => 0
  | x :: xs => x.cost + cost xs

/-- Joint cost of `p` probes in `h` successful calls. -/
def hitTotal (p h : Nat) := mk (8*p + 10*h) (2*p + h) h (3*p + 2*h)

variable {N D i j k d : Nat} {x : Call} {xs : List Call}

theorem Call.Picks.owner (picked : x.Picks j) : x.owner = j := by
  unfold Call.owner
  rw [picked.2.1]
  unfold Kernel.rec
  omega

theorem Call.Picks.cur (picked : x.Picks j) : x.output.mem CUR = Kernel.rec j := by
  simp [picked.2.2, upd]

/-- Identify the result of the supplied execution, not merely some possible execution. -/
theorem Call.Valid.hit (ok : x.Valid N D) (hi : i < N) (cur : x.input.mem CUR = Kernel.rec i)
    (ready : ∃ j, j < N ∧ flag x.input.mem D j ≠ 0) :
    ∃ k, k < N ∧ First x.input.mem D N i k ∧ x.cost = hitCost k ∧
      x.Picks (candidate N i k) := by
  rw [← ok.off] at ready ⊢
  obtain ⟨k,u,hk,first,run,pick⟩ := selection x.input ok.count ok.links hi cur ready
  obtain ⟨eq,c⟩ := Eval.det ok.ran.1 run.1
  exact ⟨k,hk,first,c,by unfold Call.Picks; rw [eq]; exact pick⟩

theorem Call.hit_probes (hit : x.cost = hitCost k) : x.probes = k + 1 := by
  simp only [Call.probes, hit, hitCost, Isa.mk]
  omega

theorem Call.miss_probes (miss : x.cost = missCost N) : x.probes = N := by
  simp only [Call.probes, miss, missCost, Isa.mk]
  omega

@[simp] theorem probes_cons : probes (x :: xs) = x.probes + probes xs := by
  simp [probes]

theorem cost_cons (hit : x.cost = hitCost k)
    (tail : cost xs = hitTotal (probes xs) xs.length) :
    cost (x :: xs) = hitTotal (probes (x :: xs)) (x :: xs).length := by
  rw [cost, hit, tail, probes_cons, Call.hit_probes hit]
  apply cost_ext <;> simp [hitCost, hitTotal, mk] <;> omega

theorem cost_nil : cost [] = hitTotal (probes []) 0 := by
  apply cost_ext <;> rfl

theorem candidate_inj (hi : i < N) (hk : k < N) (hd : d < N)
    (eq : candidate N i k = candidate N i d) : k = d := by
  have undo (t : Nat) (ht : t < N) : (candidate N i t + (N - (i+1))) % N = t := by
    unfold candidate
    rw [Nat.mod_add_mod, show i+t+1+(N-(i+1)) = t+N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  rw [← undo k hk, eq, undo d hd]

theorem candidate_next (N i k t : Nat) :
    candidate N (candidate N i k) t = candidate N i (k+1+t) := by
  unfold candidate
  rw [Nat.add_assoc (_ % N), Nat.mod_add_mod, show i+k+1+(t+1) = i+(k+1+t)+1 by omega]

/-- One ready record at distance `d+1` limits the **combined** probes of all
calls through its first selection, even when other records become ready. -/
theorem by_distance (hi : i < N) (hd : d < N) (atD : candidate N i d = j)
    (run : Window N D (rec i) xs) (ready : Waiting D j xs) (room : d < xs.length) :
    ∃ pre pick post, xs = pre ++ pick :: post ∧ pick.Picks j ∧
      (∀ x ∈ pre, ¬ x.Picks j) ∧ pre.length ≤ d ∧
      probes (pre ++ [pick]) = d+1 ∧ cost (pre ++ [pick]) = hitTotal (d+1) (pre.length+1) := by
  induction xs generalizing i d with
  | nil => simp at room
  | cons x xs ih =>
    cases run with
    | cons ok cur rest =>
      have hj : j < N := atD ▸ Nat.mod_lt _ (by omega)
      obtain ⟨nz,wait⟩ := ready
      obtain ⟨k,hk,first,hit,picked⟩ := ok.hit hi cur ⟨j,hj,nz⟩
      have le : k ≤ d := Nat.le_of_not_gt fun lt => nz (atD ▸ first.2 d lt)
      by_cases eq : k = d
      · subst k
        rw [atD] at picked
        refine ⟨[],x,xs,rfl,picked,by simp,by simp,?_,?_⟩
        · simp [probes, Call.hit_probes hit]
        · simpa [probes, Call.hit_probes hit] using cost_cons hit cost_nil
      have other : ¬ x.Picks j := fun p =>
        eq (candidate_inj hi hk hd (picked.owner.symm.trans (p.owner.trans atD.symm)))
      rw [picked.cur] at rest
      have next : candidate N (candidate N i k) (d-(k+1)) = j := by
        rw [candidate_next, Nat.add_sub_of_le (show k+1 ≤ d by omega), atD]
      obtain ⟨pre,y,post,shape,pick,skips,len,ps,cs⟩ := ih
        (Nat.mod_lt _ (by omega)) (by omega) next rest (wait other)
        (by simp only [List.length_cons] at room; omega)
      have pref : cost (pre ++ [y]) = hitTotal (probes (pre ++ [y])) (pre ++ [y]).length := by
        simp [ps,cs]
      have sum : probes (x :: pre ++ [y]) = d+1 := by
        rw [List.cons_append, probes_cons, Call.hit_probes hit, ps]; omega
      refine ⟨x::pre,y,post,by simp [shape],pick,List.forall_mem_cons.mpr ⟨other,skips⟩,
        by simp only [List.length_cons]; omega,sum,?_⟩
      rw [List.cons_append, cost_cons hit pref]
      simp [show probes (x :: (pre ++ [y])) = d+1 from sum]

/-- Within N actual invocations, at most N probes and 18 N Form ISA
instructions up to and including the first selection of this owner. -/
theorem within_N (hi : i < N) (hj : j < N) (run : Window N D (rec i) xs)
    (ready : Waiting D j xs) (room : N ≤ xs.length) :
    ∃ pre pick post, xs = pre ++ pick :: post ∧ pick.Picks j ∧
      (∀ x ∈ pre, ¬ x.Picks j) ∧ pre.length < N ∧
      probes (pre ++ [pick]) ≤ N ∧ (cost (pre ++ [pick])).get .instr ≤ 18*N := by
  obtain ⟨d,hd,atD⟩ := covers hi hj
  obtain ⟨pre,x,post,shape,pick,skips,len,ps,cs⟩ :=
    by_distance hi hd atD run ready (by omega)
  refine ⟨pre,x,post,shape,pick,skips,by omega,by omega,?_⟩
  rw [cs]
  change 8*(d+1) + 10*(pre.length+1) ≤ 18*N
  omega

end FormLang.Sys.KReady.Progress
