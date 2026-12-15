import FormLang.Sys.KReadyProgress

/-!
# One fixed batch

A `Fragment` is a sequence of successful scheduler calls followed by one
more call, which may or may not have succeeded. Between calls the supervisor
clears the selected flag, retains other flags, and carries forward the actual
CUR. We charge only `schedule`, not flag maintenance or serving the frame.
The bound holds on every such prefix. After N successful probes (not N full
scans), the next call must miss. A completed drain additionally gives the
exact order, including wrap, and the cursor to carry to the next batch.
-/
namespace FormLang.Sys.KReady.Progress
open Isa Kernel

variable {N D i j k b ptr : Nat} {f : Nat → Nat} {x last : Call} {xs : List Call}

theorem mem_route : j ∈ route N i b ↔ ∃ k, k < b ∧ candidate N i k = j := by
  simp [route]

theorem route_nodup (hi : i < N) (hb : b ≤ N) : (route N i b).Nodup := by
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  simp only [route, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  exact fun _ _ hu hv => candidate_inj hi (Nat.lt_of_lt_of_le hu hb) (Nat.lt_of_lt_of_le hv hb)

theorem order_nodup (hi : i < N) (f : Nat → Nat) : (order N i f).Nodup :=
  (List.filter_sublist).nodup (route_nodup hi (Nat.le_refl _))

theorem mem_order (hi : i < N) : j ∈ order N i f ↔ j < N ∧ f j ≠ 0 := by
  rw [order, List.mem_filter, mem_route, bne_iff_ne]
  constructor
  · rintro ⟨⟨k,_,rfl⟩,nz⟩; exact ⟨Nat.mod_lt _ (by omega),nz⟩
  · exact fun h => ⟨covers hi h.1,h.2⟩

/-- Split exactly after a chosen probe, restarting from that selected cursor. -/
theorem route_split (lt : k < b) :
    route N i b = route N i k ++ candidate N i k :: route N (candidate N i k) (b-(k+1)) := by
  have eq : List.range b = List.range (k+1) ++
      (List.range (b-(k+1))).map (k+1+·) := by
    rw [← List.range_add, Nat.add_sub_of_le lt]
  unfold route
  rw [eq, List.range_succ, List.map_append, List.map_append, List.map_map]
  simp [List.append_assoc, Function.comp_def, candidate_next]

/-- The caller supplies the declared cursor and snapshot for this invocation. -/
structure Invocation (N D ptr : Nat) (f : Nat → Nat) (x : Call) : Prop where
  ok : x.Valid N D
  cur : x.input.mem CUR = ptr
  flags : ∀ j, j < N → flag x.input.mem D j = f j

/-- No first-match policy or bound is assumed here. The only branch used
by the caller is the actual success bit in r20. -/
inductive Fragment (N D : Nat) : Nat → (Nat → Nat) → List Call → Call → Prop where
  | stop {ptr : Nat} {f : Nat → Nat} {last : Call} :
      Invocation N D ptr f last → Fragment N D ptr f [] last
  | step {ptr : Nat} {f : Nat → Nat} {x last : Call} {xs : List Call} :
      Invocation N D ptr f x → x.output.regs 20 = 1 →
      Fragment N D (x.output.mem CUR) (upd f x.owner 0) xs last →
      Fragment N D ptr f (x :: xs) last

/-- A drain stops immediately on the first miss. -/
def Drain (N D i : Nat) (f : Nat → Nat) (xs : List Call) (last : Call) :=
  Fragment N D (rec i) f xs last ∧ last.output.regs 20 = 0

theorem Fragment.window (run : Fragment N D ptr f xs last) :
    Window N D ptr (xs ++ [last]) := by
  induction run with
  | stop a => exact .cons a.ok a.cur .nil
  | step a _ _ ih => exact .cons a.ok a.cur ih

/-- A valid invocation is sufficient to recover both the exact scan and
its full machine outcome, even though the caller branches on r20 alone. -/
theorem Invocation.result (a : Invocation N D (Kernel.rec i) f x) (hi : i < N) :
    (∃ k, k < N ∧ First x.input.mem D N i k ∧ x.cost = hitCost k ∧
      x.Picks (candidate N i k)) ∨
    ((∀ j, j < N → f j = 0) ∧ x.cost = missCost N ∧ Idle x.input x.output) := by
  by_cases h : ∃ j, j < N ∧ flag x.input.mem D j ≠ 0
  · exact .inl (a.ok.hit hi a.cur h)
  have empty : ∀ j, j < N → flag x.input.mem D j = 0 := fun j hj =>
    Classical.byContradiction fun nz => h ⟨j,hj,nz⟩
  obtain ⟨u,ran,idle⟩ := no_ready x.input a.ok.count a.ok.links hi a.cur
    (by rw [a.ok.off]; exact empty)
  obtain ⟨eq,c⟩ := Eval.det a.ok.ran.1 ran.1
  exact .inr ⟨fun j hj => (a.flags j hj).symm.trans (empty j hj), c, by rw [eq]; exact idle⟩

/-- Remaining ready owners must all be in the unscanned suffix. -/
private def Inside (N i b : Nat) (f : Nat → Nat) :=
  ∀ j, j < N → f j ≠ 0 → j ∈ route N i b

private def pending (N i b : Nat) (f : Nat → Nat) :=
  (route N i b).filter fun j => f j != 0

private theorem Inside.advance (live : Inside N i b f) (hi : i < N) (hb : b ≤ N)
    (a : Invocation N D (rec i) f x) (hk : k < N) (first : First x.input.mem D N i k) :
    k < b ∧ Inside N (candidate N i k) (b-(k+1)) (upd f (candidate N i k) 0) ∧
    pending N i b f = candidate N i k ::
      pending N (candidate N i k) (b-(k+1)) (upd f (candidate N i k) 0) := by
  have bound (t : Nat) : candidate N i t < N := Nat.mod_lt _ (by omega)
  have nz : f (candidate N i k) ≠ 0 := by rw [← a.flags _ (bound k)]; exact first.1
  have past : ∀ j ∈ route N i k, f j = 0 := by
    intro j hj
    obtain ⟨t,lt,rfl⟩ := mem_route.mp hj
    rw [← a.flags _ (bound t), first.2 _ lt]
  obtain ⟨t,lt,e⟩ := mem_route.mp (live _ (bound k) nz)
  have kb : k < b := (candidate_inj hi (Nat.lt_of_lt_of_le lt hb) hk e) ▸ lt
  have unique := route_nodup hi hb
  rw [route_split kb, List.nodup_append, List.nodup_cons] at unique
  refine ⟨kb,?_,?_⟩
  · intro j hj ready
    by_cases eq : j = candidate N i k
    · simp [upd,eq] at ready
    rw [upd, ite_eq_right eq] at ready
    have mem := live j hj ready
    rw [route_split kb, List.mem_append, List.mem_cons] at mem
    exact (mem.resolve_left (fun h => ready (past j h))).resolve_left eq
  · have skip : pending N i k f = [] :=
      List.filter_eq_nil_iff.mpr fun j hj => by simp [past j hj]
    unfold pending at *
    rw [route_split kb, List.filter_append, skip, List.nil_append, List.filter_cons,
      ite_eq_left (bne_iff_ne.mpr nz)]
    congr 1
    apply List.filter_congr
    intro j hj
    have ne : j ≠ candidate N i k := fun eq => unique.2.1.1 (eq ▸ hj)
    simp [upd,ne]

/-- Exact postcondition at the final miss. `expected` is the cyclic ready
subsequence of the initial route, independent of the observed call results. -/
structure Finished (N D i : Nat) (expected : List Nat) (xs : List Call) (last : Call) : Prop where
  ordered : xs.map Call.owner = expected
  picked : ∀ x ∈ xs, x.Picks x.owner
  cursor : last.output.mem CUR = Kernel.rec (expected.getLast?.getD i)
  valid : expected.getLast?.getD i < N
  empty : ∀ j, j < N → flag last.output.mem D j = 0
  miss : Idle last.input last.output
  charged : last.cost = missCost N

structure Bounds (N D i budget : Nat) (expected : List Nat) (xs : List Call) (last : Call) : Prop where
  calls : xs.length ≤ probes xs
  scan : probes xs ≤ budget
  charged : cost xs = hitTotal (probes xs) xs.length
  finish : last.output.regs 20 = 0 ∨ probes xs = budget → Finished N D i expected xs last

private theorem at_stop (hi : i < N) (hb : b ≤ N) (live : Inside N i b f)
    (a : Invocation N D (rec i) f last) : Bounds N D i b (pending N i b f) [] last := by
  refine ⟨Nat.le_refl 0,Nat.zero_le _,cost_nil,?_⟩
  intro stop
  rcases a.result hi with ⟨k,hk,first,_,pick⟩ | ⟨empty,charged,idle⟩
  · have lt := (live.advance hi hb a hk first).1
    have ok := pick.1
    change last.output.regs 20 = 0 ∨ 0 = b at stop
    omega
  have none : pending N i b f = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    obtain ⟨k,_,rfl⟩ := mem_route.mp hj
    simp [empty _ (show candidate N i k < N from Nat.mod_lt _ (by omega))]
  rw [none]
  exact ⟨rfl,by simp,by rw [idle.2.2,a.cur]; rfl,hi,
    fun j hj => by rw [idle.2.2,a.flags j hj,empty j hj],idle,charged⟩

private theorem at_step (hit : x.cost = hitCost k) (pick : x.Picks j) (lt : k < b)
    {expected : List Nat} (tail : Bounds N D j (b-(k+1)) expected xs last) :
    Bounds N D i b (j :: expected) (x :: xs) last := by
  have ps : probes (x::xs) = k+1+probes xs := by rw [probes_cons, Call.hit_probes hit]
  refine ⟨by rw [ps,List.length_cons]; have := tail.calls; omega,
    by rw [ps]; have := tail.scan; omega,cost_cons hit tail.charged,?_⟩
  intro stop
  have fin := tail.finish (by omega)
  refine ⟨by rw [List.map_cons,pick.owner,fin.ordered],
    List.forall_mem_cons.mpr ⟨by rw [pick.owner]; exact pick,fin.picked⟩,
    ?_,?_,fin.empty,fin.miss,fin.charged⟩
  · simpa only [List.getLast?_cons, Option.getD_some] using fin.cursor
  · simpa only [List.getLast?_cons, Option.getD_some] using fin.valid

private theorem fragment_aux (hi : i < N) (hb : b ≤ N) (live : Inside N i b f)
    (run : Fragment N D (rec i) f xs last) : Bounds N D i b (pending N i b f) xs last := by
  induction xs generalizing i b f with
  | nil => cases run with | stop a => exact at_stop hi hb live a
  | cons x xs ih =>
    cases run with
    | step a yes rest =>
      rcases a.result hi with ⟨k,hk,first,hit,pick⟩ | ⟨_,_,idle⟩
      · obtain ⟨lt,next,eq⟩ := live.advance hi hb a hk first
        rw [pick.cur,pick.owner] at rest
        rw [eq]
        exact at_step hit pick lt (ih (Nat.mod_lt _ (by omega)) (by omega) next rest)
      · have := idle.1; omega

/-- Applies also when the caller has not yet seen a miss. -/
theorem Fragment.bounds (run : Fragment N D (Kernel.rec i) f xs last) (hi : i < N) :
    Bounds N D i N (order N i f) xs last :=
  fragment_aux hi (Nat.le_refl N) (fun _ hj _ => mem_route.mpr (covers hi hj)) run

theorem Drain.finished (run : Drain N D i f xs last) (hi : i < N) :
    Finished N D i (order N i f) xs last := (run.1.bounds hi).finish (.inl run.2)

theorem Fragment.waiting (run : Fragment N D (Kernel.rec i) f xs last)
    (hi : i < N) (hj : j < N) (nz : f j ≠ 0) : Waiting D j (xs ++ [last]) := by
  induction xs generalizing i f with
  | nil =>
    cases run with
    | stop a => exact ⟨by rw [a.flags j hj]; exact nz, fun _ => trivial⟩
  | cons x xs ih =>
    cases run with
    | step a yes rest =>
      refine ⟨by rw [a.flags j hj]; exact nz,fun skip => ?_⟩
      rcases a.result hi with ⟨k,_,_,_,pick⟩ | ⟨_,_,idle⟩
      · have ne : j ≠ x.owner := fun eq => skip (by rw [eq,pick.owner]; exact pick)
        rw [pick.cur] at rest
        exact ih rest (Nat.mod_lt _ (by omega)) (by simpa [upd,ne] using nz)
      · have := idle.1; omega

theorem cost_append (xs ys : List Call) : cost (xs ++ ys) = cost xs + cost ys := by
  induction xs with
  | nil => simp [cost, Cost.zero_add]
  | cons x xs ih => rw [List.cons_append, cost, cost, ih, Cost.add_assoc]

theorem Drain.total (run : Drain N D i f xs last) (hi : i < N) :
    probes (xs ++ [last]) = probes xs + N ∧
    cost (xs ++ [last]) = hitTotal (probes xs) xs.length + missCost N := by
  have miss := (run.finished hi).charged
  exact ⟨by simp [probes, Call.miss_probes miss],
    by rw [cost_append, (run.1.bounds hi).charged, cost, miss, cost, Cost.add_zero]⟩

/-! Non-vacuity: the caller can implement the protocol using only one flag
clear between successive invocations on the standard disjoint shadow layout. -/

theorem invoke (hi : i < N) (s : MSt) (count : s.regs 0 = N) (off : s.regs 1 = D)
    (links : Ring N s.mem) (cur : s.mem CUR = rec i)
    (flags : ∀ j, j < N → flag s.mem D j = f j) :
    ∃ x, Invocation N D (rec i) f x ∧ x.input = s := by
  rcases schedule_spec s count links hi cur with ⟨k,u,_,_,ran,_⟩ | ⟨_,u,ran,_⟩
  · exact ⟨⟨s,u,_⟩,⟨⟨count,off,links,ran⟩,cur,flags⟩,rfl⟩
  · exact ⟨⟨s,u,_⟩,⟨⟨count,off,links,ran⟩,cur,flags⟩,rfl⟩

def clearFlag (D : Nat) (x : Call) : MSt :=
  {x.output with mem := upd x.output.mem (rec x.owner + D) 0}

def InPlace (D : Nat) : List Call → Call → Prop
  | [], _ => True
  | x :: xs, last => (xs.headD last).input = clearFlag D x ∧ InPlace D xs last

private theorem after_clear (a : Invocation N (4*N) ptr f x) (pick : x.Picks j) (hj : j < N) :
    ∃ y, Invocation N (4*N) (rec j) (upd f j 0) y ∧ y.input = clearFlag (4*N) x := by
  obtain ⟨_,ring,flags⟩ := isolated a.ok.links (.inl ⟨j,pick⟩)
  refine invoke hj _ ((register_frame a.ok.ran 0 (by decide)).trans a.ok.count)
    ((register_frame a.ok.ran 1 (by decide)).trans a.ok.off) ?_ ?_ ?_
  · intro t ht
    have ne : rec t + 3 ≠ rec x.owner + 4*N := by unfold rec; omega
    simp only [clearFlag,upd,ite_eq_right ne,ring t ht]
  · have ne : CUR ≠ rec x.owner + 4*N := by unfold rec CUR TT; omega
    simp only [clearFlag,upd,ite_eq_right ne,pick.cur]
  · intro t ht
    by_cases eq : t = j
    · simp [clearFlag,flag,pick.owner,upd,eq]
    have ne : rec t + 4*N ≠ rec j + 4*N := by unfold rec; omega
    simp only [clearFlag,flag,pick.owner,upd,ite_eq_right ne,ite_eq_right eq]
    exact (flags _ _).trans (a.flags t ht)

private theorem complete (hi : i < N) (hb : b ≤ N) (live : Inside N i b f)
    (a : Invocation N (4*N) (rec i) f x) :
    ∃ xs last, Drain N (4*N) i f xs last ∧ xs.headD last = x ∧ InPlace (4*N) xs last := by
  induction b using Nat.strongRecOn generalizing i f x with
  | ind b ih =>
    rcases a.result hi with ⟨k,hk,first,_,pick⟩ | ⟨_,_,idle⟩
    · obtain ⟨lt,next,_⟩ := live.advance hi hb a hk first
      have hj : candidate N i k < N := Nat.mod_lt _ (by omega)
      obtain ⟨y,ay,sy⟩ := after_clear a pick hj
      obtain ⟨xs,last,⟨run,stop⟩,head,clear⟩ := ih (b-(k+1)) (by omega) hj (by omega) next ay
      refine ⟨x::xs,last,⟨.step a pick.1 ?_,stop⟩,rfl,by rw [InPlace,head]; exact ⟨sy,clear⟩⟩
      rw [pick.cur,pick.owner]; exact run
    · exact ⟨[],x,⟨.stop a,idle.1⟩,rfl,trivial⟩

theorem drain_exists (hi : i < N) (s : MSt) (count : s.regs 0 = N) (off : s.regs 1 = 4*N)
    (links : Ring N s.mem) (cur : s.mem CUR = rec i)
    (flags : ∀ j, j < N → flag s.mem (4*N) j = f j) :
    ∃ xs last, Drain N (4*N) i f xs last ∧ (xs.headD last).input = s ∧ InPlace (4*N) xs last := by
  obtain ⟨x,a,eq⟩ := invoke hi s count off links cur flags
  obtain ⟨xs,last,run,head,clear⟩ := complete hi (Nat.le_refl N)
    (fun _ hj _ => mem_route.mpr (covers hi hj)) a
  exact ⟨xs,last,run,by rw [head,eq],clear⟩

/-- Concrete initial state witnessing every assignment of shadow flags. -/
def seed (N i : Nat) (f : Nat → Nat) : MSt :=
  ⟨fun | 0 => N | 1 => 4*N | _ => 0,
    fun a => if a = CUR then rec i else if a < TT + 4*N then
      rec (((a-TT)/4+1) % N) else f ((a-(TT+4*N))/4)⟩

theorem seed_drain (hi : i < N) (f : Nat → Nat) :
    ∃ xs last, Drain N (4*N) i f xs last ∧
      (xs.headD last).input = seed N i f ∧ InPlace (4*N) xs last := by
  refine drain_exists hi _ rfl rfl ?_ (by simp [seed]) ?_
  · intro t ht
    have lo : rec t + 3 ≠ CUR := by unfold rec TT CUR; omega
    have mid : rec t + 3 < TT + 4*N := by unfold rec; omega
    have idx : (rec t + 3 - TT) / 4 = t := by unfold rec; omega
    simp [seed,lo,mid,idx]
  · intro t ht
    have lo : rec t + 4*N ≠ CUR := by unfold rec TT CUR; omega
    have mid : ¬ rec t + 4*N < TT + 4*N := by unfold rec; omega
    have idx : (rec t + 4*N - (TT+4*N)) / 4 = t := by unfold rec; omega
    simp [flag,seed,lo,mid,idx]

end FormLang.Sys.KReady.Progress
