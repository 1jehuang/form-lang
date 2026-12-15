import FormLang.Sys.KReadyProgressOptimal

/-!
# Selection probes, including a wrapped hit and a miss

Competitors for one call are deterministic adaptive trees that read one
independent readiness cell per query. They must return the first nonzero
owner in the supplied cyclic order, or `none` if there is none, for **all**
assignments. Computation between queries is free. No packed mask, cached
summary, or promise of a hit is supplied. This is a flag-probe lower bound,
not an instruction lower bound for other programs or for a whole batch that
could reuse information. `Invocation.scan_optimal` connects the query count
to the exact Form ISA execution and costs of the real scheduler.
-/
namespace FormLang.Sys.KReady.Progress
open Isa Kernel

inductive Query where
  | done (result : Option Nat)
  | read (owner : Nat) (next : Nat → Query)

namespace Query

def run (f : Nat → Nat) : Query → Option Nat × List Nat
  | .done result => (result, [])
  | .read j next =>
    let r := (next (f j)).run f
    (r.1, j :: r.2)

def Correct (q : Query) (path : List Nat) :=
  ∀ f : Nat → Nat, (q.run f).1 = path.find? (fun j => f j != 0)

/-- The comparison witness, with the visitation order fixed before the call. -/
def scan : List Nat → Query
  | [] => .done none
  | j :: js => .read j fun v => if v = 0 then scan js else .done (some j)

variable {path : List Nat} {f : Nat → Nat} {j : Nat}

theorem scan_correct (path : List Nat) : (scan path).Correct path := by
  intro f
  induction path with
  | nil => rfl
  | cons a as ih => by_cases z : f a = 0 <;> simp [scan,run,z,ih]

private theorem reads (path : List Nat) (f : Nat → Nat) :
    ((scan path).run f).2.Sublist path := by
  induction path with
  | nil => exact .slnil
  | cons a as ih =>
    by_cases z : f a = 0
    · simpa [scan,run,z] using List.Sublist.cons_cons a ih
    · simp [scan,run,z]

private theorem avoid (absent : j ∉ path) (f : Nat → Nat) :
    ((scan path).run f).1 ≠ some j := by
  rw [scan_correct]
  exact fun eq => absent (List.mem_of_find?_eq_some eq)

/-- Any flag consulted by the ordinary scan has a single-cell change that
alters the answer. This includes the positive cell on a successful call. -/
private theorem sensitive (unique : path.Nodup) (mem : j ∈ ((scan path).run f).2) :
    ∃ v, ((scan path).run (upd f j v)).1 ≠ ((scan path).run f).1 := by
  induction path with
  | nil => simp [scan,run] at mem
  | cons a as ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp unique
    by_cases eq : j = a
    · subst j
      by_cases z : f a = 0
      · exact ⟨1,by simpa [scan,run,z,upd] using Ne.symm (avoid absent f)⟩
      · exact ⟨0,by simpa [scan,run,z,upd] using avoid absent (upd f a 0)⟩
    by_cases z : f a = 0
    · obtain ⟨v,diff⟩ := ih nd (by simpa [scan,run,z,eq] using mem)
      have same : upd f j v a = 0 := by simp [upd,Ne.symm eq,z]
      exact ⟨v,by simpa [scan,run,z,same] using diff⟩
    · simp [scan,run,z,eq] at mem

private theorem replay (q : Query) (f g : Nat → Nat)
    (same : ∀ j ∈ (q.run f).2, g j = f j) : q.run g = q.run f := by
  induction q with
  | done => rfl
  | read j next ih =>
    simp only [run,List.forall_mem_cons] at same
    simp only [run,same.1,ih (f j) same.2]

/-- Pointwise optimum, not just a worst-case adversary. -/
theorem lower (unique : path.Nodup) (f : Nat → Nat) {q : Query} (ok : q.Correct path) :
    ((scan path).run f).2.length ≤ (q.run f).2.length := by
  apply ((reads path f).nodup unique).length_le_of_subset
  intro j hj
  obtain ⟨v,diff⟩ := sensitive unique hj
  apply Classical.byContradiction
  intro omitted
  have same := replay q f (upd f j v) fun t ht => by
    have ne : t ≠ j := fun eq => omitted (eq ▸ ht)
    simp [upd,ne]
  apply diff
  rw [scan_correct,scan_correct,← ok,← ok,same]

theorem hit {pre post : List Nat} (past : ∀ a ∈ pre, f a = 0) (nz : f j ≠ 0) :
    (scan (pre ++ j :: post)).run f = (some j,pre ++ [j]) := by
  induction pre with
  | nil => simp [scan,run,nz]
  | cons a as ih =>
    obtain ⟨z,rest⟩ := List.forall_mem_cons.mp past
    simp [scan,run,z,ih rest]

theorem miss (empty : ∀ a ∈ path, f a = 0) : (scan path).run f = (none,path) := by
  induction path with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨z,rest⟩ := List.forall_mem_cons.mp empty
    simp [scan,run,z,ih rest]

end Query

variable {N D i : Nat} {f : Nat → Nat} {x : Call}

theorem Invocation.scan_optimal (a : Invocation N D (Kernel.rec i) f x) (hi : i < N) :
    let ref := (Query.scan (route N i N)).run f
    x.probes = ref.2.length ∧
    (∀ q : Query, q.Correct (route N i N) → x.probes ≤ (q.run f).2.length) ∧
    ((ref.1 = some x.owner ∧ x.Picks x.owner ∧ 1 ≤ x.probes ∧ x.probes ≤ N ∧
        x.cost.get .instr = 8*x.probes + 10) ∨
      (ref.1 = none ∧ Idle x.input x.output ∧ x.probes = N ∧ x.cost.get .instr = 8*N + 7)) := by
  dsimp only
  have bound := fun (q : Query) (ok : q.Correct (route N i N)) =>
    Query.lower (route_nodup hi (Nat.le_refl N)) f ok
  rcases a.result hi with ⟨k,hk,first,c,pick⟩ | ⟨empty,c,idle⟩
  · have ready : f (candidate N i k) ≠ 0 := by
      rw [← a.flags (candidate N i k) (Nat.mod_lt _ (by omega))]; exact first.1
    have past : ∀ j ∈ route N i k, f j = 0 := by
      intro j hj
      obtain ⟨t,lt,rfl⟩ := mem_route.mp hj
      rw [← a.flags (candidate N i t) (Nat.mod_lt _ (by omega)),first.2 _ lt]
    have eq : (Query.scan (route N i N)).run f =
        (some (candidate N i k),route N i k ++ [candidate N i k]) := by
      rw [route_split hk]; exact Query.hit past ready
    have len : x.probes = ((Query.scan (route N i N)).run f).2.length := by
      rw [eq]; simp [route,Call.hit_probes c]
    refine ⟨len,by rw [len]; exact bound,.inl ?_⟩
    rw [pick.owner,eq,Call.hit_probes c,c]
    exact ⟨rfl,pick,by omega,hk,by change 8*k+18 = _; omega⟩
  · have eq : (Query.scan (route N i N)).run f = (none,route N i N) := by
      apply Query.miss
      intro j hj
      obtain ⟨_,_,rfl⟩ := mem_route.mp hj
      exact empty _ (Nat.mod_lt _ (by omega))
    have len : x.probes = ((Query.scan (route N i N)).run f).2.length := by
      rw [eq]; simp [route,Call.miss_probes c]
    exact ⟨len,by rw [len]; exact bound,.inr ⟨by rw [eq],idle,Call.miss_probes c,by rw [c]; rfl⟩⟩

/-- Only the current owner is ready. A complete wrap is unavoidable on the
hit, then the real cleared state forces a full miss, with no cursor change. -/
theorem wrap_and_miss (hi : i < N) :
    ∃ x last, Drain N (4*N) i (fun j => if j = i then 1 else 0) [x] last ∧
      last.input = clearFlag (4*N) x ∧ x.Picks i ∧ x.probes = N ∧
      x.cost.get .instr = 8*N+10 ∧ Idle last.input last.output ∧
      last.probes = N ∧ last.cost.get .instr = 8*N+7 ∧ last.output.mem CUR = rec i := by
  let only := fun j => if j = i then 1 else 0
  obtain ⟨xs,last,run,_,clear⟩ := seed_drain hi only
  have prior : (route N i (N-1)).filter (fun j => only j != 0) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    obtain ⟨t,lt,rfl⟩ := mem_route.mp hj
    have ne : candidate N i t ≠ i := fun eq =>
      Nat.ne_of_lt lt (candidate_inj hi (by omega) (by omega) (eq.trans (wrap hi).symm))
    simp [only,ne]
  have ord : order N i only = [i] := by
    rw [order,route_wrap hi,List.filter_append,prior]
    simp [only]
  have fin := run.finished hi
  have len : xs.length = 1 := by rw [← List.length_map (f := Call.owner),fin.ordered,ord]; rfl
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp len
  have a : Invocation N (4*N) (rec i) only x := by
    cases run.1 with | step a _ _ => exact a
  rcases a.result hi with ⟨k,hk,first,c,pick⟩ | ⟨empty,_⟩
  · have eq : candidate N i k = i := by
      have ready := first.1
      rw [a.flags (candidate N i k) (Nat.mod_lt _ (by omega))] at ready
      apply Classical.byContradiction
      intro ne
      simp [only,ne] at ready
    have offset := candidate_inj hi hk (by omega) (eq.trans (wrap hi).symm)
    rw [eq] at pick
    exact ⟨x,last,run,clear.1,pick,by rw [Call.hit_probes c]; omega,
      by rw [c]; change 8*k + 18 = _; omega,fin.miss,Call.miss_probes fin.charged,
      by rw [fin.charged]; rfl,by rw [fin.cursor,ord]; rfl⟩
  · have := empty i hi; simp [only] at this

end FormLang.Sys.KReady.Progress
