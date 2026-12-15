import FormLang.Sys.KReadyProgressRounds

/-!
# Optimal one-at-a-time dispatch

A competitor may choose any order, know all flags and even know the future.
Each dispatch names at most one owner (`none` spends one call without service).
This measures invocations, not CPU time or instructions of another scheduler.
-/
namespace FormLang.Sys.KReady.Progress
open Isa Kernel

variable {N D i : Nat} {f : Nat → Nat} {xs : List Call} {last : Call}

private theorem count_owners {owners : List Nat} (unique : owners.Nodup)
    (out : List (Option Nat)) (covered : ∀ j ∈ owners, some j ∈ out) :
    owners.length ≤ out.length := by
  have sub : owners ⊆ out.filterMap id := fun j hj =>
    List.mem_filterMap.mpr ⟨some j,covered j hj,rfl⟩
  exact Nat.le_trans (unique.length_le_of_subset sub) (List.length_filterMap_le _ _)

/-- On an all-ready instance no one-at-a-time scheduler can promise every
owner a selection in fewer than N calls. Repeats and idles are allowed. -/
theorem dispatch_lower (out : List (Option Nat)) (short : out.length < N) :
    ∃ j, j < N ∧ some j ∉ out := by
  apply Classical.byContradiction
  intro noneMissed
  have all : ∀ j ∈ List.range N, some j ∈ out := fun j hj =>
    Classical.byContradiction fun no => noneMissed ⟨j,List.mem_range.mp hj,no⟩
  have := count_owners List.nodup_range out all
  rw [List.length_range] at this
  omega

/-- The successful part is dispatch-optimal on **every** fixed snapshot.
The protocol's separate end-of-batch miss is not a successful dispatch. -/
theorem Drain.optimal (run : Drain N D i f xs last) (hi : i < N)
    (out : List (Option Nat)) (serve : ∀ j, j < N → f j ≠ 0 → some j ∈ out) :
    xs.length ≤ out.length := by
  rw [← List.length_map (f := Call.owner), (run.finished hi).ordered]
  apply count_owners (order_nodup hi f) out
  intro j hj
  obtain ⟨lt,nz⟩ := (mem_order hi).mp hj
  exact serve j lt nz

theorem wrap (hi : i < N) : candidate N i (N-1) = i := by
  unfold candidate
  rw [show i+(N-1)+1 = i+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hi]

theorem route_wrap (hi : i < N) : route N i N = route N i (N-1) ++ [i] := by
  rw [route_split (show N-1 < N by omega),wrap hi,show N-(N-1+1) = 0 by omega]
  rfl

theorem Drain.all_ready (run : Drain N D i f xs last) (hi : i < N)
    (all : ∀ j, j < N → f j ≠ 0) :
    xs.map Call.owner = route N i N ∧ xs.length = N ∧ probes xs = N ∧
    (cost xs).get .instr = 18*N ∧ last.output.mem CUR = rec i := by
  have fin := run.finished hi
  have b := run.1.bounds hi
  have orderEq : order N i f = route N i N := by
    apply List.filter_eq_self.mpr
    intro j hj
    obtain ⟨k,_,rfl⟩ := mem_route.mp hj
    exact bne_iff_ne.mpr (all _ (Nat.mod_lt _ (by omega)))
  have eq := fin.ordered.trans orderEq
  have len : xs.length = N := by rw [← List.length_map (f := Call.owner),eq]; simp [route]
  have ps := Nat.le_antisymm b.scan (len ▸ b.calls)
  refine ⟨eq,len,ps,?_,?_⟩
  · rw [b.charged,ps,len]; change 8*N + 10*N = 18*N; omega
  · rw [fin.cursor,orderEq,route_wrap hi]; simp

private theorem trim {ptr j : Nat} {ys : List Call} :
    (Window N D ptr (xs ++ ys) → Window N D ptr xs) ∧
    (Waiting D j (xs ++ ys) → Waiting D j xs) := by
  induction xs generalizing ptr with
  | nil => exact ⟨fun _ => .nil,fun _ => trivial⟩
  | cons x xs ih =>
    constructor
    · intro run
      cases run with | cons a cur tail => exact .cons a cur ((@ih _).1 tail)
    · exact fun w => ⟨w.1,fun skip => (@ih ptr).2 (w.2 skip)⟩

/-- A concrete Form ISA window attaining both bounds in `within_N`.
The initial current owner remains ready until its first selection, exactly
on the Nth call. Its return costs 18 N scheduler instructions in total. -/
theorem dispatch_tight (hi : i < N) :
    ∃ pre pick, Window N (4*N) (rec i) (pre ++ [pick]) ∧ Waiting (4*N) i (pre ++ [pick]) ∧
      pre.length + 1 = N ∧ (∀ x ∈ pre, ¬ x.Picks i) ∧ pick.Picks i ∧
      probes (pre ++ [pick]) = N ∧ (cost (pre ++ [pick])).get .instr = 18*N := by
  obtain ⟨xs,last,run,_,_⟩ := seed_drain hi (fun _ => 1)
  obtain ⟨eq,len,_,_,_⟩ := run.all_ready hi (fun _ _ => by decide)
  have window := run.1.window
  have waiting := run.1.waiting hi hi (by decide)
  have ltN : N-1 < N := by omega
  obtain ⟨pre,pick,post,shape,sel,skip,le,ps,cs⟩ := by_distance hi ltN (wrap hi) window waiting
    (by simp only [List.length_append,len,List.length_cons,List.length_nil]; omega)
  have lt : pre.length < N := by omega
  have nth : ((xs ++ [last]).map Call.owner)[pre.length]? = some i := by
    rw [shape,List.getElem?_map,List.getElem?_append_right (Nat.le_refl _)]
    simp [sel.owner]
  rw [List.map_append,eq,List.getElem?_append_left (by simpa [route] using lt),
    route,List.getElem?_map,List.getElem?_range lt] at nth
  have atLast := candidate_inj hi lt (show N-1 < N by omega)
    ((Option.some.inj nth).trans (wrap hi).symm)
  rw [shape,← List.singleton_append,← List.append_assoc] at window waiting
  have t := trim (xs := pre ++ [pick]) (ys := post) (N := N) (D := 4*N) (ptr := rec i) (j := i)
  refine ⟨pre,pick,t.1 window,t.2 waiting,by omega,skip,sel,by omega,?_⟩
  rw [cs]
  change 8*(N-1+1) + 10*(pre.length+1) = 18*N
  omega

/-- All 16 bits set in every batch simultaneously attains the resident
success, probe and instruction upper bounds, including the final misses. -/
theorem resident_tight (n : Nat) :
    ∃ rs, Rounds (rec 15) (List.replicate n 65535) rs (rec 15) ∧
      (rs.flatMap Round.calls).length = 17*n ∧ probes (rs.flatMap Round.hits) = 16*n ∧
      probes (rs.flatMap Round.calls) = 32*n ∧
      (cost (rs.flatMap Round.calls)).get .instr = 423*n := by
  have full : ∀ j, j < 16 → maskFlag 65535 j ≠ 0 := by
    intro j hj
    rw [maskFlag_ne,show 65535 = 2^16-1 by decide,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hj
  have exampleRun : ∃ rs, Rounds (rec 15) (List.replicate n 65535) rs (rec 15) ∧
      (rs.flatMap Round.hits).length = 16*n := by
    induction n with
    | zero => exact ⟨[],.nil,rfl⟩
    | succ n ih =>
      obtain ⟨rs,tr,len⟩ := ih
      have hi : 15 < 16 := by decide
      obtain ⟨ys,miss,run,_,_⟩ := seed_drain hi (maskFlag 65535)
      obtain ⟨_,count,_,_,cur⟩ := run.all_ready hi full
      rw [List.replicate_succ]
      refine ⟨⟨ys,miss⟩::rs,.cons ⟨by decide,by decide⟩ run.1 run.2 ?_,?_⟩
      · rw [cur]; exact tr
      · rw [List.flatMap_cons,List.length_append,len]
        change ys.length + 16*n = _
        omega
  obtain ⟨rs,tr,len⟩ := exampleRun
  have rep := tr.report (by decide)
  have calls := rep.calls; have hits := rep.hits; have scans := rep.scans
  have all := rep.probesAll; have inst := rep.instructions
  rw [List.length_replicate] at calls scans all inst
  exact ⟨rs,tr,by omega,by omega,by omega,by omega⟩

end FormLang.Sys.KReady.Progress
