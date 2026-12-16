import FormLang.Stage2.TermHeapCheck

/-!
# Typed beta application, real miss stack and next hit

`(fun (X : Type) => (X → X)) Prop`. The body has the two different
indices 1 and 2. The second is substituted under a binder, so insertion
initiates a shift with a fresh cutoff. The miss allocates `Prop → Prop`
and publishes its address. The test starts at `apply` on a seven-row
layout, not at the beginning of the frame. The decoded state is itself
shown reachable from a raw wire prefix.
-/
namespace FormLang.Stage2.TermHeap.Beta
open TermMemo TermCompact TermKernel Isa

private def heads : Mem :=
  let m := upd (fun _ => 0) 100000 (addr 5)
  let m := upd m 100001 (addr 6)
  let m := upd m 100002 (addr 1)
  let m := upd m 100003 (addr 0)
  let m := upd m 9900 (addr 1)
  let m := upd m (link 1) (addr 0)
  let m := upd m 9901 (addr 3)
  let m := upd m (link 3) (addr 2)
  let m := upd m 75001 (addr 2)
  let m := upd m 75002 (addr 3)
  let m := upd m (addr 3+14010000+2) (addr 4)
  let m := upd m (addr 4+14010000+3) (addr 5)
  upd m (addr 0+14010000+2) (addr 6)

private def record (m : Mem) (i : Nat) (tr : Triple) (free : Nat) :=
  upd (put3 m (addr i) tr) (addr i+5) free

def arena : World :=
  let m := record heads 0 ⟨0,1,0⟩ 0
  let m := record m 1 ⟨0,0,0⟩ 0
  let m := record m 2 ⟨1,1,0⟩ 1
  let m := record m 3 ⟨1,2,0⟩ 2
  let m := record m 4 ⟨2,addr 2,addr 3⟩ 1
  let m := record m 5 ⟨3,addr 0,addr 4⟩ 0
  let m := record m 6 ⟨2,addr 0,addr 0⟩ 0
  ⟨7,m⟩

def before : State :=
  ⟨[],[],[⟨.sort 0,.sort 1⟩,⟨.lam (.sort 1) (.pi (.var 1) (.var 2)),.pi (.sort 1) (.sort 1)⟩]⟩

def after : State := ⟨[],[],[⟨.pi (.sort 0) (.sort 0),.sort 1⟩]⟩

theorem reachable : TermKernel.run 7 initial [0,1, 3,0, 1,1, 3,0, 1,2, 4,0, 5,0, 0,0] = .ok before := rfl

private theorem ptr (i : Nat) (lt : i < 7) : Ptr 7 (addr i) :=
  ⟨i,lt,by unfold capacity; omega,rfl⟩

private theorem heap : Heap arena := by
  apply Heap.of_rows (by decide)
  intro i hi
  change i < 7 at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨⟨by decide,rfl,by decide,by decide⟩,by decide,rfl⟩
  · exact ⟨⟨by decide,rfl,by decide,by decide⟩,by decide,rfl⟩
  · exact ⟨⟨by decide,rfl,by decide,by decide⟩,by decide,rfl⟩
  · exact ⟨⟨by decide,rfl,by decide,by decide⟩,by decide,rfl⟩
  · exact ⟨⟨by decide,⟨2,by decide,by decide,rfl⟩,⟨3,by decide,by decide,rfl⟩⟩,by decide,rfl⟩
  · exact ⟨⟨by decide,⟨0,by decide,by decide,rfl⟩,⟨4,by decide,by decide,rfl⟩⟩,by decide,rfl⟩
  · exact ⟨⟨by decide,⟨0,by decide,by decide,rfl⟩,⟨0,by decide,by decide,rfl⟩⟩,by decide,rfl⟩

private def Clean (m : Mem) := Chains ⟨7,m⟩ ∧ ∀ a, 2500100 ≤ a → a < 2598404 → m a = 0

private theorem Clean.add {m : Mem} {i : Nat} (h : Clean m) (lt : i < capacity) (tr free) :
    Clean (record m i tr free) := by
  constructor
  · intro p hp
    change IndexWord 7 p at hp
    have diff : p ≠ addr i := hp.apart lt 0 (by decide)
    change Node 7 (record m i tr free p)
    simp only [record,put3,upd,ite_eq_right (hp.apart lt 5 (by decide)),
      ite_eq_right (hp.apart lt 2 (by decide)),ite_eq_right (hp.apart lt 1 (by decide)),
      ite_eq_right diff]
    exact h.1 p hp
  · intro a lo hi
    simp only [record,put3,upd,addr,h.2 a lo hi]; grind

private theorem Clean.place {m : Mem} {p i : Nat} (h : Clean m) (lt : i < 7)
    (outside : p < 2500100 ∨ 2598404 ≤ p) : Clean (upd m p (addr i)) := by
  constructor
  · intro a ha
    change Node 7 (upd m p (addr i) a)
    rw [upd]; split
    · exact .inr (ptr i lt)
    · exact h.1 a ha
  · exact fun _ l r => (ite_eq_right (by omega)).trans (h.2 _ l r)

private theorem clean_heads : Clean heads := by
  unfold heads
  repeat' apply Clean.place _ (by decide) (by decide)
  exact ⟨fun _ _ => .inl rfl,fun _ _ _ => rfl⟩

private theorem ready : Ready arena 0 := by
  have clean : Clean arena.mem := by
    unfold arena
    repeat' first | exact clean_heads | apply Clean.add _ (by decide)
  refine ⟨heap,clean.1,?_⟩
  intro key r hp hit
  have bound := hp.aligned.range
  have zero := clean.2 (index key.node) bound.1 (by omega)
  simp [lookup,zero,show 0 ≠ key.node by have := hp.range; omega] at hit

theorem layout : Layout arena before 0 := by
  have a : Rep arena (addr 0) (.sort 1) := .sort ⟨ptr 0 (by decide),rfl,rfl,rfl⟩
  have p : Rep arena (addr 1) (.sort 0) := .sort ⟨ptr 1 (by decide),rfl,rfl,rfl⟩
  have i : Rep arena (addr 2) (.var 1) := .var ⟨ptr 2 (by decide),rfl,rfl,rfl⟩
  have j : Rep arena (addr 3) (.var 2) := .var ⟨ptr 3 (by decide),rfl,rfl,rfl⟩
  have body : Rep arena (addr 4) (.pi (.var 1) (.var 2)) := .pi (ptr 4 (by decide)) rfl i j
  have f : Rep arena (addr 5) (.lam (.sort 1) (.pi (.var 1) (.var 2))) :=
    .lam (ptr 5 (by decide)) rfl a body
  have t : Rep arena (addr 6) (.pi (.sort 1) (.sort 1)) := .pi (ptr 6 (by decide)) rfl a a
  exact ⟨ready,by decide,by decide,by decide,fun _ _ bad => (by cases bad),trivial,
    ⟨p,a⟩,⟨f,t⟩,trivial⟩

def query : Key := ⟨addr 4,addr 1,0,2⟩
private def start := put arena 1600000 4
private def down := descend start 1600001 query
private def right := advance down 1600001 (addr 1)
private def built := allocate right ⟨2,addr 1,addr 1⟩
private def solved := TermMemo.finish built 1600001 (addr 7)
private def typed := put (put solved 100000 (addr 7)) 1600000 0

def result := put typed 100001 (addr 0)

private theorem miss : Call 1600001 start (.rewrite query) solved (addr 7) 5 := by
  refine .miss (lift := 2) (a := addr 1) (b := addr 1) (t := down) (u := right) (v := built)
    (c := 1) (e := 2) (f := 1) rfl rfl (by decide) ?_ ?_ ?_
  · exact .ret (lift := 2) rfl
  · exact .tail (lift := 2) (j' := .rewrite ⟨addr 1,0,0,1⟩) rfl (by decide : 1 < 2^64)
      (.ret (lift := 1) rfl)
  · exact .allocate (lift := 1) rfl .endOfList (by decide : addr 7 < 16600000)

private theorem keyValid : query.Valid start.len :=
  ⟨ptr 4 (by decide),.inr (ptr 1 (by decide)),by decide,by decide⟩

private theorem returned : Returned 1600001 start (.rewrite query) solved (addr 7) 5 :=
  miss.returns (ready.put (.inr rfl) 4) keyValid (by decide) (by decide)

private theorem push {t : World} (post : Returned 1600001 start (.rewrite query) t (addr 7) 5)
    (path : Call 1600001 start (.rewrite query) t (addr 7) 5) :
    Push arena 100000 ⟨4,0,0,1⟩ (.intern ⟨4,addr 5,addr 1⟩)
      (put (put (put t 100000 (addr 7)) 1600000 0) 100001 (addr 0)) 7 := by
  let next := put (put t 100000 (addr 7)) 1600000 0
  refine .both (a := addr 7) (b := addr 0) (t := t) (u := next) (l := 6) (h := 1)
    (i := .rewrite ⟨addr 0,addr 1,0,1⟩) ?_ ?_ ?_
  · exact .tail (lift := 2) (j' := .rewrite query) rfl (by decide : 2 < 2^64) path
  · have code : TermMemo.dispatch t.mem 1600001 = 4 :=
      post.keeps 1600000 (by decide) (by decide)
    have ty : t.mem 100001 = addr 6 := post.low _ (.inr (by decide))
    have arg : t.mem 100002 = addr 1 := post.low _ (.inr (by decide))
    have body : t.mem (addr 6+2) = addr 0 := post.same _ (ptr 6 (by decide)) _ (by decide)
    rw [code]
    change some (Job.rewrite ⟨(put t 100000 (addr 7)).mem (t.mem 100001+2),t.mem 100002,0,1⟩) = _
    rw [ty,arg]
    exact congrArg (fun p => some (Job.rewrite ⟨p,addr 1,0,1⟩)) body
  · have zero : t.mem (addr 0+5) = 0 := post.same _ (ptr 0 (by decide)) _ (by decide)
    refine .ret (lift := 1) ?_
    rw [route,ite_eq_left (show next.mem (addr 0+5) ≤ 0 from Nat.le_of_eq zero)]

theorem application : Action arena (regs before) 6 0 result (regs after) 7 :=
  .app (p := 100000) (lift := 1) (by decide) rfl rfl rfl (by decide) (push returned miss)

/-- The type is looked up from the old stack, but the value is the newly
allocated eighth row, with the original stack prefix and context intact. -/
theorem normalized : Layout result after 7 ∧ after.Valid ∧ result.len = 8 ∧
    result.mem 100000 = addr 7 ∧ result.mem 100001 = addr 0 ∧
    Cells result 100000 ⟨.pi (.sort 0) (.sort 0),.sort 1⟩ := by
  obtain ⟨τ,ok,_,done,_⟩ := application.refines layout (by decide)
  have expected : step 7 before 6 0 = some after := rfl
  have valid := (step_sound (run_sound initial_valid reachable).valid ok).valid
  change step 7 before 6 0 = some τ at ok
  rw [expected] at ok
  cases ok
  exact ⟨done,valid,rfl,rfl,rfl,done.stack.1⟩

theorem published : lookup result.mem query = some (addr 7) := by
  have write := returned.remembered (paid_done (ready.put (.inr rfl) 4).memo) (lift := 2) rfl
  rw [lookup_congr (m := solved.mem)]
  · exact write
  · intro a lo _
    have base := keyValid.node.aligned.range
    simp only [result,typed,put,upd]; grind

/-- A single-unit hit reuses the five-unit miss. Changing only the spare
lift register is instead a miss, even though it does not affect meaning. -/
theorem replayed : Call 1600001 result (.rewrite query) result (addr 7) 1 ∧
    Returned 1600001 result (.rewrite query) result (addr 7) 8 ∧
    lookup result.mem {query with lift := 1} = none := by
  have old : Old start result := returned.toOld.trans
    ((put_old _ _ (by decide : 100000 < 2600000)).trans
      ((put_old _ _ (by decide : 1600000 < 2600000)).trans
        (put_old _ _ (by decide : 100001 < 2600000))))
  have go : route result.mem 2 (.rewrite query) = .memo :=
    (old.route (j := .rewrite query) keyValid 2).trans rfl
  have call : Call 1600001 result (.rewrite query) result (addr 7) 1 := .hit go published
  refine ⟨call,call.returns normalized.1.ready (keyValid.mono old.grow) (by decide) (by decide),?_⟩
  rw [lookup_eq]
  apply ite_eq_right
  intro eq
  have diff := (hit_iff.mp published).1.symm.trans eq
  exact (by decide : 2 ≠ 1) (congrArg Key.lift diff)

end FormLang.Stage2.TermHeap.Beta
