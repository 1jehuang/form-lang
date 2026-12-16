import FormLang.Stage2.TermHeapRoute

/-!
# Returning calls with concrete writes and charges

This is a refinement of `TermMemo.Run`, not an assumption of such a run.
`Call` records the branch tests and the named program's reads and writes.
The last index counts `intern`, `rewrite` and `next` charges. An input
`Admissible` job suffices: no per-child address, result pointer, successful
kernel computation, `Fresh` row or frame property appears in the trace.
`Fits` exposes the remaining scalar bound on tail-call arithmetic. We
allow arbitrary unused lift values in beta mode, as `TermMemo.route` does.
-/
namespace FormLang.Stage2.TermHeap
open TermMemo Isa

/-- `elapsed` upper-bounds the height of every expanded memo derivation.
It need not bound the total size of any of the represented terms. -/
structure Ready (s : World) (elapsed : Nat) : Prop where
  heap : Heap s
  chains : Chains s
  memo : Sound (Paid elapsed) s

def boot (m : Mem) : World := ⟨0,cold (upd (upd (upd m 9902 9800000) 9900 0) 9901 0)⟩

def put (s : World) (p x : Nat) : World := {s with mem := upd s.mem p x}

section
variable {s t u v : World} {k r d e p : Nat} {x : Key}

theorem Ready.boot (m : Mem) : Ready (boot m) 0 := by
  refine ⟨Heap.empty _,Chains.empty ?_ ?_,Sound.cold ..⟩
  all_goals rw [cold_frame _ (by decide)]; rfl

theorem Ready.mono (h : Ready s d) (le : d ≤ e) : Ready s e :=
  ⟨h.heap,h.chains,paid_mono h.memo le⟩

private theorem Ready.same (h : Ready s d) (same : Other k s t) (len : t.len = s.len)
    (idx : ∀ a, IndexWord s.len a → t.mem a = s.mem a) : Ready t d :=
  ⟨h.heap.same same.toOld len,h.chains.same len idx,h.memo.other (paid_stable _) same⟩

theorem put_old (s : World) (v : Nat) (lo : p < 2600000) : Old s (put s p v) :=
  .below fun _ hi => ite_eq_right (by omega)

theorem Ready.put (h : Ready s d) (lo : Low p ∨ p = 1600000) (v) : Ready (put s p v) d := by
  unfold Low at lo
  have ext : Other 1600000 s (TermHeap.put s p v) :=
    ⟨⟨put_old s v (by omega),fun _ _ _ => by omega⟩,fun _ _ _ => ite_eq_right (by omega)⟩
  exact h.same ext rfl (fun _ i => ite_eq_right (by have := i.range; omega))

private theorem Ready.descend (h : Ready s d) (room : Room k) (x) : Ready (descend s k x) d := by
  have base := room.base
  have := room.bound
  exact h.same (Other.save room s x) rfl fun _ i => save_frame _ _ (by have := i.range; omega)

private theorem Ready.advance (h : Ready t d) (room : Room k) (a) : Ready (advance t k a) d := by
  have base := room.base
  have := room.bound
  exact h.same (Other.left room t a) rfl fun _ i => left_frame _ _ (by have := i.range; omega)

private theorem Ready.publish (h : Ready v d) (room : Room k) (ok : x.Valid v.len)
    (done : Budget v d (.rewrite x) r) : Ready (commit v x r) d := by
  have prog := commit_progress (s := v) room ok.node r
  have := ok.node.aligned.range
  exact ⟨h.heap.same prog.toOld rfl,
    h.chains.same rfl (fun _ i => store5_frame _ _ _ (by have := i.range; omega)),
    h.memo.commit (paid_stable _) ok done.erase.ptr done⟩
end

/-- All control inputs here are RAM tests. The `miss` frames are read
back in the *returned* memories, not restored from mathematical keys. -/
inductive Call : Nat → World → Job → World → Nat → Nat → Prop where
  | ret {k} {s : World} {j lift r} : route s.mem lift j = .ret r → Call k s j s r 1
  | tail {k} {s : World} {j lift j' u r c} : route s.mem lift j = .tail j' → Fits j' →
      Call k s j' u r c → Call k s j u r (c+1)
  | found {k} {s : World} {tr lift r c} : route s.mem lift (.intern tr) = .store →
      Search s.mem tr (first s tr) r c → r ≠ 0 →
      Call k s (.intern tr) (found s tr r) r (c+1)
  | allocate {k} {s : World} {tr lift c} : route s.mem lift (.intern tr) = .store →
      Search s.mem tr (first s tr) 0 c → addr s.len < 16600000 →
      Call k s (.intern tr) (allocate s tr) (addr s.len) (c+1)
  | hit {k} {s : World} {x lift r} : route s.mem lift (.rewrite x) = .memo → lookup s.mem x = some r →
      Call k s (.rewrite x) s r 1
  | miss {k} {s t u v : World} {x lift a b r c e f} : route s.mem lift (.rewrite x) = .memo →
      lookup s.mem x = none → k < 2499994 →
      Call (k+12) (descend s k x) (leftJob (descend s k x).mem x) t a c →
      Call (k+9) (advance t k a) (.rewrite (resumeRight t.mem (k+12))) u b e →
      Call (k+6) u (.intern (rightDone u.mem (k+9) b)) v r f →
      Call k s (.rewrite x) (finish v k r) r (c+e+f+1)

variable {s t u v : World} {k r lift a b d e f c : Nat} {x : Key} {tr : Triple} {j : Job}

structure Returned (k : Nat) (s : World) (j : Job) (u : World) (r d : Nat) : Prop
    extends TermMemo.Progress k s u where
  path : Run k s j u r
  ready : Ready u d
  low : LowSame s u
  result : Budget u d j r

private theorem Installed.returned (op : Installed k s tr u r) (ready : Ready s d)
    (args : Admissible s.len (.intern tr)) (go : route s.mem lift (.intern tr) = .store)
    (chains : Chains u) (frame : LowSame s u) (c) :
    Returned k s (.intern tr) u r (d+(c+1)) := by
  have later := ready.mono (show d ≤ d+(c+1) by omega)
  exact ⟨op.toProgress,op.run args go,
    ⟨op.heap,chains,later.memo.other (paid_stable _) op.toOther⟩,frame,
    .store (args.valid.mono op.grow) ((op.toOld.route args.valid _).trans go) op.row⟩

private theorem returned_miss (valid : x.Valid s.len)
    (go : route s.mem lift (.rewrite x) = .memo) (miss : lookup s.mem x = none) (room : Room k)
    (l : Returned (k+12) (descend s k x) (leftJob (descend s k x).mem x) t a (d+c))
    (q : Returned (k+9) (advance t k a) (.rewrite (resumeRight t.mem (k+12))) u b (d+c+e))
    (i : Returned (k+6) u (.intern (rightDone u.mem (k+9) b)) v r (d+c+e+f)) :
    Returned k s (.rewrite x) (finish v k r) r (d+(c+e+f+1)) := by
  obtain ⟨_,right,_,triple,_,stores⟩ := nested_return b r room valid.node l.keeps q.keeps i.keeps
  have push := (Other.save room s x).toProgress
  have mid := (Other.left room t a).toProgress
  have tail := (mid.weaken (show k ≤ k+6 by omega)).trans
    ((q.toProgress.weaken (by omega)).trans (i.toProgress.weaken (by omega)))
  have pre := push.trans ((l.toProgress.weaken (by omega)).trans tail)
  have left := l.result.old tail.toOld
  change Budget v _ (leftJob (save s.mem k x) x) a at left
  rw [leftJob,save_left _ room valid.node] at left
  have rhs := q.result.old i.toOld
  rw [right] at rhs
  have join := i.result
  rw [triple] at join
  have done : Budget v (d+c+e+f+1) (.rewrite x) r :=
    .pair_old pre.toOld valid go (left.weaken (by omega)) (rhs.weaken (by omega)) join
  have last := commit_progress (s := v) room valid.node r
  have path := Run.miss valid go miss room l.path q.path i.path
  rw [show d+(c+e+f+1) = d+c+e+f+1 by omega]
  have published := (i.ready.mono (Nat.le_succ _)).publish room (valid.mono pre.grow) done
  rw [finish,stores] at path ⊢
  refine ⟨pre.trans last,path,published,?_,done.old last.toOld⟩
  have base := room.base
  have bound := valid.node.aligned.range
  intro z hz
  have lo : z < 1600000 := by unfold Low at hz; omega
  exact (store5_frame _ _ _ (by omega)).trans ((i.low z hz).trans ((q.low z hz).trans
    ((left_frame _ _ (by omega)).trans ((l.low z hz).trans (save_frame _ _ (by omega))))))

/-- The only entry conditions are the caller's continuation bound and
admissibility of the *initial* job, plus the maintained frame invariant. -/
theorem Call.returns (path : Call k s j u r c) (ready : Ready s d)
    (ok : Admissible s.len j) (base : 1600000 ≤ k) (top : k ≤ 2500100) :
    Returned k s j u r (d+c) := by
  induction path generalizing d with
  | ret go =>
    have ptr := ok.ret go
    exact ⟨.refl ..,.ret ok.job go ptr,ready.mono (Nat.le_succ _),fun _ _ => rfl,.ret ok.job go ptr⟩
  | tail go fits _ ih =>
    have post := ih ready (ok.tail ready.heap go fits) base top
    exact ⟨post.toProgress,.tail ok.job go post.path,post.ready.mono (Nat.le_succ _),post.low,
      .tail (ok.job.mono post.grow) ((post.toOld.route ok.job _).trans go) post.result⟩
  | found go search nz =>
    have hit := search.row ready.chains ok nz
    exact (found_spec ready.heap top hit).returned ready ok go
      (ready.chains.found hit.ptr _) (found_low _ _ _) _
  | allocate go _ space =>
    exact (allocate_spec ready.heap top space ok go).returned ready ok go
      (ready.chains.allocate ok space) (allocate_low ok ready.heap.cap) _
  | hit go hit =>
    have prev := (ready.memo.hit (Key.Valid.node ok) hit).2.2
    exact ⟨.refl ..,.hit ok go hit,ready.mono (Nat.le_succ _),fun _ _ => rfl,
      Budget.weaken prev (Nat.le_succ _)⟩
  | @miss k s t u v x lift a b r c e f go miss guard _ _ _ left right intern =>
    have room : Room k := ⟨base,guard⟩
    have bound := room.bound
    change x.Valid s.len at ok
    have args := pair_args ready.heap ok go
    have input : Admissible (descend s k x).len (leftJob (descend s k x).mem x) := by
      rw [descend,leftJob]; dsimp only; rw [save_left _ room ok.node]; exact args.left
    have l := left (ready.descend room x) input (by omega) (by omega)
    obtain ⟨_,tag,rhs⟩ := left_restore room ok.node l.keeps
    have next : Admissible (advance t k a).len (.rewrite (resumeRight t.mem (k+12))) := by
      rw [rhs]; exact args.right.mono l.grow
    have q := right (l.ready.advance room a) next (by omega) (by omega)
    have eq := (right_restore b room q.keeps).2
    rw [tag] at eq
    have build : Admissible u.len (.intern (rightDone u.mem (k+9) b)) := by
      rw [eq]; exact args.join (l.result.erase.ptr.mono q.grow) q.result.erase.ptr
    have i := intern q.ready build (by omega) (by omega)
    exact returned_miss ok go miss room l q i

/-- The queried key really is present after a `hit` or `remember`. No
non-collision premise for any nested call. Only the outer dispatch is
required to take the memo branch rather than skip or visit a variable. -/
theorem Returned.remembered (post : Returned k s (.rewrite x) u r d)
    (memo : Sound Done s) (go : route s.mem lift (.rewrite x) = .memo) :
    lookup u.mem x = some r := by
  cases post.path with
  | ret _ via _ | tail _ via _ =>
    have impossible := go.symm.trans via
    contradiction
  | hit _ _ eq => exact eq
  | @miss k s t u v x _ a b r valid _ _ room left right join =>
    have l := left.erase (memo.other done_stable (Other.save room _ _))
    have q := right.erase (l.cache.other done_stable (Other.left room _ _))
    have i := join.erase q.cache
    obtain ⟨_,_,_,_,_,writes⟩ := nested_return b r room valid.node l.keeps q.keeps i.keeps
    rw [finish,writes]
    simp only [lookup_publish valid.node valid.node,ite_true]

end FormLang.Stage2.TermHeap
