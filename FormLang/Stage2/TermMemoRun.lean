import FormLang.Stage2.TermMemoInvariant

/-!
# Eliminate the rewrite memo by induction over returning calls

`Derives` has no table or continuations. `Run` reads and writes both in the
same RAM as the heap. A `Run` hit has no correctness premise. Its soundness
is proved by `Run.erase`, including hits nested under beta contractions.

Scope: successful, pointer-valid named-program paths. We do not bound fuel or
prove termination, typing, the cached free-index fold or canonical interning.
Non-beta interning may do arbitrary `Other` work but must return a pointer to
the requested triple. Unused `lift` at a beta step may be arbitrary. Like
`NamedScalar`, value arithmetic here uses Nat and saturating subtraction.
-/
namespace FormLang.Stage2.TermMemo

inductive Job where
  | rewrite (x : Key)
  | intern (tr : Triple)

inductive Choice where
  | ret (p : Nat)
  | tail (j : Job)
  | memo
  | store

def Job.valid (n : Nat) : Job → Prop
  | .rewrite x => x.Valid n
  | .intern tr => tr.tag = 4 → Ptr n tr.a

theorem Job.valid.mono {j n n'} (h : Job.valid n j) (le : n ≤ n') : Job.valid n' j := by
  cases j with
  | rewrite => exact Key.Valid.mono h le
  | intern => exact fun app => (h app).mono le

/-- Non-memo decisions at `rewrite`, `variable`, `insert` and `intern`.
An application of a lambda can enter a substitution instead of allocating. -/
def route (m : Mem) (lift : Nat) : Job → Choice
  | .rewrite x =>
    if m (x.node+5) ≤ x.cut then .ret x.node else
    if m x.node ≠ 1 then .memo else
    let a := m (x.node+1)
    if x.sub = 0 then .tail (.intern ⟨1, a+x.lift, 0⟩) else
    if a ≠ x.cut+1 then .tail (.intern ⟨1, a-1, 0⟩) else
    if x.cut = 0 then .ret x.sub else .tail (.rewrite ⟨x.sub, 0, 0, x.cut⟩)
  | .intern tr =>
    if tr.tag ≠ 4 then .store else
    if m tr.a ≠ 3 then .store else .tail (.rewrite ⟨m (tr.a+2), tr.b, 0, lift⟩)

theorem Old.route {s t j} (old : Old s t) (h : Job.valid s.len j) (lift) :
    route t.mem lift j = route s.mem lift j := by
  cases j with
  | rewrite x =>
    have hp := (show Key.Valid x s.len from h).node
    simp only [TermMemo.route, old.tag hp, old.same _ hp 5 (by decide), old.same _ hp 1 (by decide)]
  | intern tr =>
    by_cases app : tr.tag = 4
    · simp only [TermMemo.route, old.tag (h app), old.same _ (h app) 2 (by decide)]
    · simp [TermMemo.route, app]

/-- Interner contract is just a concrete readback, not a rewrite premise. -/
structure Row (s : World) (tr : Triple) (p : Nat) : Prop where
  ptr : Ptr s.len p
  tag : s.mem p = tr.tag
  a : s.mem (p+1) = tr.a
  b : s.mem (p+2) = tr.b

theorem Row.old {s t tr p} (row : Row s tr p) (h : Old s t) : Row t tr p :=
  ⟨row.ptr.mono h.grow, (h.tag row.ptr).trans row.tag,
    (h.same _ row.ptr 1 (by decide)).trans row.a, (h.same _ row.ptr 2 (by decide)).trans row.b⟩

def leftJob (m : Mem) (x : Key) : Job := .rewrite {x with node := m (x.node+1)}
def rightJob (m : Mem) (x : Key) : Job := .rewrite (rightKey x (m x.node) (m (x.node+2)))
def assemble (m : Mem) (x : Key) (a b : Nat) : Job := .intern ⟨m x.node, a, b⟩

/-- Cache-free finite derivations over the immutable rows of one heap.
The composite rule uses both original children, not the saved words. -/
inductive Derives (s : World) : Job → Nat → Prop where
  | ret {j lift r} : Job.valid s.len j → route s.mem lift j = .ret r → Ptr s.len r → Derives s j r
  | tail {j j' lift r} : Job.valid s.len j → route s.mem lift j = .tail j' → Derives s j' r →
      Derives s j r
  | store {tr lift r} : Job.valid s.len (.intern tr) → route s.mem lift (.intern tr) = .store →
      Row s tr r → Derives s (.intern tr) r
  | pair {x lift a b r} : Key.Valid x s.len → route s.mem lift (.rewrite x) = .memo →
      Derives s (leftJob s.mem x) a → Derives s (rightJob s.mem x) b →
      Derives s (assemble s.mem x a b) r → Derives s (.rewrite x) r

theorem Derives.ptr {s j r} (d : Derives s j r) : Ptr s.len r := by
  induction d with
  | ret _ _ p => exact p
  | store _ _ row => exact row.ptr
  | tail _ _ _ ih | pair _ _ _ _ _ _ _ ih => exact ih

theorem Derives.pair_old {s t x lift a b r} (old : Old s t) (valid : Key.Valid x s.len)
    (branch : route s.mem lift (.rewrite x) = .memo)
    (l : Derives t (leftJob s.mem x) a) (q : Derives t (rightJob s.mem x) b)
    (i : Derives t (assemble s.mem x a b) r) : Derives t (.rewrite x) r := by
  refine .pair (a := a) (b := b) (valid.mono old.grow)
    ((old.route (j := .rewrite x) valid lift).trans branch) ?_ ?_ ?_
  · rw [leftJob, old.same _ valid.node 1 (by decide)]; exact l
  · rw [rightJob, old.tag valid.node, old.same _ valid.node 2 (by decide)]; exact q
  · rw [assemble, old.tag valid.node]; exact i

theorem Derives.old {s t j r} (d : Derives s j r) (h : Old s t) : Derives t j r := by
  induction d with
  | ret v e p => exact .ret (v.mono h.grow) ((h.route v _).trans e) (p.mono h.grow)
  | store v e row => exact .store (v.mono h.grow) ((h.route v _).trans e) (row.old h)
  | tail v e _ ih => exact .tail (v.mono h.grow) ((h.route v _).trans e) ih
  | pair v e _ _ _ l q i => exact .pair_old h v e l q i

def Done (s : World) (x : Key) (r : Nat) := Derives s (.rewrite x) r

theorem done_stable : Stable Done := fun _ _ _ _ h _ _ d => Derives.old d h

def descend (s : World) (k : Nat) (x : Key) : World := {s with mem := save s.mem k x}
def advance (t : World) (k a : Nat) : World := {t with mem := leftDone t.mem (k+12) a}
def finish (v : World) (k r : Nat) : World := {v with mem := remember v.mem (k+6) r}

/-- Returning-call decomposition. `miss` does not assume the loaded
continuations, computed child requests or final cache stores are correct.
Even dispatch tests are proved forced on return, not required as premises. -/
inductive Run : Nat → World → Job → World → Nat → Prop where
  | ret {k s j lift r} : Job.valid s.len j → route s.mem lift j = .ret r → Ptr s.len r →
      Run k s j s r
  | tail {k s t j j' lift r} : Job.valid s.len j → route s.mem lift j = .tail j' →
      Run k s j' t r → Run k s j t r
  | store {k s t tr lift r} : Job.valid s.len (.intern tr) → route s.mem lift (.intern tr) = .store →
      Other k s t → Row t tr r → Run k s (.intern tr) t r
  | hit {k s x lift r} : Key.Valid x s.len → route s.mem lift (.rewrite x) = .memo →
      lookup s.mem x = some r → Run k s (.rewrite x) s r
  | miss {k s t u v x lift a b r} : Key.Valid x s.len → route s.mem lift (.rewrite x) = .memo →
      lookup s.mem x = none → Room k →
      Run (k+12) (descend s k x) (leftJob (descend s k x).mem x) t a →
      Run (k+9) (advance t k a) (.rewrite (resumeRight t.mem (k+12))) u b →
      Run (k+6) u (.intern (rightDone u.mem (k+9) b)) v r →
      Run k s (.rewrite x) (finish v k r) r

structure Post (k : Nat) (s : World) (j : Job) (t : World) (r : Nat) : Prop extends Progress k s t where
  cache : Sound Done t
  result : Derives t j r

private theorem post_miss {s t u v k x lift a b r}
    (valid : Key.Valid x s.len) (branch : route s.mem lift (.rewrite x) = .memo) (room : Room k)
    (l : Post (k+12) (descend s k x) (leftJob (descend s k x).mem x) t a)
    (q : Post (k+9) (advance t k a) (.rewrite (resumeRight t.mem (k+12))) u b)
    (i : Post (k+6) u (.intern (rightDone u.mem (k+9) b)) v r) :
    Post k s (.rewrite x) (finish v k r) r := by
  obtain ⟨_, right, _, triple, _, stores⟩ := nested_return b r room valid.node l.keeps q.keeps i.keeps
  have push := (Other.save room s x).toProgress
  have mid := (Other.left room t a).toProgress
  have tail := (mid.weaken (show k ≤ k+6 by omega)).trans
    ((q.toProgress.weaken (by omega)).trans (i.toProgress.weaken (by omega)))
  have pre := push.trans ((l.toProgress.weaken (by omega)).trans tail)
  have last := commit_progress (s := v) room valid.node r
  have dl := l.result.old tail.toOld
  change Derives v (leftJob (save s.mem k x) x) a at dl
  rw [leftJob, save_left _ room valid.node] at dl
  have dq := q.result.old i.toOld
  rw [right] at dq
  have di := i.result
  rw [triple] at di
  have done := Derives.pair_old pre.toOld valid branch dl dq di
  have ok := i.cache.commit done_stable (valid.mono pre.grow) i.result.ptr done
  rw [finish, stores]
  exact ⟨pre.trans last, ok, done.old last.toOld⟩

/-- A hit supplies a full cache-free derivation; a miss supplies one by
induction on the actual nested returns. No semantic assumption on scratch,
no hit oracle, no equality between lookup and a hypothetical ideal table. -/
theorem Run.erase {k s j t r} (run : Run k s j t r) (ok : Sound Done s) : Post k s j t r := by
  induction run with
  | ret v e p => exact ⟨.refl _ _, ok, .ret v e p⟩
  | tail v e _ ih =>
    have h := ih ok
    exact ⟨h.toProgress, h.cache, .tail (v.mono h.grow) ((h.toOld.route v _).trans e) h.result⟩
  | store v e ext row =>
    exact ⟨ext.toProgress, ok.other done_stable ext,
      .store (v.mono ext.grow) ((ext.toOld.route v _).trans e) row⟩
  | hit v _ hit => exact ⟨.refl _ _, ok, (ok.hit v.node hit).2.2⟩
  | miss v e _ room _ _ _ left right intern =>
    have l := left (ok.other done_stable (.save room _ _))
    have q := right (l.cache.other done_stable (.left room _ _))
    exact post_miss v e room l q (intern q.cache)

/-- A first call in a fresh frame, or immediately after reindexing the
relocated heap. There is no relation between the new and old addresses. -/
theorem Run.from_cold {k n m j t r} (run : Run k ⟨n, cold m⟩ j t r) :
    Derives t j r ∧ Sound Done t :=
  let h := run.erase (.cold ..)
  ⟨h.result, h.cache⟩

end FormLang.Stage2.TermMemo
