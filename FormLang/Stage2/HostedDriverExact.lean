import FormLang.Stage2.HostedDriver

/-! Converse gates for the actual checked driver. A path may be any finite
prefix, including one that continues beyond a test. To rule out a later
silent visit to the opposite cut, use unique label resolution and the next
port barriers. No assumption that either reporting path terminates is needed. -/
namespace FormLang.Stage2.HostedDriver
open NamedControl (Cmd labels label_mem)
open HostPort (Step SafeHead)

private theorem distinct : (labels B.entry).Nodup := by decide +kernel

/-- The first occurrence is canonical because earlier declarations do not
include the queried name. -/
private theorem first_label {x : NamedParse.Bytes} {pre post : Code}
    (atLabel : B.entry = pre ++ .label x :: post) :
    B.entry.dropWhile (fun c => c.binds != some x) = .label x :: post := by
  have d := distinct
  rw [atLabel, NamedControl.labels, List.filterMap_append, List.nodup_append] at d
  have fresh : x ∉ labels pre := fun mem =>
    d.2.2 x mem x (List.mem_filterMap.mpr ⟨_, .head _, rfl⟩) rfl
  rw [atLabel]
  clear d atLabel
  induction pre with
  | nil => simp [Cmd.binds]
  | cons c cs ih =>
    have miss : c.binds ≠ some x := fun eq => fresh (List.mem_filterMap.mpr ⟨_, .head _, eq⟩)
    have tail : x ∉ labels cs := fun mem =>
      fresh (label_mem.mpr (List.Mem.tail _ (label_mem.mp mem)))
    simp [miss, ih tail]

variable {p q r : Code} {s t u : St}

private theorem unique {x : NamedParse.Bytes} {pre pre' : Code}
    (a : B.entry = pre ++ .label x :: p) (b : B.entry = pre' ++ .label x :: q) : p = q :=
  (List.cons.inj ((first_label a).symm.trans (first_label b))).2

private theorem silent_unique (a : Step B.entry p s q t []) (b : Step B.entry p s r u []) :
    q = r ∧ t = u := by
  cases a <;> cases b <;> try exact ⟨rfl, rfl⟩
  all_goals first | exact ⟨unique (by assumption) (by assumption), rfl⟩ | grind

private theorem advance (ne : p ≠ q) (path : Run p s q t []) :
    ∃ r u, Step B.entry p s r u [] ∧ SafeHead p s ∧ Run r u q t [] := by
  generalize he : ([] : List Event) = es at path
  cases path with
  | refl => exact False.elim (ne rfl)
  | step head safe tail =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp he.symm
    exact ⟨_, _, head, safe, tail⟩

/-- Every silent continuation avoids every cursor marked by `stop`. -/
private def Avoid (p : Code) (s : St) (stop : Code → Bool) : Prop :=
  ∀ q t, stop q = true → ¬ Run p s q t []

namespace Avoid
variable {stop : Code → Bool}

private theorem step (head : Step B.entry p s r u []) (tail : Avoid r u stop)
    (away : stop p = false := by rfl) : Avoid p s stop := by
  intro q t hit path
  obtain ⟨_, _, next, _, rest⟩ := advance (fun eq => by rw [eq, hit] at away; contradiction) path
  obtain ⟨rfl, rfl⟩ := silent_unique head next
  exact tail _ _ hit rest

private theorem branch {a : NamedControl.Test 20} {l : Label}
    (yes : Avoid l.cursor s stop) (no : Avoid p s stop)
    (away : stop (.branch a l.bytes :: p) = false := by rfl) :
    Avoid (.branch a l.bytes :: p) s stop := by
  cases h : a.holds s with
  | false => exact step (.no h) no away
  | true => exact step (.yes l.anchor h) yes away

private theorem port {e : NamedScalar.Expr 20 true}
    (away : stop (.scalar (.store (.lit 9999) e) :: p) = false := by rfl) :
    Avoid (.scalar (.store (.lit 9999) e) :: p) s stop := by
  intro q t hit path
  obtain ⟨_, _, next, _⟩ := advance (fun eq => by rw [eq, hit] at away; contradiction) path
  cases next with
  | store off => exact off rfl

private theorem slot {k : Fin (2^64)} {e : NamedScalar.Expr 20 true}
    (tail : Avoid p (store s k.val (e.eval s)) stop)
    (off : k.val ≠ 9999 := by exact of_decide_eq_true rfl)
    (away : stop (.scalar (.store (.lit k) e) :: p) = false := by rfl) :
    Avoid (.scalar (.store (.lit k) e) :: p) s stop :=
  step (.store (addr := .lit k) (s := s) off) tail away

end Avoid

/- Deliberately overapproximate the three target cursors by their heads.
`fail` assigns `log`, `publish` sets the file mode, and `after_266` tests
the saved mode. Avoiding these heads excludes the entire corresponding cut. -/
private def failHead : Code → Bool
  | .scalar (.assign i _) :: _ => i == R.log
  | _ => false

private def passHead : Code → Bool
  | .scalar (.store (.lit k) _) :: _ => k.val == 50000
  | .branch ⟨.reg i, _, _⟩ _ :: _ => i == R.mode
  | _ => false

/-- All ways out of `fail` encounter a port before another success cut,
including the two special term/logic diagnostic prefixes. -/
private theorem report (s : St) : Avoid B.fail s passHead := by
  have pre (t : St) : Avoid B.prefix t passHead := Avoid.slot (Avoid.slot Avoid.port)
  refine Avoid.step .assign ?_
  refine Avoid.branch (l := .term_error) (Avoid.step .assign (Avoid.step .label (pre _))) ?_
  refine Avoid.branch (l := .single) ?_
    (Avoid.step .assign (Avoid.step (.jump Label.prefix.anchor) (pre _)))
  exact Avoid.step .assign (Avoid.step .label (Avoid.slot (Avoid.slot Avoid.port)))

/-- Even an unterminated source string cannot return to `fail` silently.
Each further scan costs a word of the checked address space. -/
private theorem scan (s : St) (n : Nat) (cap : 33554432 ≤ s.regs R.p + n) :
    Avoid B.scan_source s failHead := by
  induction n generalizing s with
  | zero =>
    intro q t hit path
    have ne : B.scan_source ≠ q := by
      intro eq
      rw [← eq] at hit
      contradiction
    obtain ⟨_, _, _, safe, _⟩ := advance ne path
    have rd : s.regs R.p < 33554432 := safe.1.2
    omega
  | succ n ih =>
    refine Avoid.branch (l := .arrow) (Avoid.slot Avoid.port) ?_
    refine Avoid.step .assign (Avoid.step (.jump Label.scan_source.anchor) ?_)
    apply ih
    change 33554432 ≤ s.regs R.p + 1 + n
    omega

private theorem after_success (s : St) (mode : s.regs R.mode = 3) :
    Avoid B.after_266 s failHead := by
  have not5 : s.regs R.mode ≠ 5 := by omega
  have not4 : s.regs R.mode ≠ 4 := by omega
  refine Avoid.step (.no (decide_eq_false not5)) (Avoid.step (.no (decide_eq_false not4)) ?_)
  refine Avoid.slot (Avoid.step .assign (Avoid.step .label ?_))
  exact scan _ 33554432 (Nat.le_add_left ..)

variable {compiler file : Mem}

private theorem accepted (s : St) (ref : s.regs R.ref = 0) (ok : compiler 75 = 0) :
    Avoid B.after_220 (afterCompile s compiler) failHead := by
  refine Avoid.step .assign (Avoid.step (.no (decide_eq_false (fun ne => ne ok))) ?_)
  refine Avoid.step (.no rfl) (Avoid.step .assign (Avoid.step (.jump Label.result.anchor) ?_))
  refine Avoid.step (.yes Label.publish.anchor (decide_eq_true ref)) ?_
  iterate 5 refine Avoid.slot ?_
  exact Avoid.port

private theorem published (s : St) (compiler : Mem) (pass : file 50005 = 1) :
    Avoid B.after_261 (afterPublish s compiler file) failHead := by
  refine Avoid.step .assign (Avoid.step (.no (decide_eq_false (fun ne => ne pass))) ?_)
  exact Avoid.slot (after_success _ rfl)

/-- A silent path stops before any further service. In particular an error
returned by the ensuing file command cannot be attributed to the compiler. -/
theorem compile_refused_iff (s : St) (ref : s.regs R.ref = 0) (compiler : Mem) :
    (∃ t, Run B.after_220 (afterCompile s compiler) B.fail t []) ↔ compiler 75 ≠ 0 := by
  constructor
  · rintro ⟨t, path⟩ ok
    exact accepted s ref ok B.fail t rfl path
  · exact fun bad => ⟨_, compile_refused s bad⟩

theorem compile_publish_iff (s : St) (ref : s.regs R.ref = 0) (compiler : Mem) :
    (∃ t, Run B.after_220 (afterCompile s compiler) B.publish t []) ↔ compiler 75 = 0 := by
  constructor
  · rintro ⟨t, path⟩
    apply Decidable.byContradiction
    intro bad
    have avoid : Avoid B.after_220 (afterCompile s compiler) passHead :=
      Avoid.step .assign (Avoid.step (.yes Label.fail.anchor (decide_eq_true bad)) (report _))
    exact avoid _ t rfl path
  · exact fun ok => ⟨_, compile_publish s ref ok⟩

theorem publish_failed_iff (s : St) (compiler file : Mem) :
    (∃ t, Run B.after_261 (afterPublish s compiler file) B.fail t []) ↔ file 50005 ≠ 1 := by
  constructor
  · rintro ⟨t, path⟩ pass
    exact published s compiler pass B.fail t rfl path
  · exact fun bad => ⟨_, publish_failed s compiler bad⟩

/-- Require the control cut as well as the observed zero. The latter could
already have been present in an arbitrary rejected file reply. -/
theorem publish_success_iff (s : St) (compiler file : Mem) :
    (∃ t, Run B.after_261 (afterPublish s compiler file) B.after_266 t [] ∧ t.mem 64 = 0) ↔
      file 50005 = 1 := by
  constructor
  · rintro ⟨t, path, _⟩
    apply Decidable.byContradiction
    intro bad
    have avoid : Avoid B.after_261 (afterPublish s compiler file) passHead :=
      Avoid.step .assign (Avoid.step (.yes Label.fail.anchor (decide_eq_true bad)) (report _))
    exact avoid _ t rfl path
  · exact fun pass => ⟨_, publish_success s compiler pass, rfl⟩

end FormLang.Stage2.HostedDriver
