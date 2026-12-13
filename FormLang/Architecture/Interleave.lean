import FormLang.Architecture.Progress
import FormLang.Architecture.Counterexample

/-! SC instruction interleavings with separate PCs and a shared Form ISA state.
Registers, including compiler scratch registers, are shared too. There is no
implicit save/restore. A caller must discharge the mover condition for the
actual compiled fragments, not just for their observable projections. -/
namespace FormLang.Architecture.Concurrent.Interleave
open Isa Sys Counterexample

structure State where
  left : Int
  right : Int
  machine : MSt

variable (L R : List Instr)

/-- A completed shuffle, charging each instruction to its own call. -/
inductive Finish : State → MSt → Cost Res → Cost Res → Prop where
  | done {s} : Finish ⟨L.length, R.length, s⟩ s 0 0
  | left {p q s i p' u k t a b} : fetch L p = some i → stepI i p s = (p', u, k) →
      Finish ⟨p', q, u⟩ t a b → Finish ⟨p, q, s⟩ t (k+a) b
  | right {p q s i q' u k t a b} : fetch R q = some i → stepI i q s = (q', u, k) →
      Finish ⟨p, q', u⟩ t a b → Finish ⟨p, q, s⟩ t a (k+b)

/-- Right then left can be exchanged, retaining both PCs and exact costs. -/
def Movers : Prop := ∀ p q i j s q' u b p' t a,
  fetch L p = some i → fetch R q = some j → stepI j q s = (q', u, b) →
  stepI i p u = (p', t, a) → ∃ v, stepI i p s = (p', v, a) ∧ stepI j q v = (q', t, b)

variable {L R}

private theorem move (h : Movers L R) {q j q' b p s u e t a}
    (f : fetch R q = some j) (r : stepI j q s = (q', u, b)) (l : Steps L p u e t a) :
    ∃ v, Steps L p s e v a ∧ stepI j q v = (q', t, b) := by
  induction l generalizing s with
  | refl => exact ⟨s, .refl, r⟩
  | step fl el _ ih =>
    obtain ⟨v, lv, rv⟩ := h _ _ _ _ _ _ _ _ _ _ _ fl f r el
    obtain ⟨w, lw, rw⟩ := ih rv
    exact ⟨w, .step fl lv lw, rw⟩

theorem serialize (h : Movers L R) {x t a b} (run : Finish L R x t a b) :
    ∃ u, Steps L x.left x.machine L.length u a ∧ Steps R x.right u R.length t b := by
  induction run with
  | done => exact ⟨_, .refl, .refl⟩
  | left f e _ ih =>
    obtain ⟨u, l, r⟩ := ih
    exact ⟨u, .step f e l, r⟩
  | right f e _ ih =>
    obtain ⟨u, l, r⟩ := ih
    obtain ⟨v, lv, rv⟩ := move h f e l
    exact ⟨v, lv, .step f rv r⟩

variable {I S A V B : Type} (P : System I S A)

def code (e : I × A) := compile (gen ((P e.1).impl.program e.2))

/-- A two-call batch with a hidden left event and visible right event.
Enabledness of the right event must survive the left call. The intermediate
state is a serialization witness, not a physical interruption point. -/
theorem observe (O : Observer P V B) (compat : Compatible P) {s t e f a b label}
    (safe : Safe P s) (en : Enabled P s e)
    (stable : ∀ u, Step P s e u a → Enabled P u f)
    (hidden : O.label e = none) (visible : O.label f = some label)
    (h : Movers (code P e) (code P f))
    (run : Finish (code P e) (code P f) ⟨0, 0, s⟩ t a b) :
    Safe P t ∧ O.spec.enabled (O.view s) label ∧ O.spec.next (O.view s) label (O.view t) b ∧
    ∃ u, Step P s e u a ∧ Step P u f t b ∧ O.view u = O.view s := by
  obtain ⟨u, l, r⟩ := serialize h run
  have left : Step P s e u a := l
  have right : Step P u f t b := r
  have hl := (link P compat).checked.refines (s := s) (a := e) (t := u) safe en left
  have hr := (link P compat).checked.refines (s := u) (a := f) (t := t) hl.2 (stable u left) right
  have st := O.simulate s e u a safe en hl.1
  have vis := O.simulate u f t b hl.2 (stable u left) hr.1
  simp only [hidden] at st
  simp only [visible, st] at vis
  exact ⟨hr.2, vis.1, vis.2, u, left, right, st⟩

/-- Progress at physical batch boundaries, not the intermediate states of
an unfinished call. Completion of each batch and one visible event per batch
are explicit scheduling requirements. -/
theorem progress (O : Observer P V B) {pre post : V → Prop}
    (law : O.LocalProgress pre post) (compat : Compatible P)
    (x : Trace MSt) (start : Init P (x 0))
    (batches : ∀ n, ∃ e f a b label,
      Enabled P (x n) e ∧ (∀ u, Step P (x n) e u a → Enabled P u f) ∧
      O.label e = none ∧ O.label f = some label ∧ Movers (code P e) (code P f) ∧
      Finish (code P e) (code P f) ⟨0, 0, x n⟩ (x (n+1)) a b) :
    leadsTo (O.view ∘ x) pre post := by
  have step (n : Nat) (safe : Safe P (x n)) : Safe P (x (n+1)) ∧
      ∃ label b, O.spec.enabled (O.view (x n)) label ∧
        O.spec.next (O.view (x n)) label (O.view (x (n+1))) b := by
    obtain ⟨e,f,a,b,label,en,stable,hidden,visible,movers,run⟩ := batches n
    obtain ⟨next,enabled,post,_⟩ := observe P O compat safe en stable hidden visible movers run
    exact ⟨next,label,b,enabled,post⟩
  apply law _ (O.initial _ start)
  intro n
  apply (step n ?_).2
  induction n with
  | zero => exact (composed P).initial _ start
  | succ n ih => exact (step n ih).1

variable (L R)

/-- `false` schedules the left PC. Failed fetches contribute no edge. -/
def edges (x : State) : List (Bool × State) :=
  ((fetch L x.left).toList.map fun i =>
    let y := stepI i x.left x.machine
    (false, ⟨y.1, x.right, y.2.1⟩)) ++
  ((fetch R x.right).toList.map fun j =>
    let y := stepI j x.right x.machine
    (true, ⟨x.left, y.1, y.2.1⟩))

def violation (bad : MSt → Bool) (x : State) : Bool :=
  decide (x.left = (L.length : Int)) && decide (x.right = (R.length : Int)) && bad x.machine

variable {L R} {bad : MSt → Bool} {x : State} {es : List (Bool × State)}

private theorem retired (i : Instr) (p : Int) (s : MSt) : (stepI i p s).2.2.get .instr = 1 := by
  cases i with | basic op => cases op <;> rfl | _ => rfl

theorem replay (r : Replay (edges L R) (violation L R bad) x es) :
    ∃ t a b, Finish L R x t a b ∧ bad t = true ∧ es.length = a.get .instr + b.get .instr := by
  induction r with
  | @stop x hx =>
    rcases x with ⟨p,q,s⟩
    simp [violation] at hx
    obtain ⟨⟨rfl,rfl⟩,hs⟩ := hx
    exact ⟨_, _, _, .done, hs, rfl⟩
  | @step x e es m _ ih =>
    rcases x with ⟨p,q,s⟩
    simp [edges] at m
    rcases m with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
    · obtain ⟨t,a,b,run,hb,len⟩ := ih
      refine ⟨_, _, _, .left hi rfl run, hb, ?_⟩
      let k := (stepI i p s).2.2.get .instr
      have : k = 1 := retired _ _ _
      change es.length + 1 = (k + a.get .instr) + b.get .instr
      omega
    · obtain ⟨t,a,b,run,hb,len⟩ := ih
      refine ⟨_, _, _, .right hj rfl run, hb, ?_⟩
      let k := (stepI j q s).2.2.get .instr
      have : k = 1 := retired _ _ _
      change es.length + 1 = a.get .instr + (k + b.get .instr)
      omega

/-- Search cannot miss any terminating violation with sufficient total retired
instruction budget, even when the program contains branches or loops. -/
theorem encode {t a b} (r : Finish L R x t a b) (hb : bad t = true) :
    ∃ path, Replay (edges L R) (violation L R bad) x path ∧
      path.length = a.get .instr + b.get .instr := by
  induction r with
  | done => exact ⟨[], .stop (by simp [violation, hb]), rfl⟩
  | @left p q s i p' u k t a b f e _ ih =>
    obtain ⟨path,hp,len⟩ := ih hb
    refine ⟨(false, ⟨p',q,u⟩) :: path, .step ?_ hp, ?_⟩
    · simp [edges, f, e]
    · have one : k.get .instr = 1 := by
        simpa only [e] using retired i p s
      change path.length + 1 = k.get .instr + a.get .instr + b.get .instr
      omega
  | @right p q s j q' u k t a b f e _ ih =>
    obtain ⟨path,hp,len⟩ := ih hb
    refine ⟨(true, ⟨p,q',u⟩) :: path, .step ?_ hp, ?_⟩
    · simp [edges, f, e]
    · have one : k.get .instr = 1 := by
        simpa only [e] using retired j q s
      change path.length + 1 = a.get .instr + (k.get .instr + b.get .instr)
      omega

theorem search_iff (n : Nat) :
    search (edges L R) (violation L R bad) n x ≠ none ↔
      ∃ t a b, Finish L R x t a b ∧ bad t = true ∧ a.get .instr + b.get .instr ≤ n := by
  constructor
  · intro hit
    obtain ⟨path, eq⟩ := Option.ne_none_iff_exists'.mp hit
    obtain ⟨r,le⟩ := sound eq
    obtain ⟨t,a,b,run,hb,len⟩ := replay r
    exact ⟨t,a,b,run,hb,len ▸ le⟩
  · rintro ⟨t,a,b,run,hb,le⟩
    obtain ⟨path,r,len⟩ := encode run hb
    exact complete r (len.symm ▸ le)

end FormLang.Architecture.Concurrent.Interleave
