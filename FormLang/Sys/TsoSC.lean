import FormLang.Sys.Tso

/-!
# Store-buffer elimination for straight-line TSO threads

The SC machine runs the very same code, committing each store immediately.
We delay an SC thread at its first unflushed store, retaining the intervening
register computations as *code*, not guesses about their values. Replay up to
one store on each FIFO flush. This handles arbitrary address computation and
aliasing without pretending that a buffered store is already globally visible.
-/
namespace FormLang.Sys.Tso.SC
open Isa
abbrev M := Nat → Nat

/-- SC: retire one instruction with an empty buffer and publish its writes
in the very same step. There are no separate flush transitions. -/
inductive Local : Th → M → Th → M → Prop where
  | run {o p r m r' w m'} (h : exec1 o r [] m = some (r', w, m')) :
    Local ⟨o :: p, r, []⟩ m ⟨p, r', []⟩ (w.foldl (fun a v => upd a v.1 v.2) m')

inductive Runs : Cfg → Cfg → Prop where
  | refl (c) : Runs c c
  | step {ts m t m' d} {i : Nat} (hi : i < ts.length) (h : Local ts[i] m t m')
      (tail : Runs ⟨ts.set i t, m'⟩ d) : Runs ⟨ts, m⟩ d

theorem Runs.trans {c d e} (h : Runs c d) (g : Runs d e) : Runs c e := by
  induction h with
  | refl => exact g
  | step hi hl _ ih => exact .step hi hl (ih g)

inductive Replay : Th → M → Th → M → Prop where
  | refl {s m} : Replay s m s m
  | step {s m t n u k} : Local s m t n → Replay t n u k → Replay s m u k

theorem Replay.lift {s m t n} (h : Replay s m t n) (ts : List Th) (i : Nat)
    (hi : i < ts.length) (hs : ts[i] = s) : Runs ⟨ts,m⟩ ⟨ts.set i t,n⟩ := by
  induction h generalizing ts with
  | refl => simp [← hs, Runs.refl]
  | step a _ ih =>
    subst_vars
    refine .step hi a ?_
    simpa using ih (ts.set i _) (by simpa) (by simp)

theorem Replay.trans {s m t n u k} (a : Replay s m t n) (b : Replay t n u k) : Replay s m u k := by
  induction a with
  | refl => exact b
  | step h _ ih => exact .step h (ih b)

/-- For each buffered store, whatever memory other cores produce before its
flush, replay the matching prefix atomically up to the *next* pending store.
This also replays all loads forwarded from this store while its value is fresh. -/
def Lag (p : List TOp) (r : M) : List (Nat × Nat) → Th → Prop
  | [], s => s = ⟨p,r,[]⟩
  | (a,v)::b, s => ∀ m, ∃ t, Replay s m t (upd m a v) ∧ Lag p r b t

private theorem enqueue {p r b s x y} (h : Lag (.basic (.st x y)::p) r b s) :
    Lag p r (b ++ [(r x,r y)]) s := by
  induction b generalizing s with
  | nil =>
    simp only [Lag] at h
    subst s
    intro m
    exact ⟨_,.step (.run (o := .basic (.st x y)) (r := r) (m := m) rfl) .refl,rfl⟩
  | cons w b ih =>
    intro m
    obtain ⟨t,g,a⟩ := h m
    exact ⟨t,g,ih a⟩

private theorem follow {p r r' s o b a v}
    (h : Lag (o::p) r (b ++ [(a,v)]) s)
    (act : ∀ m, Local ⟨o::p,r,[]⟩ (upd m a v) ⟨p,r',[]⟩ (upd m a v)) :
    Lag p r' (b ++ [(a,v)]) s := by
  induction b generalizing s with
  | nil =>
    intro m
    obtain ⟨t,g,a⟩ := h m
    simp only [Lag] at a
    subst t
    exact ⟨_,g.trans (.step (act m) .refl),rfl⟩
  | cons w b ih =>
    intro m
    obtain ⟨t,g,a⟩ := h m
    exact ⟨t,g,ih a⟩

/-- Dynamic obligation for reduction: a load with outstanding writes must
read the most recent store's address. A different-address store/load pair
separated by a drain cannot violate this. -/
def Safe (t : Th) : Prop := ∀ rd ra p, t.prog = .basic (.ld rd ra)::p →
  t.buf = [] ∨ ∃ b v, t.buf = b ++ [(t.regs ra,v)]

theorem forwarded (b : List (Nat × Nat)) (m : M) (a v : Nat) :
    readB (b ++ [(a,v)]) m a = v := by simp [readB]

private theorem local_sim {s t m t' m'} (a : Lag t.prog t.regs t.buf s) (ok : Safe t)
    (h : TStep t m t' m') : ∃ u, Replay s m u m' ∧ Lag t'.prog t'.regs t'.buf u := by
  cases h with
  | flush => exact a m
  | @exec o p r b _ r' b' _ h =>
    change Lag (o::p) r b s at a
    change ∃ u, Replay s m u m' ∧ Lag p r' b' u
    cases o with
    | basic i =>
      cases i with
      | st x y =>
        simp only [exec1, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact ⟨_,.refl,enqueue a⟩
      | li | add | sub =>
        simp only [exec1, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        have right : b = [] ∨ ∃ l w, b = l ++ [w] := by
          cases e : b.reverse with
          | nil => left; simpa using congrArg List.reverse e
          | cons w l => right; exact ⟨l.reverse,w,by simpa using congrArg List.reverse e⟩
        rcases right with rfl | ⟨l,w,rfl⟩
        ·
          simp only [Lag] at a
          subst s
          refine ⟨_,.step ?_ .refl,rfl⟩
          exact .run (w := []) (m' := m) rfl
        · exact ⟨_,.refl, follow a (fun n => .run (w := []) (m' := upd n w.1 w.2) rfl)⟩
      | ld rd ra =>
        simp only [exec1, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        rcases ok rd ra p rfl with hb | ⟨l,v,hb⟩
        · change b = [] at hb
          subst b
          simp only [Lag] at a
          subst s
          refine ⟨_,.step ?_ .refl,rfl⟩
          exact .run (w := []) (m' := m) rfl
        · change b = l ++ [(r ra,v)] at hb
          subst b
          rw [forwarded]
          refine ⟨_,.refl, follow a (fun n => ?_)⟩
          apply Local.run (w := []) (m' := upd n (r ra) v)
          simp [exec1,readB,upd]
      | ldw | stw => simp [exec1] at h
      | fence =>
        cases b with
        | cons => simp [exec1] at h
        | nil =>
          simp only [Lag] at a
          subst s
          have hb' : b' = [] := by simp [exec1] at h; exact h.2.1
          subst b'
          exact ⟨_,.step (.run h) .refl,rfl⟩
    | xchg | xadd | cmpxchg | mfence =>
      cases b with
      | cons => simp [exec1] at h
      | nil =>
        simp only [Lag] at a
        subst s
        have hb' : b' = [] := by simp [exec1] at h; exact h.2.1
        subst b'
        exact ⟨_,.step (.run h) .refl,rfl⟩

/-- Use any per-thread invariant that justifies the load condition. -/
structure Discipline (I : Th → Prop) : Prop where
  safe : ∀ t, I t → Safe t
  keep : ∀ {t m t' m'}, I t → TStep t m t' m' → I t'

private def Good (I : Th → Prop) (s t : Th) := Lag t.prog t.regs t.buf s ∧ I t
private def Related (I : Th → Prop) (ss ts : List Th) : Prop := ss.length = ts.length ∧
  ∀ (i : Nat) (hs : i < ss.length) (ht : i < ts.length), Good I ss[i] ts[i]

private theorem simulate {I} (inv : Discipline I) {c d : Cfg} (h : Reach c d) (fin : Final d)
    {ss} (g : Related I ss c.ths) : Runs ⟨ss,c.mem⟩ d := by
  induction h generalizing ss with
  | refl c =>
    have eq : ss = c.ths := by
      apply List.ext_getElem g.1
      intro i hi hj
      have a := List.all_eq_true.mp fin _ (List.getElem_mem hj)
      have e := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp a).2
      have l := (g.2 i hi hj).1
      rw [e,Lag] at l
      simpa [← e] using l
    rw [eq]
    exact .refl _
  | @step c d e st _ ih =>
    obtain ⟨i,hi,t,m,hlocal,rfl⟩ := st
    have hs : i < ss.length := g.1.symm ▸ hi
    obtain ⟨lag,ok⟩ := g.2 i hs hi
    obtain ⟨u,r,gu⟩ := local_sim lag (inv.safe _ ok) hlocal
    refine (r.lift ss i hs rfl).trans (ih fin ?_)
    constructor
    · simp [g.1]
    · intro j hj hk
      simp only [List.length_set] at hj hk
      by_cases he : i = j
      · subst j; simpa [hs,hi] using (show Good I u t from ⟨gu,inv.keep ok hlocal⟩)
      · simp [List.getElem_set_ne he, g.2 j hj hk]

theorem reduction_of_invariant {I} (inv : Discipline I) {c d : Cfg}
    (init : ∀ t ∈ c.ths, t.buf = [] ∧ I t) (h : Reach c d) (fin : Final d) : Runs c d := by
  refine simulate inv h fin (ss := c.ths) ⟨rfl,?_⟩
  intro i hi _
  obtain ⟨e,ok⟩ := init _ (List.getElem_mem hi)
  exact ⟨by rw [e,Lag]; simp [← e],ok⟩

/-- Abstract last-store address. A clobbered register is not evidence of aliasing. -/
inductive Mark where
  | clean
  | known (reg : Nat)
  | unknown
  deriving DecidableEq, Repr

def Mark.clobber (d : Mark) (rd : Nat) : Mark := if d = .known rd then .unknown else d

def Mark.holds (d : Mark) (r : M) (b : List (Nat × Nat)) : Prop := b = [] ∨
  match d with
  | .clean => False
  | .known x => ∃ l v, b = l ++ [(r x,v)]
  | .unknown => True

private theorem Mark.flush {d : Mark} {r b w} (h : d.holds r (w::b)) : d.holds r b := by
  cases d with
  | clean => simp [holds] at h
  | unknown => simp [holds]
  | known x =>
    obtain ⟨l,v,e⟩ := (h.resolve_left (by simp))
    cases l with
    | nil => left; exact (List.cons.inj e).2
    | cons a l => right; exact ⟨l,v,(List.cons.inj e).2⟩

private theorem Mark.write {d : Mark} {r b} (h : d.holds r b) (rd n : Nat) :
    (d.clobber rd).holds (upd r rd n) b := by
  cases d with
  | clean => simpa [clobber,holds] using h
  | unknown => simp [clobber,holds]
  | known x =>
    by_cases e : x = rd
    · simp [e,clobber,holds]
    · simpa [clobber,holds,upd,e] using h

def Mark.permits (d : Mark) (ra : Nat) : Bool := decide (d = .clean ∨ d = .known ra)

/-- Fences and locked operations reset the obligation. Unsupported widths fail closed. -/
def scan (d : Mark) : List TOp → Bool
  | [] => true
  | .basic (.st x _) :: p => scan (.known x) p
  | .basic (.ld rd ra) :: p => d.permits ra && scan (d.clobber rd) p
  | .basic (.ldw ..) :: _ | .basic (.stw ..) :: _ => false
  | .basic .fence :: p | .mfence :: p | .xchg .. :: p | .cmpxchg .. :: p
  | .xadd .. :: p => scan .clean p
  | .basic (.li rd _) :: p | .basic (.add rd ..) :: p | .basic (.sub rd ..) :: p =>
    scan (d.clobber rd) p

def Checked (t : Th) : Prop := ∃ d : Mark, d.holds t.regs t.buf ∧ scan d t.prog

theorem checked_discipline : Discipline Checked where
  safe := by
    rintro t ⟨d,h,hc⟩ rd ra p hp
    rw [hp,scan,Bool.and_eq_true,Mark.permits,decide_eq_true_eq] at hc
    rcases hc.1 with rfl | rfl
    · exact .inl (by simpa [Mark.holds] using h)
    · exact h
  keep := by
    rintro t m t' m' ⟨d,g,hc⟩ step
    cases step with
    | flush => exact ⟨d,Mark.flush g,hc⟩
    | @exec o p r b _ r' b' _ h =>
      change scan d (o::p) at hc
      cases o with
      | basic i =>
        cases i with
        | li rd | add rd | sub rd | ld rd =>
          simp only [exec1,Option.some.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl,rfl⟩ := h
          refine ⟨d.clobber rd,Mark.write g _ _,?_⟩
          simp only [scan,Bool.and_eq_true] at hc
          first | exact hc | exact hc.2
        | st x y =>
          simp only [exec1,Option.some.injEq,Prod.mk.injEq] at h
          obtain ⟨rfl,rfl,rfl⟩ := h
          exact ⟨.known x,.inr ⟨b,r y,rfl⟩,hc⟩
        | ldw | stw => simp [scan] at hc
        | fence =>
          cases b <;> simp [exec1] at h
          exact ⟨.clean,.inl h.2.1,hc⟩
      | xchg | xadd | cmpxchg | mfence =>
        cases b <;> simp [exec1] at h
        exact ⟨.clean,.inl h.2.1,hc⟩

def check (c : Cfg) : Bool := c.ths.all fun t => t.buf.isEmpty && scan .clean t.prog

theorem reduction {c d : Cfg} (ok : check c) (h : Reach c d) (fin : Final d) : Runs c d := by
  refine reduction_of_invariant checked_discipline ?_ h fin
  intro t ht
  have a := List.all_eq_true.mp ok t ht
  simp at a
  exact ⟨a.1,.clean,.inl a.1,a.2⟩

/-- Every SC step is also possible on TSO: schedule the issuing CPU's
flush immediately after a store, with no intervening instruction. -/
theorem Runs.reach {c d} (h : Runs c d) : Reach c d := by
  induction h with
  | refl => exact .refl _
  | @step ts m t n d i hi h _ ih =>
    generalize he : ts[i] = s at h
    cases h with
    | @run o p r _ r' w m' e =>
      refine .step ⟨i,hi,⟨p,r',w⟩,m',he ▸ TStep.exec e,rfl⟩ ?_
      have short : w = [] ∨ ∃ a v, w = [(a,v)] := by
        cases o with
        | basic b => cases b <;> simp [exec1] at e <;> first | exact .inl e.2.1 | exact .inr ⟨_,_,e.2.1.symm⟩
        | _ => simp [exec1] at e; simp [e.2.1]
      rcases short with rfl | ⟨a,v,rfl⟩
      · exact ih
      · refine .step ⟨i,by simpa,⟨p,r',[]⟩,upd m' a v,?_,rfl⟩ ?_
        · simp only [List.getElem_set_self]; exact .flush
        · simpa using ih

theorem final_iff {c d} (ok : check c) (fin : Final d) : Reach c d ↔ Runs c d :=
  ⟨fun h => reduction ok h fin, Runs.reach⟩

theorem transfer {c : Cfg} {P : Cfg → Prop} (ok : check c)
    (sc : ∀ d, Runs c d → Final d → P d) : ∀ d, Reach c d → Final d → P d :=
  fun d h f => sc d (reduction ok h f) f

end FormLang.Sys.Tso.SC
