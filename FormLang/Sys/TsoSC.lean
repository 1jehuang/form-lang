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

/-- A pending replay consists solely of register computations and the
exact writes in the FIFO. No reads are speculated. -/
inductive Lag : Th → List TOp → M → List (Nat × Nat) → Prop where
  | same {p r} : Lag ⟨p,r,[]⟩ p r []
  | pure {o q u v p r b} (h : ∀ m, exec1 o u [] m = some (v, [], m))
      (tail : Lag ⟨q,v,[]⟩ p r b) : Lag ⟨o::q,u,[]⟩ p r b
  | store {x y q u p r b} (tail : Lag ⟨q,u,[]⟩ p r b) :
      Lag ⟨.basic (.st x y)::q,u,[]⟩ p r ((u x,u y)::b)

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

theorem Lag.finish {s p r} (m : M) (h : Lag s p r []) : Replay s m ⟨p,r,[]⟩ m := by
  generalize hb : ([] : List (Nat × Nat)) = b at h
  induction h with
  | same => exact .refl
  | pure a _ ih => exact .step (.run (a m)) (ih hb)
  | store => contradiction

theorem Lag.flush {s p r a v b} (m : M) (h : Lag s p r ((a,v)::b)) :
    ∃ t, Replay s m t (upd m a v) ∧ Lag t p r b := by
  generalize hb : (a,v)::b = w at h
  induction h with
  | same => contradiction
  | pure g _ ih =>
    obtain ⟨t,h1,h2⟩ := ih hb
    exact ⟨t,.step (.run (g m)) h1,h2⟩
  | @store x y q u _ _ _ tail =>
    cases hb
    exact ⟨_, .step (.run (o := .basic (.st x y)) (r := u) (m := m) rfl) .refl, tail⟩

theorem Lag.append {s p r b q u w} (h : Lag s p r b) (g : Lag ⟨p,r,[]⟩ q u w) :
    Lag s q u (b ++ w) := by
  induction h with
  | same => exact g
  | pure a _ ih => exact .pure a (ih g)
  | store _ ih => exact .store (ih g)

/-- Conservative alias-independent scan. `dirty` means a write may still
be pending. Reject subword operations: `exec1` does not implement them. -/
def scan (dirty : Bool) : List TOp → Bool
  | [] => true
  | .basic (.st ..) :: p => scan true p
  | .basic (.ld ..) :: p => !dirty && scan false p
  | .basic (.ldw ..) :: _ | .basic (.stw ..) :: _ => false
  | .basic .fence :: p | .mfence :: p | .xchg .. :: p | .cmpxchg .. :: p
  | .xadd .. :: p => scan false p
  | .basic (.li ..) :: p | .basic (.add ..) :: p | .basic (.sub ..) :: p => scan dirty p

/-- Static scan may overestimate the actual buffer after a spontaneous flush. -/
def Good (s t : Th) : Prop := Lag s t.prog t.regs t.buf ∧
  (t.buf = [] → s = t) ∧ ∃ dirty, (dirty = false → t.buf = []) ∧ scan dirty t.prog

theorem Replay.trans {s m t n u k} (a : Replay s m t n) (b : Replay t n u k) : Replay s m u k := by
  induction a with
  | refl => exact b
  | step h _ ih => exact .step h (ih b)

private theorem normalize {s t m n p r b} (a : Replay s m t n) (h : Lag t p r b)
    (d : Bool) (he : d = false → b = []) (hc : scan d p) :
    ∃ u, Replay s m u n ∧ Good u ⟨p,r,b⟩ := by
  by_cases hb : b = []
  · subst b
    exact ⟨_,a.trans (h.finish n),.same,fun _ => rfl,d,he,hc⟩
  · exact ⟨_,a,h,fun e => False.elim (hb e),d,he,hc⟩

private theorem immediate {o p r m r' m'} (h : exec1 o r [] m = some (r',[],m'))
    (hc : scan false p) : ∃ u, Replay ⟨o::p,r,[]⟩ m u m' ∧ Good u ⟨p,r',[]⟩ :=
  ⟨_,.step (.run h) .refl,.same,fun _ => rfl,false,fun _ => rfl,hc⟩

private theorem local_sim {s t m t' m'} (a : Good s t) (h : TStep t m t' m') :
    ∃ u, Replay s m u m' ∧ Good u t' := by
  cases h with
  | flush =>
    obtain ⟨lag,_,d,he,hc⟩ := a
    obtain ⟨u,hr,hu⟩ := Lag.flush m lag
    exact normalize hr hu d (fun e => by cases he e) hc
  | @exec o p r b _ r' b' _ h =>
    obtain ⟨lag,_,d,he,hc⟩ := a
    change Lag s (o::p) r b at lag
    change d = false → b = [] at he
    change scan d (o::p) at hc
    cases o with
    | basic i =>
      cases i with
      | st x y =>
        simp only [exec1, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact normalize .refl (lag.append (.store .same)) true (by simp) hc
      | li | add | sub =>
        simp only [exec1, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        exact normalize .refl (by simpa using lag.append (.pure (fun _ => rfl) .same)) d he hc
      | ld =>
        simp only [scan, Bool.and_eq_true, Bool.not_eq_true'] at hc
        subst_vars
        have hb := he hc.1
        subst b
        have hb' : b' = [] := by simp [exec1] at h; exact h.2.1
        subst b'
        obtain ⟨u,hr,hu⟩ := immediate (p := p) h hc.2
        exact ⟨u,(lag.finish m).trans hr,hu⟩
      | ldw | stw => simp [scan] at hc
      | fence =>
        cases b with
        | cons => simp [exec1] at h
        | nil =>
          have hb' : b' = [] := by simp [exec1] at h; exact h.2.1
          subst b'
          obtain ⟨u,hr,hu⟩ := immediate (p := p) h hc
          exact ⟨u,(lag.finish m).trans hr,hu⟩
    | xchg | xadd | cmpxchg | mfence =>
      cases b with
      | cons => simp [exec1] at h
      | nil =>
        have hb' : b' = [] := by simp [exec1] at h; exact h.2.1
        subst b'
        obtain ⟨u,hr,hu⟩ := immediate (p := p) h hc
        exact ⟨u,(lag.finish m).trans hr,hu⟩

private def Related (ss ts : List Th) : Prop := ss.length = ts.length ∧
  ∀ (i : Nat) (hs : i < ss.length) (ht : i < ts.length), Good ss[i] ts[i]

private theorem simulate {c d : Cfg} (h : Reach c d) (fin : Final d)
    {ss} (g : Related ss c.ths) : Runs ⟨ss,c.mem⟩ d := by
  induction h generalizing ss with
  | refl c =>
    have eq : ss = c.ths := by
      apply List.ext_getElem g.1
      intro i hi hj
      exact (g.2 i hi hj).2.1 (by
        have := List.all_eq_true.mp fin _ (List.getElem_mem hj)
        exact List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp this).2)
    rw [eq]
    exact .refl _
  | @step c d e st _ ih =>
    obtain ⟨i,hi,t,m,hlocal,rfl⟩ := st
    have hs : i < ss.length := g.1.symm ▸ hi
    obtain ⟨u,r,gu⟩ := local_sim (g.2 i hs hi) hlocal
    refine (r.lift ss i hs rfl).trans (ih fin ?_)
    constructor
    · simp [g.1]
    · intro j hj hk
      simp only [List.length_set] at hj hk
      by_cases he : i = j
      · subst j; simpa [hs,hi] using gu
      · simp [List.getElem_set_ne he, g.2 j hj hk]

/-- Decidable admission for any finite number of threads, arbitrary initial
registers and shared memory. -/
def check (c : Cfg) : Bool := c.ths.all fun t => t.buf.isEmpty && scan false t.prog

theorem reduction {c d : Cfg} (ok : check c) (h : Reach c d) (fin : Final d) : Runs c d := by
  refine simulate h fin (ss := c.ths) ⟨rfl,?_⟩
  intro i hi _
  have a := List.all_eq_true.mp ok _ (List.getElem_mem hi)
  generalize c.ths[i] = t at *
  rcases t with ⟨p,r,b⟩
  simp at a
  obtain ⟨rfl,hc⟩ := a
  exact ⟨.same,fun _ => rfl,false,fun _ => rfl,hc⟩
