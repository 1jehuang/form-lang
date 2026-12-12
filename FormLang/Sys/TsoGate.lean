import FormLang.Sys.Tso

/-!
# x86-TSO: framekernel core-scheduling ownership gate

Manual correspondence to rust-kernel 9b2fada2b82aa806a272109c2b7c2ea58fb08655,
`crates/hal/src/{coresched,percpu}.rs`. One physical core, one `CORE_WORD`
(address 0), list positions are fixed logical siblings. `held` is the logical
claim, including while in `gate_for` or outer `ring3_exit`, NOT the possibly
stale `HELD[cpu]` cell. `wordStep` is `gate_word_step`, including `gate_plan`.
`Local` below states the interface to the straight-line TSO machine.
-/

namespace FormLang.Sys.Tso.Gate
open Isa

def claim (w t : Nat) : Option Nat :=
  if t = 0 ∨ t > 0xffffffffffff then none
  else if w % 65536 = 0 then some (t * 65536 + 1)
  else if w / 65536 = t ∧ w % 65536 < 65535 then some (w+1)
  else none

def release (w : Nat) : Nat := if w % 65536 ≤ 1 then 0 else w-1

inductive Phase where | kern | rel | claim | fence | ready | user
  deriving DecidableEq
structure Cpu where
  held : Nat
  want : Nat
  ph : Phase
  deriving DecidableEq

def wordStep (g : Cpu) (w : Nat) : Cpu × Option Nat :=
  match g.ph with
  | .rel =>
    if g.held = g.want then (⟨g.held,g.want,.fence⟩, none)
    else if g.held = 0 then (⟨g.held,g.want,.claim⟩, none)
    else (⟨0,g.want,.claim⟩, some (release w))
  | .claim => match claim w g.want with
    | some n => (⟨g.want,g.want,.fence⟩, some n)
    | none => (g, none)
  | .kern => if g.held ≠ 0 then (⟨0,g.want,.kern⟩, some (release w)) else (g,none)
  | _ => (g,none)

def Correct (g : Cpu) : Prop :=
  match g.ph with
  | .rel => g.want ≠ 0
  | .claim => g.held = 0
  | .fence | .ready | .user => g.held = g.want ∧ g.want ≠ 0
  | _ => True

def count (gs : List Cpu) := (gs.filter (fun g => g.held != 0)).length

def Fits (w : Nat) (g : Cpu) := Correct g ∧ (g.held ≠ 0 → g.held = w / 65536)

def Inv (w : Nat) (gs : List Cpu) :=
  w < 2^64 ∧ count gs = w % 65536 ∧ ∀ g ∈ gs, Fits w g

private theorem positive {gs : List Cpu} {g : Cpu} (h : g ∈ gs) (nz : g.held ≠ 0) :
    0 < count gs := List.length_pos_of_mem (List.mem_filter.mpr ⟨h, by simpa using nz⟩)

private theorem apart (w : Nat) (l r : List Cpu) (g : Cpu) :
    Inv w (l ++ g :: r) ↔
    w < 2^64 ∧ count (l ++ r) + (if g.held = 0 then 0 else 1) = w % 65536 ∧
    Fits w g ∧ ∀ a ∈ l ++ r, Fits w a := by
  by_cases h : g.held = 0 <;>
    simp [Inv, count, List.filter_append, h, Nat.add_assoc, List.mem_append] <;> grind

private theorem keep {w l r g} {a : Cpu} (i : Inv w (l ++ g :: r)) (same : a.held = g.held)
    (ok : Correct a) : Inv w (l ++ a :: r) := by
  rw [apart] at i ⊢
  exact ⟨i.1, by rw [same]; exact i.2.1, ⟨ok, by rw [same]; exact i.2.2.1.2⟩, i.2.2.2⟩

private theorem dropClaim {w l r g} {a : Cpu} (i : Inv w (l ++ g :: r)) (nz : g.held ≠ 0)
    (zero : a.held = 0) (ok : Correct a) : Inv (release w) (l ++ a :: r) := by
  rw [apart] at i ⊢
  obtain ⟨bound,n,_,others⟩ := i
  rw [ite_eq_right nz] at n
  rw [ite_eq_left zero]
  unfold release
  refine ⟨by split <;> omega, by split <;> omega, ⟨ok, by simp [zero]⟩, ?_⟩
  intro b hb
  refine ⟨(others b hb).1, fun ne => ?_⟩
  have := positive hb ne
  have := (others b hb).2 ne
  split <;> omega

private theorem addClaim {w l r g t v} (i : Inv w (l ++ g :: r)) (zero : g.held = 0)
    (h : claim w t = some v) : Inv v (l ++ ⟨t,t,.fence⟩ :: r) := by
  rw [apart] at i ⊢
  obtain ⟨bound,n,_,others⟩ := i
  rw [ite_eq_left zero] at n
  have facts : t ≠ 0 ∧ v < 2^64 ∧ v % 65536 = w % 65536 + 1 ∧ v / 65536 = t ∧
      (w % 65536 ≠ 0 → w / 65536 = t) := by
    unfold claim at h
    split at h
    · contradiction
    split at h
    · cases h; omega
    split at h
    · cases h; omega
    contradiction
  obtain ⟨nz,b,m,d,e⟩ := facts
  refine ⟨b, by simp [nz,m,← n], ⟨⟨rfl,nz⟩, fun _ => d.symm⟩, ?_⟩
  intro a ha
  refine ⟨(others a ha).1, fun ne => ?_⟩
  have := positive ha ne
  exact ((others a ha).2 ne).trans ((e (by omega)).trans d.symm)

/-- A no-write decision may even be stale. A write must validate its snapshot. -/
theorem wordStep_safe {w l r g x} (i : Inv w (l ++ g :: r))
    (valid : (wordStep g x).2 ≠ none → x = w) :
    Inv ((wordStep g x).2.getD w) (l ++ (wordStep g x).1 :: r) := by
  have ok := ((apart _ _ _ _).mp i).2.2.1.1
  rcases g with ⟨h,t,p⟩
  cases p <;> simp [wordStep, Correct] at ok valid ⊢
  case kern =>
    split
    · exact i
    · rename_i hn
      simp [hn] at valid
      subst x
      exact dropClaim i hn rfl trivial
  case rel =>
    split
    · rename_i he
      exact keep i rfl ⟨he,ok⟩
    · rename_i ne
      split
      · rename_i z; exact keep i rfl z
      · rename_i nz
        simp [ne,nz] at valid
        subst x
        exact dropClaim i nz rfl rfl
  case claim =>
    cases hc : claim x t with
    | none => exact i
    | some v =>
      simp [hc] at valid
      subst x
      exact addClaim i ok hc
  all_goals exact i

/-!
`word_update`: Acquire load = `basic.ld`, weak AcqRel/Acquire CAS = locked
`cmpxchg` (no spurious hardware failure). The old value returned in `rd`
determines whether `word_step` commits its `Cell` result. On failure the
CPU retains its claim and phase. We overapproximate `cur` (initial load or
failed CAS result) by *any* expected register value, even across retries.
Only the proposed new value must be calculated from that same snapshot.
`cas` takes `exec1` evidence, not an assumed atomic update or success flag.
`other` admits every actual `TStep` leaving the shared word unchanged,
including loads with forwarding, unrelated stores, their flushes, and fences.
This relies on exclusive write access via this protocol, in particular no
buffered writes to the word initially or issued later. We do not require
other addresses' buffers empty, even at admission.

`control` is erased local control flow (not an extra TSO instruction).
`start` uses gate_begin with valid nonzero intent. `finish` abstracts
enter_tenant followed by gate_fenced, NOT an x86 mfence. `enter` consumes
Ready, `trap` returns to Kern. Kern word updates model outer exit, nested
restores are new starts. Assume correct core mapping, non-reentrant local
gate/exit, correct tenant and CPU-private HELD bookkeeping across calls,
and no ungated entry. No compiler, barrier effectiveness, dispatch wiring,
fairness or progress claim. As in Tso, aligned non-overlapping WB words.
-/
inductive Control : Cpu → Cpu → Prop where
  | start {h old t} : t ≠ 0 → Control ⟨h,old,.kern⟩ ⟨h,t,.rel⟩
  | skip {g x} : (wordStep g x).2 = none → Control g (wordStep g x).1
  | finish {h t} : Control ⟨h,t,.fence⟩ ⟨h,t,.ready⟩
  | enter {h t} : Control ⟨h,t,.ready⟩ ⟨h,t,.user⟩
  | trap {h t} : Control ⟨h,t,.user⟩ ⟨h,t,.kern⟩

inductive Local : Cpu → Th → (Nat → Nat) → Cpu → Th → (Nat → Nat) → Prop where
  | other {g t m u n} : TStep t m u n → n 0 = m 0 → Local g t m g u n
  | cas {g rd ra re rn p r b m s d n} : r ra = 0 →
      (wordStep g (r re)).2 = some (r rn) →
      exec1 (.cmpxchg rd ra re rn) r b m = some (s,d,n) →
      Local g ⟨.cmpxchg rd ra re rn :: p,r,b⟩ m
        (if s rd = r re then (wordStep g (r re)).1 else g) ⟨p,s,d⟩ n

theorem Local.safe {g t m a u n l r} (h : Local g t m a u n)
    (i : Inv (m 0) (l ++ g :: r)) : Inv (n 0) (l ++ a :: r) := by
  cases h with
  | other _ eq => rwa [eq]
  | cas addr plan run =>
    rename_i rd ra re rn p regs b s d
    cases b <;> simp [exec1, addr] at run
    obtain ⟨rfl,rfl,rfl⟩ := run
    by_cases eq : m 0 = regs re
    · have good := wordStep_safe (x := regs re) i (fun _ => eq.symm)
      rw [plan] at good
      simpa [upd,eq] using good
    · simpa [upd,eq] using i

theorem Control.safe {g a l r w} (h : Control g a) (i : Inv w (l ++ g :: r)) :
    Inv w (l ++ a :: r) := by
  have ok := ((apart _ _ _ _).mp i).2.2.1.1
  cases h with
  | start nz => exact keep i rfl nz
  | skip e =>
    have good := wordStep_safe i (fun ne => False.elim (ne e))
    rw [e] at good
    exact good
  | finish | enter => exact keep i rfl ok
  | trap => exact keep i rfl trivial

/-- Instruction/flush on the corresponding CPU, or local control only. -/
inductive Tick : Cfg → List Cpu → Cfg → List Cpu → Prop where
  | machine {c : Cfg} {l : List Cpu} {r g a u n} (idx : l.length < c.ths.length) :
      Local g c.ths[l.length] c.mem a u n →
      Tick c (l ++ g :: r) ⟨c.ths.set l.length u,n⟩ (l ++ a :: r)
  | control {c l r g a} : Control g a → Tick c (l ++ g :: r) c (l ++ a :: r)

inductive Run : Cfg → List Cpu → Cfg → List Cpu → Prop where
  | refl {c gs} : Run c gs c gs
  | step {c gs d hs e ks} : Tick c gs d hs → Run d hs e ks → Run c gs e ks

theorem Local.tstep {g t m a u n} (h : Local g t m a u n) : TStep t m u n := by
  cases h with
  | other s _ => exact s
  | cas _ _ e => exact .exec e

theorem Run.reach {c gs d hs} (run : Run c gs d hs) : Reach c d := by
  induction run with
  | refl => exact .refl _
  | step h _ ih =>
    cases h with
    | control => exact ih
    | machine idx act =>
      exact .step ⟨_,idx,_,_,act.tstep,rfl⟩ ih

theorem Run.safe {c gs d hs} (run : Run c gs d hs) (i : Inv (c.mem 0) gs) :
    Inv (d.mem 0) hs := by
  induction run with
  | refl => exact i
  | step h _ ih =>
    apply ih
    cases h with
    | control h => exact h.safe i
    | machine _ h => exact h.safe i

def boot (c : Cfg) := List.replicate c.ths.length (Cpu.mk 0 0 .kern)

theorem from_boot {c d gs} (free : c.mem 0 = 0) (run : Run c (boot c) d gs) :
    Inv (d.mem 0) gs := by
  apply run.safe
  rw [free]
  unfold boot
  generalize c.ths.length = n
  induction n with
  | zero => simp [Inv, count]
  | succ n ih =>
    rw [List.replicate_succ]
    exact ⟨ih.1, by simp [count], by
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · simp [Fits, Correct]
      · exact ih.2.2 a ha⟩

/-- All prefixes, including intermediate points inside other CPUs' gates. -/
theorem no_cross_tenant_smt {c d gs a b} (free : c.mem 0 = 0) (run : Run c (boot c) d gs)
    (ha : a ∈ gs) (hb : b ∈ gs) (ua : a.ph = .user) (ub : b.ph = .user) :
    a.want = b.want ∧ a.want ≠ 0 := by
  have all := (from_boot free run).2.2
  obtain ⟨ca,oa⟩ := all a ha
  obtain ⟨cb,ob⟩ := all b hb
  simp [Correct,ua,ub] at ca cb
  rw [ca.1] at oa
  rw [cb.1] at ob
  exact ⟨(oa ca.2).trans (ob cb.2).symm,ca.2⟩

/-! ## Concrete controls. Registers 1 = CORE_WORD address, 2 = proposed
free-word claim, 3 = snapshot, 4 = old value from the locked operation. -/
def contender (t : Nat) (op : TOp) : Th :=
  ⟨[.basic (.ld 3 1),op],fun k => if k = 2 then t * 65536 + 1 else 0,[]⟩

def attempt : TOp := .cmpxchg 4 1 3 2

def race (op : TOp) : Cfg := ⟨[contender 1 op, contender 2 op], fun _ => 0⟩

/-- The protocol admits a real run, including a load, CAS and entry. -/
theorem first_entry : ∃ d, Run (race attempt) (boot (race attempt)) d
    [⟨1,1,.user⟩,⟨0,0,.kern⟩] ∧ d.mem 0 = 65537 := by
  let idle : Cpu := ⟨0,0,.kern⟩
  let rs := (contender 1 attempt).regs
  let m : Nat → Nat := fun _ => 0
  let s := upd rs 3 0
  let u : Th := ⟨[attempt],s,[]⟩
  let v : Th := ⟨[],upd s 4 0,[]⟩
  have load : Local ⟨0,1,.claim⟩ (contender 1 attempt) m ⟨0,1,.claim⟩ u m :=
    .other (.exec rfl) rfl
  have cas : Local ⟨0,1,.claim⟩ u m ⟨1,1,.fence⟩ v (upd m 0 65537) :=
    .cas (rd := 4) (ra := 1) (re := 3) (rn := 2) (r := s) (g := ⟨0,1,.claim⟩)
      (s := upd s 4 0) (p := []) (b := []) (m := m) (d := []) (n := upd m 0 65537) rfl rfl rfl
  refine ⟨⟨[v,contender 2 attempt],upd m 0 65537⟩, ?_, rfl⟩
  refine .step (.control (l := []) (r := [idle]) (.start (t := 1) (by decide))) ?_
  refine .step (.control (l := []) (r := [idle]) (.skip (x := 0) rfl)) ?_
  refine .step (.machine (l := []) (r := [idle]) (by decide) load) ?_
  refine .step (.machine (l := []) (r := [idle]) (by decide) cas) ?_
  refine .step (.control (l := []) (r := [idle]) .finish) ?_
  exact .step (.control (l := []) (r := [idle]) .enter) .refl

abbrev stalePair (d : Cfg) := reg d 0 3 = 0 ∧ reg d 1 3 = 0 ∧ d.mem 0 = 131073

/-- Mutant: both saw free and admit themselves by plain store. One claim lost. -/
theorem plain_store_loses_claim :
    ∃ d, Reach (race (.basic (.st 1 2))) d ∧ Final d ∧ stalePair d :=
  exists_final_of_check _ _ (by decide +kernel)

/-- Even a locked unconditional replacement instead of CAS loses a claim. -/
theorem blind_exchange_loses_claim :
    ∃ d, Reach (race (.xchg 4 1 2)) d ∧ Final d ∧ stalePair d ∧ reg d 1 4 = 65537 :=
  exists_final_of_check _ _ (by decide +kernel)

/-- With CAS both may see free but cannot both successfully install those claims.
Only the two free snapshots are relevant: the straight-line litmus does not
branch to recompute the proposal when a load observes a nonzero word. -/
theorem free_cas_exclusive : ∀ d, Reach (race attempt) d → Final d →
    ¬ (reg d 0 3 = 0 ∧ reg d 1 3 = 0 ∧ reg d 0 4 = 0 ∧ reg d 1 4 = 0) :=
  forall_final_of_check _ _ (by decide +kernel)

end FormLang.Sys.Tso.Gate
