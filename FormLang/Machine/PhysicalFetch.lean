import FormLang.Machine.KernelLink
import FormLang.Machine.ProcRAM

namespace FormLang.Machine.PhysicalFetch
open Proc

def intact (f : Proc.File) (m : Proc.RAM) : Prop :=
  ∀ a : Nat, 0x100000 ≤ a → a < (Proc.text f).limit →
    (m (UInt64.ofNat a)).toNat = (Proc.text f).byte a

/-- Only the segment bounds come from the file. -/
def view (f : File) (m : RAM) := codeView f (fun a => (m (UInt64.ofNat a)).toNat)

variable {f : File} {m : RAM} {n k p q : Nat} {t u : CPU}

theorem view_eq (h : intact f m) : view f m = text f := by
  simp only [view, text, codeView, Code.mk.injEq, true_and]
  funext a
  split
  next ha => simpa only [text, codeView, ite_eq_left ha] using h a ha.1 ha.2
  next => rfl

def step (f : File) (p : Nat) (t : CPU) := Proc.tick (view f t.f.mem) p t

def run (f : File) : Nat → Nat → CPU → Option (Nat × CPU)
  | 0, p, t => some (p,t)
  | n+1, p, t => (step f p t).bind fun s => run f n s.1 s.2

theorem run_add (f : File) (n k p : Nat) (t : CPU) :
    run f (n+k) p t = (run f n p t).bind fun s => run f k s.1 s.2 := by
  induction n generalizing p t with
  | zero => simp [run]
  | succ n ih => simp only [Nat.succ_add, run, Option.bind_assoc, ih]

theorem compose (a : run f n p t = some (q,u)) (k : Nat) :
    run f (n+k) p t = run f k q u := by rw [run_add, a]; rfl

/-- Predicate at each reachable pre-state, including a faulting instruction. -/
def Before (f : File) (P : Nat → CPU → Prop) : Nat → Nat → CPU → Prop
  | 0, _, _ => True
  | n+1, p, t => P p t ∧ ∀ q u, step f p t = some (q,u) → Before f P n q u

private theorem bind_eq {a b : Option (Nat × CPU)} {g j : Nat × CPU → Option (Nat × CPU)}
    (e : a = b) (h : ∀ s, a = some s → g s = j s) : a.bind g = b.bind j := by
  subst b
  cases a with
  | none => rfl
  | some s => exact h s rfl

theorem run_eq (h : Before f (fun _ s => intact f s.f.mem) n p t) :
    run f n p t = Proc.run (text f) n p t := by
  induction n generalizing p t with
  | zero => rfl
  | succ n ih =>
    rw [Before] at h
    have e : step f p t = Proc.tick (text f) p t := by rw [step, view_eq h.1]
    rw [run, Proc.run]
    apply bind_eq e
    intro s hs
    exact ih (h.2 s.1 s.2 hs)

/-- Modular byte addresses, including wrapped or aliased writes. -/
def away (a : Word) (len : Nat) (b : Word) : Prop :=
  ∀ i < len, a + UInt64.ofNat i ≠ b

def untouched (t : CPU) (b : Word) : Decoded → Prop
  | .plain .pushBP | .transfer (.call _) => away (t.f.sp - 8) 8 b
  | .plain (.put _ d) => away (t.f.bp + d) 8 b
  | .plain (.store w d) => away (t.r .ax + d) w.bytes b
  | _ => True

private theorem plain {i : Ins} {b : Word} (h : untouched t b (.plain i))
    (e : i.exec t = some u) : u.f.mem b = t.f.mem b := by
  cases i <;> simp only [Ins.exec] at e
  all_goals try split at e
  all_goals cases e
  all_goals try rfl
  all_goals first | exact write_away _ _ _ _ _ h | split <;> rfl

theorem tick_away {c : Code} {b : Word}
    (h : ∀ i next, c.fetch p = some (i,next) → untouched t b i)
    (e : Proc.tick c p t = some (q,u)) : u.f.mem b = t.f.mem b := by
  unfold Proc.tick at e
  cases hf : c.fetch p with
  | none => simp [hf] at e
  | some s =>
    obtain ⟨i,next⟩ := s
    specialize h i next hf
    rw [hf] at e
    cases i with
    | plain x =>
      cases hx : x.exec t with
      | none => simp [hx] at e
      | some v =>
        simp [hx] at e
        rw [← e.2]
        exact plain h hx
    | transfer c =>
      change some (c.exec next t) = some (q,u) at e
      cases c <;> simp only [Ctrl.exec] at e <;> cases e <;> first | rfl | exact write_away _ _ _ _ _ h

def safe (f : File) (p : Nat) (t : CPU) : Prop :=
  ∀ i next, (view f t.f.mem).fetch p = some (i,next) →
    ∀ a : Nat, 0x100000 ≤ a → a < (text f).limit → untouched t (UInt64.ofNat a) i

theorem preserve (init : intact f t.f.mem) (h : safe f p t)
    (e : step f p t = some (q,u)) : intact f u.f.mem := by
  intro a lo hi
  rw [tick_away (fun i next hf => h i next hf a lo hi) e]
  exact init a lo hi

theorem of_safe (init : intact f t.f.mem) (h : Before f (safe f) n p t) :
    Before f (fun _ s => intact f s.f.mem) n p t ∧
    ∀ q u, run f n p t = some (q,u) → intact f u.f.mem := by
  induction n generalizing p t with
  | zero => simp [Before, run, init]
  | succ n ih =>
    rw [Before] at h ⊢
    refine ⟨⟨init, fun q u e => (ih (preserve init h.1 e) (h.2 q u e)).1⟩, ?_⟩
    intro q u e
    rw [run, Option.bind_eq_some_iff] at e
    obtain ⟨⟨r,v⟩,hv,he⟩ := e
    exact (ih (preserve init h.1 hv) (h.2 r v hv)).2 q u he

theorem run_eq_of_safe (init : intact f t.f.mem) (h : Before f (safe f) n p t) :
    run f n p t = Proc.run (text f) n p t := run_eq (of_safe init h).1

end FormLang.Machine.PhysicalFetch
