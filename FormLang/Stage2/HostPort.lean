import FormLang.Stage2.NamedControlRun

/-!
# Named execution of a ported host slot

A command is visible exactly at a store to word 9999. `before` includes
that store. `after` is the service's reply in the same address space.
Paths prescribe an ordered dialogue, not permission to answer it. The
service contract is a separate obligation on these very events. In
particular it cannot choose any next label or alter the named registers.
-/
namespace FormLang.Stage2.HostPort
open NamedControl (Cmd Test)
open NamedScalar (State Expr)
open NamedParse (Bytes)

structure Event where
  command : Nat
  before : Nat → Nat
  after : Nat → Nat

def Bounded (m : Nat → Nat) : Prop := ∀ i, i < 33554432 → m i < 2^64

/-- The argument to a service is all *earlier* events, oldest first.
This allows stateful and nondeterministic replies without identifying two
requests that happen to write the same command. -/
abbrev Service := List Event → Event → Prop

inductive Dialogue (service : Service) : List Event → List Event → Prop where
  | nil {history} : Dialogue service history []
  | cons {history ev es} (ok : service history ev)
      (tail : Dialogue service (history ++ [ev]) es) : Dialogue service history (ev :: es)

namespace Dialogue
variable {service : Service} {history es fs : List Event}

theorem trans (first : Dialogue service history es)
    (next : Dialogue service (history ++ es) fs) : Dialogue service history (es ++ fs) := by
  induction first with
  | nil => simpa using next
  | cons ok _ ih => exact .cons ok (ih (by simpa using next))

theorem split (both : Dialogue service history (es ++ fs)) :
    Dialogue service history es ∧ Dialogue service (history ++ es) fs := by
  induction es generalizing history with
  | nil => exact ⟨.nil, by simpa using both⟩
  | cons ev es ih =>
    cases both with
    | cons ok tail =>
      obtain ⟨first,next⟩ := ih tail
      exact ⟨.cons ok first, by simpa using next⟩

end Dialogue

variable {n : Nat}

def setReg (s : State n) (r : Fin n) (v : Nat) : State n :=
  {s with regs := fun i => if i = r then v else s.regs i}

def store (s : State n) (a v : Nat) : State n := {s with mem := Isa.upd s.mem a v}

def serve (s : State n) (after : Nat → Nat) : State n := {s with mem := after}

inductive Step (p : List (Cmd n)) :
    List (Cmd n) → State n → List (Cmd n) → State n → List Event → Prop where
  | assign {rest s i e} :
      Step p (.scalar (.assign i e) :: rest) s rest (setReg s i (e.eval s)) []
  | store {rest s} {addr e : Expr n true} (off : addr.eval s ≠ 9999) :
      Step p (.scalar (.store addr e) :: rest) s rest (HostPort.store s (addr.eval s) (e.eval s)) []
  | port {rest s} {addr e : Expr n true} (hit : addr.eval s = 9999) (after : Nat → Nat) :
      Step p (.scalar (.store addr e) :: rest) s rest (serve s after)
        [⟨e.eval s, Isa.upd s.mem 9999 (e.eval s), after⟩]
  | label {x rest s} : Step p (.label x :: rest) s rest s []
  | jump {pre x next rest s} (defn : p = pre ++ .label x :: next) :
      Step p (.jump x :: rest) s next s []
  | yes {pre x next rest s a} (defn : p = pre ++ .label x :: next) (hit : a.holds s = true) :
      Step p (.branch a x :: rest) s next s []
  | no {x rest s a} (miss : a.holds s = false) :
      Step p (.branch a x :: rest) s rest s []

inductive Path (p : List (Cmd n)) :
    List (Cmd n) → State n → List (Cmd n) → State n → List Event → Prop where
  | refl {q s} : Path p q s q s []
  | step {q s r t u z es fs} :
      Step p q s r t es → Path p r t u z fs → Path p q s u z (es ++ fs)

namespace Path
variable {p q r u pre next : List (Cmd n)} {s t z : State n} {es fs : List Event}
  {i : Fin n} {addr e : Expr n true} {x : Bytes} {a : Test n}

theorem single (one : Step p q s r t es) : Path p q s r t es := by
  simpa using step one .refl

theorem trans (head : Path p q s r t es) (tail : Path p r t u z fs) :
    Path p q s u z (es ++ fs) := by
  induction head with
  | refl => exact tail
  | step one _ ih => rw [List.append_assoc]; exact step one (ih tail)

theorem thenSilent (head : Path p q s r t es) (tail : Path p r t u z []) :
    Path p q s u z es := by simpa using head.trans tail

theorem assign (tail : Path p q (setReg s i (e.eval s)) r t es) :
    Path p (.scalar (.assign i e) :: q) s r t es := step .assign tail

theorem store (off : addr.eval s ≠ 9999)
    (tail : Path p q (HostPort.store s (addr.eval s) (e.eval s)) r t es) :
    Path p (.scalar (.store addr e) :: q) s r t es := step (.store off) tail

theorem port (hit : addr.eval s = 9999) (after : Nat → Nat)
    (tail : Path p q (serve s after) r t es) :
    Path p (.scalar (.store addr e) :: q) s r t
      (⟨e.eval s, Isa.upd s.mem 9999 (e.eval s), after⟩ :: es) := step (.port hit after) tail

theorem label (tail : Path p q s r t es) : Path p (.label x :: q) s r t es :=
  step .label tail

theorem jump (defn : p = pre ++ .label x :: next) (tail : Path p next s r t es) :
    Path p (.jump x :: q) s r t es := step (.jump defn) tail

theorem yes (defn : p = pre ++ .label x :: next) (hit : a.holds s = true)
    (tail : Path p next s r t es) : Path p (.branch a x :: q) s r t es :=
  step (.yes defn hit) tail

theorem no (miss : a.holds s = false) (tail : Path p q s r t es) :
    Path p (.branch a x :: q) s r t es := step (.no miss) tail

/-- Every occurrence records the value really written to the port. -/
theorem issued (path : Path p q s r t es) (ev : Event) (mem : ev ∈ es) :
    ev.before 9999 = ev.command := by
  induction path with
  | refl => contradiction
  | step one _ ih =>
    rcases List.mem_append.mp mem with h | h
    · cases one <;> try contradiction
      cases List.mem_singleton.mp h
      simp [Isa.upd]
    · exact ih h

end Path
end FormLang.Stage2.HostPort
