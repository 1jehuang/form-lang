import FormLang.Stage2.HostedDriverExact
import FormLang.Stage2.HostPathScan

/-! The driver's reporting trace. At a host boundary `before` already contains
both arguments and the store at 9999. We choose the returning print reply,
which is *identical* to this RAM, not to the state before argument setup.
Bounds and the possibility of a physical service are separate obligations. -/
namespace FormLang.Stage2.HostedDriver
open Artifact (Bytes)

/-- The driver's scan does not require a legal file name, only a terminated
string. No byte past the first NUL is inspected. -/
structure LogPath (m : Mem) (p : Nat) (bs : Bytes) : Prop where
  lo : 100000 ≤ p
  hi : p < 200000
  short : bs.length < 4096
  words : HostPath.Through m p bs

/-- The ordinary success report dereferences the literal table at IDs 10
and 141. Only the physical write proof needs their content bounds. -/
structure LogLiteral (file : Mem) (id : Nat) : Prop where
  lo : 300000 ≤ file (1000 + id)
  hi : file (1000 + id) + file (2000 + id) ≤ 332768
  positive : 0 < file (2000 + id)
  bytes : ∀ i, i < file (2000 + id) → file (file (1000 + id) + i) < 256

/-- Outside the decimal buffer, the scale stack and the three port words,
even the *caller* leaves the post-publication RAM untouched. -/
def LogStable (i : Nat) : Prop :=
  (i < 3010 ∨ 3019 < i) ∧ (i < 3030 ∨ 3036 < i) ∧ i ≠ 9996 ∧ i ≠ 9997 ∧ i ≠ 9999

def LogFrame (m n : Mem) : Prop := ∀ i, LogStable i → n i = m i

namespace LogFrame
variable {m n u : Mem}

theorem refl (m : Mem) : LogFrame m m := fun _ _ => rfl

theorem trans (h : LogFrame m n) (k : LogFrame n u) : LogFrame m u :=
  fun i hi => (k i hi).trans (h i hi)

theorem store {a : Nat} (v : Nat) (off : ¬LogStable a) : LogFrame m (Isa.upd m a v) := by
  intro i hi
  exact ite_eq_right (show i ≠ a from fun eq => off (eq ▸ hi))

theorem status (h : LogFrame m n) : n 64 = m 64 := h 64 (by unfold LogStable; decide)

end LogFrame

/-- Exact command and RAM at every occurrence, relative to a common initial
memory `m`. Host-side printing has no scratch writes in caller RAM. -/
structure LogEvent (cmd : Nat) (m : Mem) (e : Event) : Prop where
  command : e.command = cmd
  port : e.before 9999 = cmd
  frame : LogFrame m e.before
  reply : e.after = e.before

def LogOnly (cmd : Nat) (m : Mem) (es : List Event) : Prop := ∀ e ∈ es, LogEvent cmd m e

variable {m n : Mem} {cmd : Nat} {es fs : List Event} {e : Event}

theorem LogEvent.status (h : LogEvent cmd m e) : e.before 64 = m 64 ∧ e.after 64 = m 64 :=
  ⟨h.frame.status, by rw [h.reply, h.frame.status]⟩

theorem LogOnly.replies (h : LogOnly cmd m es) : HostPort.Replies es := by
  intro e hit before
  rw [(h e hit).reply]
  exact before

theorem LogOnly.no_publish (h : LogOnly cmd m es) (ne : cmd ≠ 20) :
    ∀ e ∈ es, e.command ≠ 20 := fun e hit eq => ne ((h e hit).command.symm.trans eq)

/-- The two actual words consumed by the print service. -/
def logPair (e : Event) := (e.before 9996, e.before 9997)

namespace Reporting

/-- A checked path segment whose only port activity is returning prints. -/
structure Trace (cmd : Nat) (p : Code) (s : St) (q : Code) (t : St) (es : List Event) : Prop where
  run : Run p s q t es
  frame : LogFrame s.mem t.mem
  logs : LogOnly cmd s.mem es

variable {p q r : Code} {s t u : St}

theorem Trace.silent (run : Run p s q t []) (frame : LogFrame s.mem t.mem) :
    Trace cmd p s q t [] := ⟨run, frame, fun _ hit => nomatch hit⟩

theorem Trace.trans (h : Trace cmd p s q t es) (k : Trace cmd q t r u fs) :
    Trace cmd p s r u (es ++ fs) := by
  refine ⟨h.run.trans k.run, h.frame.trans k.frame, ?_⟩
  intro ev hit
  rcases List.mem_append.mp hit with left | right
  · exact h.logs ev left
  · have a := k.logs ev right
    exact { a with frame := h.frame.trans a.frame }

def event (s : St) (cmd : Nat) : Event :=
  ⟨cmd, Isa.upd s.mem 9999 cmd, Isa.upd s.mem 9999 cmd⟩

theorem issue {x : NamedScalar.Expr 20 true} (safe : HostPort.SafeExpr x s)
    (val : x.eval s = cmd) :
    Trace cmd (.scalar (.store (.lit 9999) x) :: p) s p (store s 9999 cmd) [event s cmd] := by
  subst cmd
  have frame : LogFrame s.mem (Isa.upd s.mem 9999 (x.eval s)) :=
    LogFrame.store _ (by unfold LogStable; decide)
  exact ⟨Run.port rfl _ trivial safe Run.refl, frame, by
    intro ev hit
    cases List.mem_singleton.mp hit
    exact ⟨rfl, rfl, frame, rfl⟩⟩

/-- Common state after setting the two arguments of a print. -/
def args (s : St) (a n : Nat) := store (store s 9996 a) 9997 n

theorem args_frame (s : St) (a n : Nat) : LogFrame s.mem (args s a n).mem :=
  (LogFrame.store a (by unfold LogStable; decide) (a := 9996)).trans
    (LogFrame.store n (by unfold LogStable; decide))

theorem pair (s : St) (a n cmd : Nat) : logPair (event (args s a n) cmd) = (a, n) := rfl

end Reporting
end FormLang.Stage2.HostedDriver
