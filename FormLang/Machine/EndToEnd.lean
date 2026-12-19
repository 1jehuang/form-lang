import FormLang.Machine.ColdStart
import FormLang.Machine.SessionStep

/-! Arbitrary, possibly nonterminating executions of *one admitted ELF*.
    Time is counted in matched source cutpoints, not CPU cycles. Hardware
    inputs can vary on every step. The target is a partial deterministic
    interpreter: an invalid address, target or decode is not a proof of
    successful execution. See Supervisor.fault for the division frontier.
    All dynamic hypotheses are about the source side and environment. -/
namespace FormLang.Machine.EndToEnd
open Proc Spine Supervisor Session

structure World where
  ram : BootPages.RAM
  arg : Word
  cpu : CPU
  bank : Ports.Bank
  cr0 : Nat
  input : Nat → Session.Input

def spec (f : File) (k : Kernel.Image) (w : World) : Nat → State Out
  | 0 => ColdStart.source f k w.ram w.arg w.cpu w.bank
  | n+1 => advance k (w.input n) (spec f k w n)

def machine (f : File) (k : Kernel.Image) (w : World) : Nat → Option (State Native)
  | 0 => ColdStart.target f w.ram w.arg w.cpu w.bank w.cr0
  | n+1 => (machine f k w n).bind (perform f k (w.input n))

def Defined (f : File) (k : Kernel.Image) (w : World) (n : Nat) :=
  ∀ j < n, Session.Allowed f k (spec f k w j) (w.input j)

/-- The observed state includes all RAM (including stack scratch), not only
    the requested user result. Private temporaries in CPU registers need
    not agree; Link also covers all ABI-visible values used subsequently. -/
structure Observation where
  point : Nat ⊕ Supervisor.End
  ram : RAM
  bank : Ports.Bank
  events : List Ports.Event

def observe {α} (pc : α → Nat) (mem : α → RAM) (s : State α) : Observation :=
  match s.out.next with
  | .inside x => ⟨.inl (pc x), mem x, s.out.bank, s.out.events⟩
  | .outside stop m => ⟨.inr stop, m, s.out.bank, s.out.events⟩

def readSpec := observe Out.pc (fun x => x.frame.mem)
def readCPU := observe (α := Native) Prod.fst (fun p => p.2.f.mem)

def Normal (z : Observation) := match z.point with
  | .inr e => Supervisor.Normal e
  | .inl _ => True

variable {i : Inputs} {f : File} {k : Kernel.Image} {sz : Sizes} {w : World} {n : Nat}

theorem observed {s : State Out} {t : State Native} {m : BootPages.RAM}
    (link : Link f k sz m s t) :
    readCPU t = readSpec s ∧ Normal (readSpec s) ∧ PhysicalFetch.intact f (readSpec s).ram := by
  have pair := link.pair.next
  unfold readCPU readSpec observe
  rw [link.pair.state,link.pair.events]
  cases a : s.out.next <;> cases b : t.out.next <;> rw [a,b] at pair <;> cases pair
  · rename_i r
    exact ⟨by simp only [r.agree.1,r.agree.2.1],trivial,r.text⟩
  · exact ⟨rfl,by assumption,by assumption⟩

/-- No PC, continuation, installed IDT, target progress, stack-value or
    callee-preservation hypothesis. Reestablish all of them by induction. -/
theorem linked (h : Kernel.Admitted i f k) (z : Sized k sz)
    (ok : Defined f k w n) :
    ∃ t, machine f k w n = some t ∧ Link f k sz w.ram (spec f k w n) t := by
  induction n with
  | zero => exact ColdStart.linked h sz w.ram w.arg w.cpu w.bank w.cr0
  | succ n ih =>
    obtain ⟨t,ht,l⟩ := ih fun j hj => ok j (by omega)
    rw [machine,ht,Option.bind_some,spec]
    exact Session.step h z l _ (ok n (by omega))

/-- Source and target observations agree in both directions after every
    defined prefix. This includes actual return PCs, event streams, every
    user register, all physical frame bytes and the projected device state. -/
theorem execute (file : Kernel.admit i f = .ok k) (ok : Defined f k w n) :
    (machine f k w n).map readCPU = some (readSpec (spec f k w n)) ∧
    Normal (readSpec (spec f k w n)) ∧ PhysicalFetch.intact f (readSpec (spec f k w n)).ram ∧
    Guard.Keep (BootRAM.pushed f w.ram) (readSpec (spec f k w n)).ram := by
  have h := Kernel.admitted file
  obtain ⟨sz,z⟩ := SlotFit.valid h.slots
  obtain ⟨t,eq,l⟩ := linked h (sz := sz) z ok
  obtain ⟨obs,safe,text⟩ := observed l
  rw [eq,Option.map_some,obs]
  refine ⟨rfl,safe,text,?_⟩
  have g := l.gates
  unfold readSpec observe
  cases r : (spec f k w n).out.next <;> rw [r] at g <;> exact g

/-- Pointwise equality of infinite observational streams, with no
    termination hypothesis for the supervisor, device or user program. -/
theorem forever (file : Kernel.admit i f = .ok k)
    (safe : ∀ j, Session.Allowed f k (spec f k w j) (w.input j)) :
    (fun n => (machine f k w n).map readCPU) = (fun n => some (readSpec (spec f k w n))) := by
  funext n
  exact (execute file (w := w) (n := n) fun j _ => safe j).1

end FormLang.Machine.EndToEnd
