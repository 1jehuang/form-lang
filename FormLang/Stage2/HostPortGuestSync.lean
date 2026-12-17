import FormLang.Stage2.HostPortGuestTransport
import FormLang.Stage2.TermParserGuestWord

/-!
# Two logical traces of the same returning guest

The record monitor sees an unbounded Form memory. The native execution
sees just 27 homes and the mapped guest extent. Use the same physical
suffix to interpret both sets of logical records, rather than assuming
that the unobservable extensions of their memories agree. The return
excludes a guard failure at each reached load or store.
-/
namespace FormLang.Stage2.HostPort.Replay
open Artifact (Bytes)
open LinuxExec LinuxSeed
open TermParserGuest (Records Clean after_native)

variable {bs : Bytes} {w : Window} {initial z : State} {s t v : Isa.MSt}
  {id start k n r : Nat} {code : List Isa.Instr} {pc dst : Int} {i : Isa.Instr}

/-- The suffix may get shorter on every step, but the two abstract
records must always describe the very same physical state. -/
def Sync (bs : Bytes) (w : Window) (initial z : State) (start : Nat) (pc : Int)
    (s t : Isa.MSt) : Prop :=
  ∃ x n, Rel w initial s x ∧ Rel w initial t x ∧ Steps bs w.env (place start pc) x returnIP z n

theorem Sync.reg (h : Sync bs w initial z start pc s t) (hr : r ≤ 26) : s.regs r = t.regs r := by
  obtain ⟨_,_,a,b,_⟩ := h
  exact (a.regs r hr).symm.trans (b.regs r hr)

private theorem Sync.control (h : Sync bs w initial z start pc s t) (ok : supported i = true) :
    next pc s i = next pc t i ∧ ticks s i = ticks t i := by
  cases i with
  | basic b =>
    cases b with
    | st =>
      simp only [supported,decide_eq_true_eq] at ok
      rw [ticks,ticks,h.reg ok.1]; exact ⟨rfl,rfl⟩
    | _ => exact ⟨rfl,rfl⟩
  | bz =>
    simp only [supported,decide_eq_true_eq] at ok
    simp only [next,Isa.stepI,ticks,h.reg ok.1,and_self]
  | jmp => exact ⟨rfl,rfl⟩

theorem Sync.step (h : Sync bs w initial z start pc s t) (g : Guest bs id start code)
    (f : Isa.fetch code pc = some i) : next pc s i = next pc t i ∧
      Sync bs w initial z start (next pc s i) (effect s i) (effect t i) := by
  obtain ⟨move,time⟩ := h.control (g.fetched f).1
  obtain ⟨x,n,a,b,run⟩ := h
  obtain ⟨u,left,l⟩ := g.advance f a (permitted g f a run)
  obtain ⟨v,right,r⟩ := g.advance f b (permitted g f b run)
  rw [← time] at right
  have eq := (left.unique right).2
  subst v
  obtain ⟨_,_,file,_⟩ := g.embedded
  obtain ⟨m,tail,_⟩ := after_native file left run
  exact ⟨move,u,m,l,r,tail⟩

/-- Synchronize an arbitrary reached prefix, including any wrapping
shifts before the command whose additions are being checked. -/
theorem Sync.along (h : Sync bs w initial z start pc s t) (g : Guest bs id start code)
    (path : Records code pc s dst v k) :
    ∃ u, Records code pc t dst u k ∧ Sync bs w initial z start dst v u := by
  induction path generalizing t with
  | refl => exact ⟨_,.refl,h⟩
  | step f _ ih =>
    obtain ⟨move,there⟩ := h.step g f
    obtain ⟨u,tail,rel⟩ := ih there
    rw [move] at tail
    exact ⟨u,.step f tail,rel⟩

/-- A local check with a fixed number of rows transfers using only the
actual two operand homes of each reached ADD. -/
theorem Sync.clean (h : Sync bs w initial z start pc s t) (g : Guest bs id start code)
    (clear : Clean code pc t n) : Clean code pc s n := by
  intro j a k d l r path bound add
  obtain ⟨b,other,pair⟩ := h.along g path
  have ok := (g.fetched add).1
  simp only [supported,decide_eq_true_eq] at ok
  rw [pair.reg ok.2.1,pair.reg ok.2.2]
  exact clear other bound add

end FormLang.Stage2.HostPort.Replay
