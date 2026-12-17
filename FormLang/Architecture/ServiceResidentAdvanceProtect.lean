import FormLang.Architecture.ServiceResidentAdvancePath

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}

/-- Every successful cut in the fixed 64-bit resident projection. -/
theorem Passage.clean (q : Passage origin x e c gs z y)
    (p : Echo.Receipt ram f nonce st d j ops x e a v bank fs t n z)
    {k u} (r : run k (start z) = some u) :
    Controller.Sanitized ram e fs u.cpu ∧ Admission.Holds bank u.cpu ∧ Code u.cpu.m.mem ∧
    u.cpu.m.mem 0x11b400 = e.number ∧ u.cpu.m.mem 0x11b408 = nonce ∧
    Intake.Pending u.cpu (gs.map Entry.frame) := by
  have bound := (first q.route.path (terminal gs y) k).1.mp (by rw [r]; exact nofun)
  have mem : ∀ b, ¬Scheduler.Private b → ¬Scheduler.GP b →
      u.cpu.m.mem b = (Echo.machine z).m.mem b := by
    intro b off gp
    rcases Nat.lt_or_eq_of_le bound with lt | eq
    · exact (q.route.before lt r).1 b off (by rintro rfl; exact gp (by unfold Scheduler.GP; decide))
    · rw [eq, q.route.path] at r
      rw [← Option.some.inj r, cpu]
      exact q.frame.keep b gp off
  obtain ⟨s,h,num,session,_,code,_⟩ := p.final
  obtain ⟨s',h',code',num',session'⟩ := preserved s h code q.source.owner mem
  exact ⟨s', h', code', num'.trans num, session'.trans session,
    (pending p q.source.waiting).transport fun b lo hi =>
      mem b (by unfold Scheduler.Private; omega) (by unfold Scheduler.GP; omega)⟩

#print axioms Passage.clean
end FormLang.Architecture.ServiceResidentWitnessElf.Advance
