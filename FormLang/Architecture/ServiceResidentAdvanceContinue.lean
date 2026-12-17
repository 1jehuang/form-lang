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

/-- The live ACK chooses the right caller without a branch assumption.
Use the *next* invocation for the recorded cursor, not a fresh witness. -/
theorem proceed (p : Echo.Receipt ram f nonce st d j ops x e a v bank fs t n z)
    (saved : Refusal.Anchor origin x) (h : Ticket x e c gs) :
    ∃ y, Passage origin x e c gs z y := by
  have arm := armed p saved
  have ready := active p h.table
  have port := p.final.2.2.2.2.2.2.1
  have pc : z.pc = if remaining x e = 0 then 0x11eb05 else 0x11e541 := p.endpoint.2.1
  cases gs with
  | nil =>
    obtain ⟨w,idle⟩ := empty arm.code arm.sp arm.zero port ready h.call h.next
    refine ⟨w,h,arm,mapped p _,idle,?_,idle.frame,moved arm idle.frame idle.regs.2.2.2,idle.ports⟩
    rw [start,pc,ite_eq_left (show remaining x e = 0 from idle.zero)]
    exact idle.path.toRoute
  | cons g gs =>
    have yes : c.output.regs 20 = 1 := h.next.1
    obtain ⟨w,hit⟩ := selected arm.code arm.sp ready h.call yes
    have f := hit.pick.frame
    have zero := (Refusal.picked hit.pick (f.sp.trans arm.sp)).trans arm.zero
    refine ⟨w,h,arm,mapped p _,hit,?_,f,moved arm f zero,Transmit.picked port hit.pick⟩
    rw [start,pc,ite_eq_right (show remaining x e ≠ 0 from hit.pick.nonzero)]
    exact hit.path

/-- Defined at every cut through the first selector exit and at no
longer length. At a strict cut the next step is also authorized. -/
theorem Passage.cut (q : Passage origin x e c gs z y) (k : Nat) :
    (run k (start z) ≠ none ↔ k ≤ ticks c gs) ∧
    ((∃ u, run k (start z) = some u ∧ Terminal u) ↔ k = ticks c gs) ∧
    ∀ u, run k (start z) = some u →
      run (ticks c gs-k) u = some (finish gs y) ∧
      (k < ticks c gs → Keeps (Echo.machine z) u.cpu ∧ Checked u) := by
  obtain ⟨le,last,resume⟩ := first q.route.path (terminal _ _) k
  exact ⟨le,last,fun u h => ⟨resume u h,fun lt => q.route.before lt h⟩⟩

#print axioms proceed
#print axioms Passage.cut

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
