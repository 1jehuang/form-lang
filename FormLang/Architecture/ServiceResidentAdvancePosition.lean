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
open Sys.KReady.X64 (addr)

theorem Passage.position {origin x e c g gs z y} (q : Passage origin x e c (g::gs) z y) :
    c.owner = g.frame.owner ∧ c.owner ≠ e.frame.owner ∧ 1 ≤ c.probes ∧ c.probes ≤ 15 ∧
    c.owner = (e.frame.owner+c.probes)%16 ∧ c.output.mem CUR = Sys.Kernel.rec c.owner ∧
    y.r 5 = g.frame.owner ∧ y.m.mem (0x600400+32*g.frame.owner) = 0 ∧
    ∀ {k u}, k < ticks c (g::gs) → run k (start z) = some u →
      u.cpu.m.mem (0x600400+32*g.frame.owner) = 1 := by
  have h : Chosen (Echo.machine z) y (remaining x e) c := q.result
  have next : c.output.regs 20 = 1 ∧ c.owner = g.frame.owner := q.source.next
  obtain ⟨ne,lo,hi,pos,cur⟩ := different q.source.owner q.source.mask q.source.call next.1 h.pick
  obtain ⟨w,span,accepted⟩ := h.guard
  obtain ⟨lt,set,mem,idx,_⟩ := accepted.cleared
  refine ⟨next.2,ne,lo,hi,pos,cur,idx.trans next.2,?_,?_⟩
  · rw [← next.2,mem]; simp [X86.upd]
  intro k u early path
  rw [← next.2]
  have off : ¬ Scheduler.Private (0x600400+32*c.owner) := by unfold Scheduler.Private; omega
  have away : 0x600400+32*c.owner ≠ addr CUR := by unfold addr CUR Sys.KReady.X64.base; omega
  exact ((q.route.before early path).1 _ off away).trans ((span.last _ off away).symm.trans set)

#print axioms Passage.position

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
