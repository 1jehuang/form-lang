import FormLang.Architecture.ServicePilotProbePoint
import FormLang.Architecture.ServicePilotProbeRetire
import FormLang.Architecture.ServicePilotProbeReset

namespace FormLang.Architecture.ServicePilotProbeHandoff
open Backend.X64
open BootPair (token)
open BootByteWalk (Bytes)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotCallerFrame (before)
open ServicePilotReset (suspended)
open ServicePilotReturn (order)
open ServicePilotRecurring (counter)
open ServicePilotRestoreRaw (off byteTables)

def next (x out : XSt) := ServicePilotRestoreRaw.raw out x.m.mem

/-- The raw caller state retains the probe vector, without rearming normal service. -/
structure Handoff (ram : Bytes) (x : XSt) (v : Nat) (z out : XSt) : Prop where
  finished : ServicePilotProbeReset.Finished z out
  ra : z.m.mem (suspended z+48) = x.m.mem (x.r RSP)
  sp : (next x out).r RSP = x.r RSP + 8
  regs : ∀ k (hk : k < order.length), (next x out).r order[k] = x.r order[k]
  source : ServicePilotFrameMachine.Source pilot (next x out)
  peer : (next x out).m.mem (token false+16) = token true
  idle : (next x out).m.mem 0x113000 = 0
  vector : (next x out).m.mem 0x117000 = v
  count : counter (next x out) = counter x
  text : ServicePilotLiveDecode.Text (load pilot ram) (next x out)
  clean : ServicePilotRecurring.Cleared (next x out)

private theorem keep {y tr z} (r : ServicePilotProbeRetire.Retired y tr z) (a : Nat)
    (h : a = token false+8 ∨ a = token false+16 ∨ 0x113000 ≤ a) : z.m.mem a = y.m.mem a := by
  simp only [token, Bool.false_eq_true, ↓reduceIte] at h
  apply r.keep
  · intro t
    cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega
  · unfold BootInterrupt.current; omega
  · simp [token]; omega
  · omega

theorem finish {ram x v credit u y tr z} (p : ServicePilotProbePoint.Point ram x v credit u y)
    (s : ServicePilotCallerFrame.Saved x) (k : v = 6 ∨ v = 32)
    (r : ServicePilotProbeRetire.Retired y tr z) : ∃ out, Handoff ram x v z out := by
  have high (a : Nat) (ha : 0x117000 ≤ a) : z.m.mem a = (before x).m.mem a :=
    (keep r a (.inr (.inr (by omega)))).trans (p.controller a ha)
  have saved : suspended z = suspended (before x) := high 0x117010 (by decide)
  have room := s.room
  have vec := (keep r 0x117000 (.inr (.inr (by decide)))).trans p.vector
  obtain ⟨out,f⟩ := ServicePilotProbeReset.finish r.call.supervisor r.call.sp
    (saved.symm ▸ s.room) (saved.symm ▸ s.limit) (saved.symm ▸ s.align)
    r.allowed r.call.df (by omega)
  have t := f.retained
  refine ⟨out,f,?_,?_,?_,⟨byteTables t.tables _,?_⟩,?_,?_,?_,?_,?_,f.clean _⟩
  · rw [saved, high _ (by omega), s.ra]
  · exact f.post.sp.trans (by have := s.sp; omega)
  · intro i hi
    apply (f.post.regs i hi).trans
    rw [saved, high _ (by omega), s.regs i hi]
  · exact (off _ _ (by decide)).trans (t.root.trans ((keep r _ (.inl rfl)).trans
      (p.irq.root.trans p.irq.job)))
  · exact (off _ _ (by decide)).trans (t.peer.trans ((keep r _ (.inr (.inl rfl))).trans p.irq.peer))
  · exact (off _ _ (by decide)).trans (t.idle.trans ((keep r _ (.inr (.inr (by decide)))).trans p.idle))
  · exact (off _ _ (by decide)).trans (t.vector.trans vec)
  · unfold counter
    exact (off _ _ (by decide)).trans (f.count.trans ((high _ (by decide)).trans s.counter))
  · intro a lo hi
    have limit := s.limit
    exact (off _ _ (by unfold ServicePilotKeptMasked.Masked; omega)).trans
      ((f.caller a (by omega)).trans ((keep r a (.inr (.inr (by omega)))).trans (p.text a lo hi)))

#print axioms finish
end FormLang.Architecture.ServicePilotProbeHandoff
