import FormLang.Architecture.ServicePilotTickPoint
import FormLang.Architecture.ServicePilotTickRaw
import FormLang.Architecture.ServicePilotTickLocal

namespace FormLang.Architecture.ServicePilotTickComplete
open Backend.X64 Sys.KService
open Sys.X86Trap (St)
open ServicePilotInvokeSafety (SafeCall)
open ServicePilotRecurring (input)
open ServicePilotTickSync (Sync)

/-- The remaining guest trace and the caller observations share one actual exit. -/
structure Completion {ram s prev q next b u z out m}
    (_call : SafeCall ram s prev q next b u z out m)
    (v : St) (credit pc : Nat) (x : XSt) (k : Nat) (w o : XSt) : Prop where
  bound : k ≤ m
  path : ServicePilotLiveDecode.Trace pc x 0x2001a1 w (m-k)
  sync : Sync credit z w
  done : ServicePilotTickFinish.Done ram s prev q u w v o
  returned : ServicePilotHistory.Returned s prev q (ServicePilotTickRaw.result s prev q o) b
  idle : (ServicePilotTickRaw.result s prev q o).m.mem 0x113000 = 0
  same : ServicePilotTickOutcome.Same (input prev q s.layout) out o
  cache : ServicePilotReentry.Local (ServicePilotTickRaw.result s prev q o)

theorem finish {ram s prev q next b u z out m v credit pc y x k}
    {call : SafeCall ram s prev q next b u z out m}
    (r : ServicePilotTickPoint.Point call v credit pc y x k) :
    ∃ w o, Completion call v credit pc x k w o := by
  obtain ⟨n, w, add, path, sync⟩ :=
    ServicePilotTickReplay.remainder call r.matched.reference r.matched.sync
  obtain ⟨o, done⟩ := ServicePilotTickFinish.finish call sync r.cs
  obtain ⟨returned, idle, same⟩ := ServicePilotTickRaw.returned call sync done
  have cache := ServicePilotTickLocal.returned call sync done
    (ServicePilotTickPoint.along r.inactive path)
  exact ⟨w, o, by omega, by rwa [show m-k = n by omega], sync, done, returned, idle, same, cache⟩

#print axioms finish
end FormLang.Architecture.ServicePilotTickComplete
