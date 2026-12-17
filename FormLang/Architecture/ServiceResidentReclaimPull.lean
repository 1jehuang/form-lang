import FormLang.Architecture.ServiceResidentReclaimRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)

/-- Reload the packed mode byte and three spill words, then jump to the check. -/
theorem pull {x : XSt} (t : Text x.m.mem) (h : Warm x) :
    Trail 5 ⟨0x11e72c,x⟩ ⟨0x11e771,ServiceResidentReset.reload ServiceResidentReset.site x⟩ := by
  have read (d : Nat) (hd : d < 48) :=
    h.stack (x.r RSP + d) (by omega) (by omega) false
  refine Trail.join (k := 4) (fire (x := x) (at_11e72c t) (by decide) (read 39 (by decide))) ?_
  refine Trail.join (k := 3) (fire (pc := 0x11e732) (at_11e732 t) (by decide) (read 40 (by decide))) ?_
  refine Trail.join (k := 2) (fire (pc := 0x11e737) (at_11e737 t) (by decide) (read 16 (by decide))) ?_
  refine Trail.join (k := 1) (fire (pc := 0x11e73c) (at_11e73c t) (by decide) (read 8 (by decide))) ?_
  exact fire (x := ServiceResidentReset.reload ServiceResidentReset.site x)
    (pc := 0x11e741) (at_11e741 t) (by decide) trivial

#print axioms pull

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
