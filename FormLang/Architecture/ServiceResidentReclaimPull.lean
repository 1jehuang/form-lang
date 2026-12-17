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
  let a := (touch x (x.r RSP+39)).set 8 (Scrub.Low.byte x (x.r RSP+39))
  let b := (touch a (x.r RSP+40)).set 9 (x.m.mem (x.r RSP+40))
  let c := (touch b (x.r RSP+16)).set 0 (x.m.mem (x.r RSP+16))
  let d := (touch c (x.r RSP+8)).set 2 (x.m.mem (x.r RSP+8))
  have p : Trail 1 ⟨0x11e72c,x⟩ ⟨0x11e732,a⟩ :=
    fire (x := x) (at_11e72c t) (by decide) (read 39 (by decide))
  have q : Trail 1 ⟨0x11e732,a⟩ ⟨0x11e737,b⟩ :=
    fire (x := a) (at_11e732 t) (by decide) (read 40 (by decide))
  have r : Trail 1 ⟨0x11e737,b⟩ ⟨0x11e73c,c⟩ :=
    fire (x := b) (at_11e737 t) (by decide) (read 16 (by decide))
  have s : Trail 1 ⟨0x11e73c,c⟩ ⟨0x11e741,d⟩ :=
    fire (x := c) (at_11e73c t) (by decide) (read 8 (by decide))
  have u : Trail 1 ⟨0x11e741,d⟩ ⟨0x11e771,d⟩ :=
    fire (x := d) (at_11e741 t) (by decide) trivial
  exact p.join (q.join (r.join (s.join u)))

#print axioms pull

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
