import FormLang.Architecture.ServiceResidentReclaimRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)

/-- Five live wrapper fetches from guest return through the reset CALL. -/
theorem push {x : XSt} (t : Text x.m.mem) (h : ServiceResidentReset.CallReady x) :
    Trail 5 ⟨0x11e713,x⟩ ⟨0x1006c0,ServiceResidentReset.enter x⟩ := by
  have lo := h.lo
  have hi := h.hi
  let sp := x.r RSP
  let a := (touch x (sp+24)).set 7 (x.m.mem (sp+24))
  let b := a.set 6 256
  let c := Dispatch.Low.put (touch b (sp+16)) (sp+16) (b.r 0)
  let d := Dispatch.Low.put (touch c (sp+8)) (sp+8) (c.r 2)
  have tc : Text c.m.mem := t.write (a := sp+16) (v := b.r 0) (by omega)
  have td : Text d.m.mem := tc.write (a := sp+8) (v := c.r 2) (by omega)
  have p := fire (x := x) (at_11e713 t) (by decide) (h.stack (sp+24) (by omega) (by omega) false)
  have q := fire (x := a) (at_11e718 t) (by decide) trivial
  have r := fire (x := b) (at_11e71d t) (by decide) (h.stack (sp+16) (by omega) (by omega) true)
  have s := fire (x := c) (at_11e722 tc) (by decide) (h.stack (sp+8) (by omega) (by omega) true)
  have u := fire (x := d) (at_11e727 td) (by decide) (h.stack (sp-8) (by omega) (by omega) true)
  change Trail 1 ⟨0x11e727,d⟩ ⟨0x11e727 + 5 - 0x1e06c,BootCallSite.call d 0x11e72c⟩ at u
  rw [show 0x11e727 + 5 - 0x1e06c = 0x1006c0 by decide] at u
  exact p.join (q.join (r.join (s.join u)))

#print axioms push

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
