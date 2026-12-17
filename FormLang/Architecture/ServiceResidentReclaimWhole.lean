import FormLang.Architecture.ServiceResidentReclaimPush
import FormLang.Architecture.ServiceResidentReclaimPull
import FormLang.Architecture.ServiceResidentReclaimReturned
import FormLang.Architecture.ServiceResidentReclaimBack
import FormLang.Architecture.ServiceResidentReclaimSuffix
import FormLang.Architecture.ServiceResidentReclaimLift
import FormLang.Architecture.ServiceResidentReclaimScan
import FormLang.Architecture.ServiceResidentReclaimObserve

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
open ServiceResidentReset (enter loads reload site Reloaded Post)

/-- The same CPUs occur on both sides of each call boundary. None of
these equalities requires reinstalling code, memory or translations. -/
structure Reset (x y : XSt) : Prop where
  pre : Ready x
  object : Object x.m.mem
  text : Code x.m.mem
  path : Path x 4126 ⟨0x11e713,x⟩ ⟨0x11ea01,y⟩
  post : Post x y
  called : drive 5 ⟨0x11e713,x⟩ = some ⟨0x1006c0,enter x⟩
  phases : ∃ w z, AtRet x w ∧ Reloaded x w z ∧
    drive 2840 ⟨0x11e713,x⟩ = some ⟨0x100723,w⟩ ∧
    drive 2841 ⟨0x11e713,x⟩ = some ⟨0x11e72c,exec1 .ret w⟩ ∧
    drive 2846 ⟨0x11e713,x⟩ = some ⟨0x11e771,z⟩ ∧
    Path x 1280 ⟨0x11e771,z⟩ ⟨0x11ea01,y⟩ ∧
    Trail 1285 ⟨0x11e72c,exec1 .ret w⟩ ⟨0x11ea01,y⟩

/-- Refine the original post-guest trace to live fetch, including the
translated RET. Reuse the terminal readback witness, not a new scan. -/
theorem certified {x y} (pre : Ready x) (obj : Object x.m.mem) (text : Code x.m.mem)
    (a : ServiceResidentReset.Trace resident x 0x11ea01 y 4126) : Reset x y := by
  obtain ⟨_,w,r,ret,l,s⟩ := a.witness pre
  obtain ⟨code,hot,stack,sp⟩ := returned pre r text
  have p := (push (attached text) pre.toCallReady).path (x := x) pre.toStack rfl (fun _ _ => rfl)
  have u := p.join (body pre obj r)
  have v := u.join (back pre obj r)
  let z := loads (exec1 .ret w)
  have eq : z = reload site (exec1 .ret w) := reloaded r ret
  have rd := pull (attached code) hot
  rw [← eq] at rd
  have loaded := v.join (rd.path (x := x) stack sp r.frame)
  have tt : Text z.m.mem := by rw [eq]; exact attached code
  have room : Stack z := ⟨by rw [show z.r RSP = _ from l.sp]; exact pre.lo,
    by rw [show z.r RSP = _ from l.sp]; exact pre.hi,
    by rw [show z.r RSP = _ from l.sp]; exact pre.align⟩
  have rest := (scan s tt).path (x := x) room l.sp
    (fun a h => (congrFun l.memory a).trans (r.frame a h))
  exact ⟨pre,obj,text,loaded.join rest,(a.result pre).2.2,p.drive,w,z,r,l,
    u.drive,v.drive,loaded.drive,rest,rd.join (scan s tt)⟩

#print axioms certified

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
