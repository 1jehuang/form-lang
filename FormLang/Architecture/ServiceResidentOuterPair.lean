import FormLang.Architecture.ServiceResidentOuterPost

namespace FormLang.Architecture.ServiceResidentWitnessElf.Outer
open Backend.X64 (XSt)
open ServiceResidentDma (reserved)
open ServicePilotLiveDecode (bytes)
open BootByteWalk (Bytes)

/-- Equal ordered requests preserve exterior agreement and determine all replies. -/
theorem Trace.separate {ram p m rs ram2 p2 n us}
    (a : Trace ram p m rs) (b : Trace ram2 p2 n us)
    (same : Hardware.ServiceDma.AgreeOutside reserved ram ram2)
    (order : ServiceResidentDma.requests p = ServiceResidentDma.requests p2) :
    Hardware.ServiceDma.AgreeOutside reserved m n ∧ rs = us := by
  obtain ⟨mem, replies⟩ := Hardware.ServiceDma.run_agree (ServiceResidentDma.requests p) same
  unfold Trace at b
  rw [← order] at b
  exact ⟨fun x hx => (a.1 x hx).trans ((mem x hx).trans (b.1 x hx).symm),
    a.2.trans (replies.trans b.2.symm)⟩

/-- The two cuts need not split the common request sequence at the same point. -/
theorem Post.separate {ram p w rs pc c k ie f q u m us ram2 p2 w2 rs2 pc2 c2 k2 ie2 f2 q2 u2 m2 us2}
    (a : Post ram p rs w pc c k) (b : Post ram2 p2 rs2 w2 pc2 c2 k2)
    (r : ServiceResidentBus.executeAt w pc ie f q = some (u,m,us))
    (s : ServiceResidentBus.executeAt w2 pc2 ie2 f2 q2 = some (u2,m2,us2))
    (same : Hardware.ServiceDma.AgreeOutside reserved ram ram2)
    (order : ServiceResidentDma.requests (p ++ ServiceResidentBus.events q) =
      ServiceResidentDma.requests (p2 ++ ServiceResidentBus.events q2)) :
    Hardware.ServiceDma.AgreeOutside reserved m m2 ∧ rs ++ us = rs2 ++ us2 :=
  (a.cut r).2.separate (b.cut s).2 same order

#print axioms Trace.separate
#print axioms Post.separate

end FormLang.Architecture.ServiceResidentWitnessElf.Outer
