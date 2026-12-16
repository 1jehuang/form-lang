import FormLang.Architecture.ServiceResidentReusePrefix
import FormLang.Architecture.ServiceResidentReuseEdge

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

open BootByteWalk renaming Bytes → Ram

/-- Internal cuts use the image before the *whole* history and a prefix
of its actual reply log. No premise asks either interpreter to reach a cut. -/
structure Windows (ram : Ram) (prior : List Event) (rs : List Reply)
    (w : Plan) (h : Header) (t : Stream.Trace) (x y : XSt) : Prop where
  head : ∀ q p, w.front (opening h) = q ++ p → ∃ v out before rest,
    Enroll.Fabric.execute x w.enter (fun _ => 0x21) (offered t.input w.tail) q = some (v,out) ∧
    Outer.Trace ram (prior ++ events q) (Enroll.Fabric.memory v) (before ++ out) ∧
    rs = before ++ out ++ rest
  last : ∀ q p, w.back = q ++ p → ∃ v mem out before rest,
    ServiceResidentBus.executeAt (state y) 0x1003da w.leave ServiceResidentBus.faithful q =
      some (v,mem,out) ∧
    Outer.Trace ram (prior ++ w.prior ++ events q) mem (before ++ out) ∧
    rs = before ++ out ++ rest

theorem Run.windows {w mid h bs t u n x s y m rs} (r : Run w mid h bs t u n x s y m rs)
    {ram prior us} (pre : Outer.Trace ram prior mid us) (ws : List Reply) :
    Windows ram prior (us ++ (rs ++ ws)) w h t x y := by
  obtain ⟨front,_,_,_,enroll,_,shutdown,_⟩ := r.body
  constructor
  · intro q p cut
    rw [cut] at enroll
    obtain ⟨v,out,_,live,_,_⟩ := Enroll.Fabric.split enroll
    obtain ⟨seen,rest,logs⟩ := r.head cut live
    exact ⟨v,out,us,rest ++ ws,live,pre.join seen,by rw [logs]; simp only [List.append_assoc]⟩
  · intro q p cut
    cases live : ServiceResidentBus.executeAt (state y) 0x1003da w.leave ServiceResidentBus.faithful q with
    | none =>
      unfold ServiceResidentBus.executeAt at live shutdown
      rw [cut, ServiceResidentBus.join, live] at shutdown
      contradiction
    | some z =>
      obtain ⟨v,mem,out⟩ := z
      obtain ⟨first,rest,seen,logs⟩ := r.last cut live
      refine ⟨v,mem,out,us ++ first,rest ++ ws,rfl,?_,?_⟩
      · rw [List.append_assoc, List.append_assoc]
        exact pre.join seen
      · rw [logs]; simp only [List.append_assoc]

/-- Select any visit, including after an arbitrary mixture of failed
reservations and completed boots. The windows describe this very run. -/
theorem Path.windows {p env i a ram ps v qs z m rs es}
    (r : Path p env i a ram (ps ++ .boot v :: qs) z m rs es) :
    let w := env (i + count ps)
    ∃ b mid us fs h init bs t u n x s y after vs,
      Path p env i a ram ps b mid us fs ∧ (0 < count ps → ServiceResidentWipe.Cleared mid) ∧
      start? v.header v.initial = some (h,init) ∧ init.lookup v.slot = some b ∧
      Verified h init v.turns u n bs t ∧ Run w mid h bs t u n x s y after vs ∧
      Windows ram (history env i ps) rs w h t x y := by
  obtain ⟨b,_,mid,after,us,vs,ws,fs,_,_,pre,one,_,log,_,clear,_⟩ := r.edge
  obtain ⟨h,init,bs,t,u,n,x,s,y,start,atSlot,_,verified,_,_,run⟩ := one
  exact ⟨b,mid,us,fs,h,init,bs,t,u,n,x,s,y,after,vs,pre,clear,start,atSlot,verified,run,
    log.symm ▸ run.windows pre.devices ws⟩

#print axioms Run.windows
#print axioms Path.windows

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
