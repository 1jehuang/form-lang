import FormLang.Architecture.ServiceResidentReusePath
import FormLang.Architecture.ServiceResidentReuseReady
import FormLang.Architecture.ServiceResidentReuseClock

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

/-- For any approved exchange history, first-ready serial I/O and faithful
cleanup give an exact projected run for every plan and incoming image.
No horizon bound beyond the verified session is required. -/
theorem run {h init turns u n bs t} (v : Verified h init turns u n bs t) (w : Plan) (ram : Ram) :
    ∃ x s y m rs, Run w ram h bs t u n x s y m rs := by
  obtain ⟨x,boot⟩ := Startup.boot ram w.cpu w.setup
  obtain ⟨receipt,scheduled⟩ := ready boot v w.inputs w.tail
  obtain ⟨base,paid,price⟩ := clock scheduled
  have budget : ticks (w.front (opening h)) = Enroll.price base.reads h :=
    (w.clock _).trans price.symm
  obtain ⟨s,front,rounds,y,k,executed,served⟩ :=
    Outer.windows (Enroll.Fabric.contract boot) paid w.enter _ budget
  obtain ⟨m,back,done,cleared,trace⟩ := served.terminal.complete w.leave w.back w.cost
  rw [w.order] at trace
  exact ⟨x,s,y,m,front ++ back,boot,receipt,⟨front,rounds,k,back,executed,served,done,rfl⟩,cleared,trace⟩

theorem visit {b : Visit} {a z} (ok : b.run a = some z) (w : Plan) (ram : Ram) :
    ∃ m rs es, One w ram b a z m rs es := by
  obtain ⟨h,init,u,n,start,found,approved,last⟩ := Visit.run_iff.mp ok
  obtain ⟨bs,t,v⟩ := verify start approved
  obtain ⟨x,s,y,m,rs,first⟩ := run v w ram
  exact ⟨m,rs,_,h,init,bs,t,u,n,x,s,y,start,found,approved,v,last,rfl,first⟩

/-- Reuse the actual byte output in the recursive call, including the case
of a changed owner index. No CPU, guest or RAM is introduced for a gap. -/
theorem play {p a ps z} (ok : replay p a ps = some z) (env : Nat → Plan) (i : Nat) (ram : Ram) :
    ∃ m rs es, Path p env i a ram ps z m rs es := by
  induction ps generalizing a i ram with
  | nil =>
    change some a = some z at ok
    cases ok
    exact ⟨_,_,_,.nil _ _ _⟩
  | cons part ps ih =>
    obtain ⟨b,first,more⟩ := (Restart.split (xs := [part]) (ys := ps)).mp ok
    simp [replay,List.foldlM_cons] at first
    cases part with
    | boot v =>
      obtain ⟨mid,_,_,head⟩ := visit (b := v) first (env i) ram
      obtain ⟨_,_,_,tail⟩ := ih more (i+1) mid
      exact ⟨_,_,_,.boot head tail⟩
    | gap g =>
      obtain ⟨_,_,_,tail⟩ := ih more i ram
      exact ⟨_,_,_,.gap (g := g) first tail⟩

#print axioms run
#print axioms visit
#print axioms play

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
