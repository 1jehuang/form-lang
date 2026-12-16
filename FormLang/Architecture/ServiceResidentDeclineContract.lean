import FormLang.Architecture.ServiceResidentDeclineRefused

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)
open ServiceResidentWipe ServiceResidentBus
open Enroll.Fabric (overlay)

/-- A complete batch is syntactically valid, not necessarily approved by a
principal. Only the separate checked stream supplies authorization evidence. -/
structure Received (ram : BootByteWalk.Bytes) (x : XSt) (ie : Bool) (st d : Status)
    (f : Mask.Supply) (q : List Pulse) (s : S) (h : Header) : Prop where
  input : Dispatch ram x ie st d f q s h
  result : (∃ b j y v, Opening ram x h b st d s j ∧ Loaded ram x h b st d s j y v ∧
      Segment ram x ie st d f q (price b s.reads j) s v ∧
      ∀ r l, decline x ie st d f q r l = none) ∨
    ∃ k u v, Refused ram x ie st d f q s h k u v

def Contract (ram : BootByteWalk.Bytes) (x : XSt) : Prop :=
  ∀ {ie st d f q z rs}, Done.Bus.execute x ie st d f q = some (.active z,rs) →
    z.pc = 0x11e4c0 → ∃ s h, z = overlay (Nonce.Shared.traffic x q).1 s ∧
      rs = (Nonce.Shared.traffic x q).2 ∧ Received ram x ie st d f q s h

theorem contract {ram cpu plan x} (boot : Startup.Run ram cpu plan x) : Contract ram x := by
  intro ie st d f q z rs actual pc
  obtain ⟨s,path,start,state,out⟩ := origin boot actual pc
  obtain ⟨h,a⟩ := route_at boot path start
  refine ⟨s,h,state,out,a,?_⟩
  rcases a.route with ⟨b,j,y,v,o,read,seg⟩ | ⟨k,u,v,bad,seg⟩
  · exact .inl ⟨b,j,y,v,o,read,seg,skipped read seg⟩
  · exact .inr ⟨k,u,v,refused boot a bad seg⟩

/-- Every defined post-intake refusal has a genuine preceding nonempty mask,
partial packet and terminal bound. No split or port promise is a premise. -/
theorem Contract.invert {ram x ie st d f q r l w rs} (a : Contract ram x)
    (run : decline x ie st d f q r l = some (w,rs)) :
    ∃ s h k u v, Refused ram x ie st d f q s h k u v ∧ ticks r = k ∧ ticks l ≤ 20532 := by
  cases p : execute x ie st d f q r with
  | none => simp [decline,p] at run
  | some z =>
    obtain ⟨y,ys⟩ := z
    obtain ⟨t,ts,link,pc⟩ := launched p
    obtain ⟨s,h,_,_,read⟩ := a link pc
    rcases read.result with ⟨_,_,_,_,_,_,_,skip⟩ | ⟨k,u,v,bad⟩
    · rw [skip] at run; contradiction
    · exact ⟨s,h,k,u,v,bad,(bad.enabled r l).mp (by rw [run]; simp)⟩

#print axioms contract
#print axioms Contract.invert

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
