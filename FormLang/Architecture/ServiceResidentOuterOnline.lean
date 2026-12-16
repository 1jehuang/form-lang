import FormLang.Architecture.ServiceResidentOuterSweep
import FormLang.Architecture.ServiceResidentOuterInstall

namespace FormLang.Architecture.ServiceResidentWitnessElf.Outer
open Backend.X64 (XSt)
open ServiceResidentDma (reserved)
open ServicePilotLiveDecode (bytes)
open BootByteWalk (Bytes)
open ServiceResident
open ServiceResidentWipe.Scrub (Text)

theorem online {ram x f h i o bs rs es u y k} (p : Online ram x f h i o bs rs es u y k)
    (txt : Text (bytes x)) : Segment ram f h.nonce x es y := by
  induction p with
  | start armed valid =>
    exact ⟨installed valid armed, txt.move (ServiceResidentWipe.Scrub.installed valid armed), by simp⟩
  | next _ run ih => exact ih.join (turn run ih.text)

/-- A cut at publication includes the delivered entry even if its ACK fails. -/
theorem origin {ram x f h es y} (p : Charge.At ram x f h es y)
    (txt : Text (bytes x)) : Segment ram f h.nonce x es y := by
  cases p with
  | boundary p => exact online p txt
  | publication p ok _ cut =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,prior,_,pick,_,d,_,rfl⟩ := cut.path
    have base := online p txt
    have front := intake (ram := ram) (f := f) ok p.state.2.2.2.2.1 p.state.2.2.1.pending base.text
    have before := through prior front.text
    exact base.join (front.join (before.join (publication pick d before.text)))

#print axioms online
#print axioms origin
end FormLang.Architecture.ServiceResidentWitnessElf.Outer
