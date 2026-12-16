import FormLang.Architecture.ServiceResidentSharedOutcome
import FormLang.Architecture.ServiceResidentSharedReady

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open Backend.X64 (XSt)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes word)
open ServicePilotWirePoll (Status)

/-- One startup, with one ready CPU cut bound chosen before the pulse
schedule. The schedule may starve the CPU. Only whole checked external
requests and whole page walks may occur between the controller steps. -/
structure Contract (ram : Bytes) (x : XSt) : Prop where
  ticksToStop : ∀ st d ie, ∃ n t, Limit x ie st d n t ∧ 1632 ≤ n ∧ n ≤ 120022037
  everyCut : ∀ {ie st d q u rs}, execute x ie st d q = some (u,rs) →
    (∃ v, Cut ram x ie st d q u rs v) ∧ (Done u → Output x q u)
  checked : ∀ {h m es y b bs t}, ServiceResident.Grant.Verified h m es y b bs t →
    ∀ tail, Accepted x h (ServiceResident.Grant.offered t.input tail)

/-- The receipt used here is available even at horizon zero. It does not
impose successful initialization, a valid nonce or readiness. -/
theorem contract {ram cpu plan x p} (boot : Startup.Run ram cpu plan x) (set : Prime.Setup x p)
    (link : ∀ st d, ∃ j xs tag, Linked x p st d j xs tag) : Contract ram x := by
  constructor
  · intro st d ie
    obtain ⟨_,_,_,l⟩ := link st d
    obtain ⟨n,v,path,lo,hi⟩ := l.limit ie
    exact ⟨n,v,limit boot path,lo,hi⟩
  · intro ie st d q u rs path
    obtain ⟨_,_,_,l⟩ := link st d
    exact ⟨Shared.cut boot path,output boot l path⟩
  · intro h m es y b bs t a tail
    obtain ⟨_,_,_,l⟩ := link (fun _ => 0x21) (ServiceResident.Grant.offered t.input tail)
    exact accepted boot set a l

#print axioms contract
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
