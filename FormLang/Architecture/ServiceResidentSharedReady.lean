import FormLang.Architecture.ServiceResidentSharedResume
import FormLang.Architecture.ServiceResidentSharedIntake
import FormLang.Architecture.ServiceResidentSharedCausal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open Backend.X64 (XSt)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes word)
open ServicePilotWirePoll (Status)

/-- The same checked offer, with arbitrary unconsumed tail, reaches the
live nonzero nonce. The projected continuation keeps the external slots of
the actual execution, rather than restarting from pristine RAM. -/
def Accepted (x : XSt) (h : Sys.KResident.Header) (d : Status) : Prop :=
  ∀ ie, ∃ t, Limit x ie (fun _ => 0x21) d 1632 t ∧
    ∀ q, ticks q = 1632 → ∃ p s,
      execute x ie (fun _ => 0x21) d q = some (.intake p s, (traffic x q).2) ∧
      s.pc = 0x11e265 ∧ s.reads = 15 ∧ s.rx = 8 ∧ s.sent = Hello.bytes ∧
      s.base.m.mem 0x11b408 = h.nonce ∧
      backing (traffic x q).1 (Controller.start x h) =
        Prime.resumed x {p with mem := s.base.m.mem} {h with nonce := s.base.m.mem 0x11b408}

theorem accepted {ram cpu plan x p h m es y b bs t tail j xs tag}
    (boot : Startup.Run ram cpu plan x) (set : Prime.Setup x p)
    (a : ServiceResident.Grant.Verified h m es y b bs t)
    (live : Linked x p (fun _ => 0x21) (ServiceResident.Grant.offered t.input tail) j xs tag) :
    Accepted x h (ServiceResident.Grant.offered t.input tail) := by
  obtain ⟨v,pc,samples,count,sent,key,online,timeline⟩ := Nonce.approved boot set a live
  have valid := (offer a tail).1
  intro ie
  have lim := limit boot (timeline ie)
  refine ⟨_,lim,?_⟩
  intro q fuel
  let n := (traffic x q).1
  have got : (input n v).base.m.mem 0x11b408 = h.nonce :=
    (fill_safe n _ _ (by decide)).trans key
  refine ⟨setup n p,input n v,lim.finish q fuel,pc,samples,count,sent,got,?_⟩
  rw [got,show ({h with nonce := h.nonce} : Sys.KResident.Header) = h from rfl]
  rw [key] at online
  rw [online]
  exact (resumed x {p with mem := v.base.m.mem} valid n).symm

#print axioms accepted
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
