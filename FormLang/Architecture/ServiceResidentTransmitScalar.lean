import FormLang.Architecture.ServiceResidentTransmitLoad

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

theorem emit_owner {st : Status} {v : XSt} {c : Core} {i k : Nat}
    (r : Cursor .owner v c k) (lt : k < Field.owner.size) :
    At st Field.owner.extra c Field.owner.emit i (wrote .owner c (symbol .owner v k))
      (Field.owner.afterByte k) i := by
  change k < 1 at lt
  have src : c.base.r 5 = v.r 5 := congrFun r.regs 5
  have zero : k = 0 := by omega
  subst k
  intro ax dx z
  refine ⟨v.r 5 % 2^32,0x3f8,z,?_⟩
  refine logStep (at_11e8e9 r.text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e8eb r.text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e8ee r.text) rfl (by decide) r.output trivial ?_
  simp only [Trail, act, point, wrote, src, r.data, low]
  rfl

theorem emit_tag {st : Status} {v : XSt} {c : Core} {i k : Nat}
    (r : Cursor .tag v c k) (lt : k < Field.tag.size) :
    At st Field.tag.extra c Field.tag.emit i (wrote .tag c (symbol .tag v k))
      (Field.tag.afterByte k) i := by
  change k < 1 at lt
  have src : c.si = v.r 6 := r.pos.1
  have zero : k = 0 := by omega
  subst k
  intro ax dx z
  refine ⟨v.r 6 % 2^32,0x3f8,z,?_⟩
  refine logStep (at_11e919 r.text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e91b r.text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e91e r.text) rfl (by decide) r.output trivial ?_
  simp only [Trail, act, point, wrote, src, r.data, low]
  rfl

theorem emit_value {st : Status} {v : XSt} {c : Core} {i k : Nat}
    (r : Cursor .value v c k) (lt : k < Field.value.size) :
    At st Field.value.extra c Field.value.emit i (wrote .value c (symbol .value v k))
      (Field.value.afterByte k) i := by
  change k < 1 at lt
  have src : c.r8 = v.r 8 := r.pos
  have zero : k = 0 := by omega
  subst k
  intro ax dx z
  refine ⟨v.r 8 % 2^32,0x3f8,z,?_⟩
  refine logStep (at_11e949 r.text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e94c r.text) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e94f r.text) rfl (by decide) r.output trivial ?_
  simp only [Trail, act, point, wrote, src, r.data, low]
  rfl

#print axioms emit_owner
#print axioms emit_tag
#print axioms emit_value

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
