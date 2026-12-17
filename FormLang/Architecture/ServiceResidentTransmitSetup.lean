import FormLang.Architecture.ServiceResidentTransmitAdvance

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
variable {st : Status} {c : Core} {v : XSt} {i : Nat}

private theorem indexed (r : Ready v c) :
    (c.base.r 5*16)%2^64 = 16*v.r 5 ∧
    (16*v.r 5+0x11b800)%2^64 = Field.epoch.addr v ∧
    (16*v.r 5+0x11b808)%2^64 = Field.epoch.addr v+8 ∧
    (16*v.r 5+0x11b808)%2^64 = Field.fuel.addr v ∧
    (16*v.r 5+0x11b810)%2^64 = Field.fuel.addr v+8 := by
  have := r.small
  rw [r.regs]
  simp only [Field.addr]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rw [Nat.mod_eq_of_lt (by omega)] <;> omega

private theorem fuelLo (t : Text c.base.m.mem) (a : Nat) (eq : (c.cx+0x11b808)%2^64 = a) :
    At st 1 c 0x11e9d0 i {c with si := a} 0x11e9d7 i := by
  intro ax dx z
  refine ⟨ax,dx,z,logStep (at_11e9d0 t) rfl (by decide) rfl trivial ?_⟩
  simp only [Trail,act,point,eq,Nat.reduceAdd]

private theorem fuelHi (t : Text c.base.m.mem) (a : Nat) (eq : (c.cx+0x11b810)%2^64 = a) :
    At st 1 c 0x11e9d7 i {c with di := a} 0x11e9de i := by
  intro ax dx z
  refine ⟨ax,dx,z,logStep (at_11e9d7 t) rfl (by decide) rfl trivial ?_⟩
  simp only [Trail,act,point,eq,Nat.reduceAdd]

/-- Run only the setup present at this field. The second account LEA pair
uses the same RCX left live by the first account loop. -/
theorem setup (w : Field) (r : Ready v c) (a : Args v c w.start) :
    At st w.setup c w.start i (init w v c) w.beginPC i := by
  cases w with
  | nonce =>
    intro ax dx z
    exact ⟨ax,dx,z,logStep (at_11e848 r.text) rfl (by decide) rfl trivial rfl⟩
  | number =>
    intro ax dx z
    exact ⟨ax,dx,z,logStep (at_11e886 r.text) rfl (by decide) rfl trivial rfl⟩
  | owner | tag | value => exact At.idle _ _ _ _
  | epoch =>
    obtain ⟨scale,first,last,_,_⟩ := indexed r
    intro ax dx z
    refine ⟨ax,dx,16*v.r 5 == 0,?_⟩
    refine logStep (at_11e950 r.text) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e953 r.text) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e957 r.text) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e95e r.text) rfl (by decide) rfl trivial ?_
    simp only [Trail,act,point,scale,first,last,init,Field.start,Field.beginPC, Nat.reduceAdd]
  | fuel =>
    obtain ⟨_,_,_,first,last⟩ := indexed r
    have idx : c.cx = 16*v.r 5 := a
    rw [← idx] at first last
    exact (fuelLo r.text _ first).join (fuelHi (c := {c with si := Field.fuel.addr v}) r.text _ last)

#print axioms setup

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
