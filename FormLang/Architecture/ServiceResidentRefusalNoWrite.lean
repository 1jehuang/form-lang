import FormLang.Architecture.ServiceResidentRefusalReturn

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open ServiceResident.Abort (fail)

private def ReadOnly (st d : Status) (n : Nat) (s : Enroll.S) : Prop :=
  ∀ {k t}, Mask.Trail st d k s t → k ≤ n → t.base.m.mem = s.base.m.mem

private theorem strip {st d n} {s u : Enroll.S} (one : Mask.Access s → Mask.Trail st d 1 s u)
    (mem : u.base.m.mem = s.base.m.mem) (rest : ReadOnly st d n u) :
    ReadOnly st d (n+1) s := by
  intro k t a le
  cases k with
  | zero => rw [show s = t from a]
  | succ k =>
    obtain ⟨ok,v,hv,tail⟩ := a
    obtain ⟨_,w,hw,eq⟩ := one ok
    have same := (Option.some.inj (hv.symm.trans hw)).trans (show w = u from eq)
    subst v
    exact (rest tail (Nat.le_of_succ_le_succ le)).trans mem

private theorem site {st d n pc w op} {s : Enroll.S}
    (fetch : Mask.fetch s.base.m.mem pc = some (op,w)) (here : s.pc = pc)
    (bounds : 0x11e428 ≤ pc ∧ pc < 0x11e4c0) (port : Mask.port s op = true)
    (mem : (Mask.act st d op w s).base.m.mem = s.base.m.mem)
    (rest : ReadOnly st d n (Mask.act st d op w s)) : ReadOnly st d (n+1) s := by
  refine strip ?_ mem rest
  intro ok
  exact Mask.logStep fetch here bounds port (ok.data (by rw [here]; exact fetch)) rfl

theorem return_mem {x : XSt} {st d i r out k t} (code : Code x.m.mem)
    (a : Mask.Trail st d k (entry (fail x) i r out) t) (le : k ≤ 9) :
    t.base.m.mem = x.m.mem := by
  have text := mask_text code
  suffices h : ReadOnly st d 9 (entry (fail x) i r out) from h a le
  refine site (Mask.at_11e450 text) rfl (by decide) rfl rfl ?_
  refine site (Mask.at_11e455 text) rfl (by decide) rfl rfl ?_
  refine site (Mask.at_11e45a text) rfl (by decide) rfl rfl ?_
  refine site (Mask.at_11e45c text) rfl (by decide) rfl rfl ?_
  refine site (Mask.at_11e461 text) rfl (by decide) rfl rfl ?_
  refine site (Mask.at_11e466 text) rfl (by decide) rfl rfl ?_
  refine site (Mask.at_11e46b text) rfl (by decide) rfl rfl ?_
  refine site (Mask.at_11e473 text) rfl (by decide) rfl rfl ?_
  refine site (Mask.at_11e47a text) rfl (by decide) rfl rfl ?_
  intro j v path bound
  obtain rfl := Nat.eq_zero_of_le_zero bound
  rw [← show _ = v from path]

#print axioms return_mem

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
