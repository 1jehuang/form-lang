import FormLang.Architecture.ServiceResidentSharedLimit
import FormLang.Architecture.ServiceResidentSharedObserve

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open Backend.X64 (XSt)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes word)
open ServicePilotWirePoll (Status)

/-- All active RX bytes, including a just-read but not-yet-stored byte,
come from the actual interleaved execution. No correctness premise on RX. -/
theorem intake {ram cpu plan x ie st d q p s rs} (boot : Startup.Run ram cpu plan x)
    (r : execute x ie st d q = some (.intake p s,rs)) :
    Scheduler.Table s.base (Sys.Kernel.rec 15) 0 ∧ s.base.m.mem 0x11b018 = 0x1003da ∧
    s.rx ≤ 8 ∧ (∀ i, i < 8 → Prime.image s.base.m.mem (0x11b408+i) =
      if i < committed s then d i else Prime.image p.mem (0x11b408+i)) := by
  obtain ⟨v,c⟩ := cut boot r
  have eq := c.state
  cases v with
  | prior h => contradiction
  | refusal => contradiction
  | intake u t =>
    cases eq
    obtain ⟨tbl,slot,bound,data⟩ := intake_cut boot c.path
    let m := (traffic x q).1
    have agree (p : Prime.Mem) (a : Nat) (h : Safe a) :
        Prime.image (fill m p) a = Prime.image p a := stable_image m p _ h
    refine ⟨tbl.transport ?_,(fill_safe m _ 0x11b018 (by decide)).trans slot,bound,?_⟩
    · intro a page
      apply fill_safe
      exact safe_read (Or.inl page)
    · intro i lt
      have ok : Safe (0x11b408 + i) := safe_read (by unfold Scanned; omega)
      change Prime.image (fill m t.base.m.mem) _ =
        if i < committed t then d i else Prime.image (fill m u.mem) _
      rw [agree _ _ ok,agree _ _ ok,data i lt]

#print axioms intake
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
