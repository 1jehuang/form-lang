import FormLang.Architecture.ServicePilotNormal

namespace FormLang.Architecture.ServicePilotTickOutcome
open Backend.X64
open ServicePilotReturn (order)
open Guest.Low.Wrapper (response)

/-- Shared caller observations, without identifying private machine state. -/
structure Same (x out o : XSt) : Prop where
  rax : out.r 0 = o.r 0
  rdx : out.r 2 = o.r 2
  response : response out = response o
  sp : out.r RSP = o.r RSP
  regs : ∀ k (hk : k < order.length), out.r order[k] = o.r order[k]
  above : ∀ a, x.r RSP ≤ a → out.m.mem a = o.m.mem a
  arena : ∀ a, 0x107000 ≤ a → a < 0x109000 →
    Scrub.Low.byte out a = 0 ∧ Scrub.Low.byte o a = 0
  frame : ∀ a, 0x10cf50 ≤ a → a < 0x10d000 →
    Scrub.Low.byte out a = 0 ∧ Scrub.Low.byte o a = 0
  dead : out.m.mem 0x109000 = 0 ∧ o.m.mem 0x109000 = 0

theorem compare_results {q x out o} (a : ServicePilotNormal.Result q x out)
    (b : ServicePilotNormal.Result q x o) : Same x out o := by
  have h := a.answer.trans b.answer.symm
  have words : out.r 0 = o.r 0 ∧ out.r 2 = o.r 2 := by
    rcases a.canonical with ⟨ha,da⟩ | ⟨ha,da⟩ <;>
      rcases b.canonical with ⟨hb,db⟩ | ⟨hb,db⟩ <;>
      simp [response,ha,hb] at h
    · exact ⟨ha.trans hb.symm, da.trans db.symm⟩
    · refine ⟨ha.trans hb.symm, ?_⟩
      simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt da, Nat.mod_eq_of_lt db] using
        congrArg UInt8.toNat h
  exact ⟨words.1, words.2, h, a.sp.trans b.sp.symm,
    fun k hk => (a.regs k hk).trans (b.regs k hk).symm,
    fun p hp => (a.above p hp).trans (b.above p hp).symm,
    fun p l u => ⟨a.arena p l u, b.arena p l u⟩,
    fun p l u => ⟨a.frame p l u, b.frame p l u⟩, ⟨a.dead, b.dead⟩⟩

end FormLang.Architecture.ServicePilotTickOutcome
