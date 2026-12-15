import FormLang.Architecture.ServicePlatformSecond

namespace FormLang.Architecture.ServicePlatformBackData
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformInitBytes (byte)
open ServicePlatformPeerEffect (finalRam)
open ServicePlatformYieldState (agree)

private theorem peer {initial ram m : Bytes} (h : ServicePlatform.Handoff initial ram)
    (k : ServicePlatformPeerData.Kept m ram) : word m 0x113010 = 0x109000 := by
  refine (agree (m := ram) (fun j lo hi => k j (.inr (.inl (by omega))))).trans ?_
  have read (a : Nat) (ha : a = 0x113010) :
      word ram a = Sys.KBootPages.le staged (8192 + (a - 0x101000)) 8 := by
    have eq := ServiceLoader.cold staged_receipt ram a (by omega) (by omega)
    rw [ServicePlatform.reload h] at eq
    exact eq
  rw [read _ rfl, stagedView.le]
  decide +kernel

/-- B's interrupt retains the dispatch text, B's record and A's published slot. -/
theorem data {initial ram x scratch gf retire B lsr o e w q d} {p : ServiceRun.Pair staged B lsr}
    (h : ServicePlatform.Handoff initial ram)
    (r : ServicePlatformSecond.Delivered ram x scratch gf retire p o e w q d)
    (text : ServicePlatformYieldText.Text e.ram) :
    ServicePlatformYieldText.Text d.ram ∧ word d.ram 0x113008 = 0x10d000 ∧
    word d.ram 0x113010 = 0x109000 ∧ word d.ram 0x109000 = 0x109000 := by
  have keep (a : Nat) (sep : a < 0x10d000 ∨ 0x111000 ≤ a) (hi : a < 0x116fc8) :
      d.ram a = finalRam (byte w) a := by
    have walk (m : Bytes) : ServicePlatformUserTextWalk.post m .b a = m a :=
      ServicePlatformPeerFetch.off m .b a sep
    rw [r.outside a (.inl hi), ServicePlatformPeerPaid.post, walk, walk]
  have original (a : Nat) (range : a < 0x100db4 ∨ (0x109000 ≤ a ∧ a < 0x109008)) :
      d.ram a = byte w a := by
    rw [keep a (by omega) (by omega)]
    apply ServicePlatformPeerEffect.frame _ _ _ (by omega) (by omega)
    intro t l hl
    cases t <;> simp only [Sys.KBootPages.root] <;> omega
  have record (a : Nat) (lo : 0x113008 ≤ a) (hi : a ≤ 0x113010) :
      word d.ram a = word (finalRam (byte w)) a :=
    agree (fun j _ _ => keep j (by omega) (by omega))
  have k := r.resumed.setup.live.kept
  have s := r.resumed.selected.live
  refine ⟨?_, (record _ (by decide) (by decide)).trans (k.root h),
    (record _ (by decide) (by decide)).trans (peer h k), ?_⟩
  · intro a lo hi
    rw [original a (.inl hi), s.outside a (by unfold ServicePlatformYieldPaid.Outside; omega)]
    exact text a lo hi
  · exact (agree (fun j lo hi => original j (.inr (by omega)))).trans
      ((s.aligned _ (by decide)).trans s.image.slot)

#print axioms data
end FormLang.Architecture.ServicePlatformBackData
