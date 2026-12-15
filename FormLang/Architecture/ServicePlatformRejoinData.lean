import FormLang.Architecture.ServicePlatformBack

namespace FormLang.Architecture.ServicePlatformRejoinData
open Backend.X64ShippedAccept BootByteWalk
open ServicePlatformInitBytes (byte)
open ServicePlatformPeerEffect (finalRam)
open ServicePlatformYieldState (agree)

structure Data (ram m : Bytes) : Prop where
  tables : ServicePlatformUserTables.Tables m
  code : ServicePlatformFirstCode.Text m
  root : word m 0x109008 = 0x103000
  gdt : ∀ a, 0x101070 ≤ a → (a+8 ≤ 0x1010b0 ∧ (a+8 ≤ 0x10109a ∨ 0x1010a0 ≤ a)) →
      word m a = word ram a
  shim : ServiceLoader.block m 0x200000 80 = ServiceLoader.block ram 0x200000 80

theorem data {ram x scratch gf retire B lsr o e w q d v} {p : ServiceRun.Pair staged B lsr}
    (r : ServicePlatformBack.Selected ram x scratch gf retire p o e w q d v)
    (root : word e.ram 0x109008 = 0x103000) : Data ram (byte v) := by
  have same (a : Nat) (span : a < 0x101130 ∨ (0x103000 ≤ a ∧ a < 0x111000) ∨ 0x200000 ≤ a) :
      byte v a = d.ram a := by
    apply r.live.untouched
    change (a < 0x116f18 ∨ 0x116fc8 ≤ a) ∧ (a < 0x113000 ∨ 0x113008 ≤ a) ∧ _
    omega
  have keep (a : Nat) (span : a < 0x101130 ∨ (0x109008 ≤ a ∧ a < 0x109010) ∨ 0x200000 ≤ a) :
      byte v a = finalRam (byte w) a := by
    have walk (m : Bytes) : ServicePlatformUserTextWalk.post m .b a = m a :=
      ServicePlatformPeerFetch.off m .b a (by change a < 0x10d000 ∨ 0x111000 ≤ a; omega)
    rw [same a (by omega), r.delivered.outside a (by omega), ServicePlatformPeerPaid.post, walk, walk]
  have live := r.delivered.resumed.setup.live
  refine ⟨?_, live.code.transfer (fun a ha => keep a (by omega)), ?_, ?_, ?_⟩
  · have pre : ServicePlatformYieldWalk.Ready (ServicePlatformPeerPaid.post (byte w)) .b :=
      ⟨r.delivered.live.tables, r.delivered.live.marked⟩
    have ready : ServicePlatformYieldWalk.Ready d.ram .b :=
      ⟨r.delivered.tables, (pre.peer (n := d.ram) fun a ha => r.delivered.outside a (by omega)).marked⟩
    exact (ready.frame (n := byte v) fun a ha => same a (by omega)).tables
  · refine Eq.trans (agree ?_) root
    intro a lo hi
    rw [keep a (by omega), ← r.delivered.resumed.selected.live.outside a
      (by unfold ServicePlatformYieldPaid.Outside; omega)]
    apply ServicePlatformPeerEffect.frame _ _ _ (by omega) (by omega)
    intro t l hl
    cases t <;> simp only [Sys.KBootPages.root] <;> omega
  · intro a lo hi
    exact (agree (fun j _ _ => keep j (by omega))).trans (live.kept.gdt a lo hi)
  · refine Eq.trans ?_ live.kept.shim
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext j
    exact keep _ (by omega)

#print axioms data
end FormLang.Architecture.ServicePlatformRejoinData
