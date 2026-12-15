import FormLang.Architecture.ServicePlatformReplayCache
import FormLang.Architecture.ServicePlatformReplayMarks
import FormLang.Architecture.ServicePlatformDmaLaunch

/-! Share repeated projections by value. All identities hold on arbitrary memory, including unaligned reads. -/
namespace FormLang.Architecture.ServicePlatformReplayWindows
open Backend.X64 BootByteWalk Hardware ServicePlatformReplayCache ServicePlatformDma

-- Cache handler windows, dispatch text, reset sentinels and both live quota
-- bodies before repeated byte projections.
def shareDispatch (x : XSt) (settle : Bool) : {y // y = x} :=
  let code := if settle then [(0x100520,47),(0x117000,394)] else []
  shareState x (code ++ [(0x10cf00,1), (0x116f00,1), (0x100220,79), (0x100508,3), (0x100d90,5), (0x101000,26), (0x102800,4), (0x103000,1),
    (0x104000,1), (0x105000,2), (0x106000,5), (0x107000,4), (0x108fc0,8),
    (0x109000,6), (0x10cf10,30), (0x10d000,1), (0x10e000,1), (0x10f000,2),
    (0x110000,5), (0x111000,3), (0x111ff8,2), (0x112fc0,8), (0x113000,6), (0x116f50,22), (0x200000,58),
    (0x4001e0,1), (0x600200,14)])

-- Share the reset snapshot before checking it. Subsequent byte walks
-- revisit every wiped word, including after B returns from its wrapper.
def shareResetB (x : XSt) (settle : Bool) : {y // y = x} :=
  let code := if settle then [(0x100520,47),(0x117620,198)] else []
  shareState x (code ++ [(0x10cf00,1), (0x116f00,1), (0x100220,62), (0x100508,3), (0x100d90,5), (0x101000,14), (0x101070,8), (0x1010c0,2),
    (0x103000,1), (0x104000,1), (0x105000,1), (0x109000,1), (0x109028,1), (0x113028,1),
    (0x10d000,1), (0x10e000,1), (0x10f000,2), (0x110000,5),
    (0x111000,3), (0x111ff8,2), (0x112fc0,8), (0x113000,2),
    (0x116f50,22), (0x200000,58), (0x4001e0,1), (0x600200,14), (0x107000,1024)])

-- Build the handoff snapshot once, rather than once per byte of both gates.
open BootByteWalk (Bytes) in
def sharedBacking (ram live : Bytes) :
    {m // ServicePlatformUserSeed.backing ram live = m} := by
  let table := BootIDT.built (ServicePlatformSnapshot.image ram ram) PairedImage.idtSetup
  unfold ServicePlatformUserSeed.backing ServicePlatformIntDescriptor.overlay
  rw [show BootIDT.built (ServicePlatformSnapshot.image ram ram) PairedImage.idtSetup = table from rfl]
  exact ⟨_, rfl⟩

theorem dispatch_eq (x : XSt) (b : Bool) : (shareDispatch x b).val = x :=
  (shareDispatch x b).property

theorem reset_eq (x : XSt) (b : Bool) : (shareResetB x b).val = x :=
  (shareResetB x b).property

/-- Keep the snapshot outside the address function. Returning a bare function
would let partial application rebuild the entire IDT image for each byte. -/
def memory (ram : Bytes) (s : Schedule) (last : Batch) (x : XSt) :
    {m // m = ServicePlatformDma.memory ram s last x} := by
  let live := ServicePlatformReplayMarks.compact (roots s) (ServicePlatformInitBytes.byte x)
  let shared := sharedBacking ram live
  refine ⟨merge shared.val (ServiceDma.run (requests last s) ram).1, ?_⟩
  rw [← shared.property]
  unfold live ServicePlatformDma.memory
  rw [ServicePlatformReplayMarks.exact]

theorem memory_eq (ram : Bytes) (s : Schedule) (last : Batch) (x : XSt) :
    (memory ram s last x).val = ServicePlatformDma.memory ram s last x :=
  (memory ram s last x).property

#print axioms dispatch_eq
#print axioms reset_eq
#print axioms memory_eq
end FormLang.Architecture.ServicePlatformReplayWindows
