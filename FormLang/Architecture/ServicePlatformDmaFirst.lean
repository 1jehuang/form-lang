import FormLang.Architecture.ServicePlatformDmaLaunch
import FormLang.Architecture.ServicePlatformFirst

/-! Continue from the interleaved startup's outer RET. The final batch is
before the first-job gate. The projected setup, restore, IRET and fresh user
walks run without further interference, under `ServicePlatformFirst`'s
assumptions. They consume the actual byte map left by the interleaver.
The original paired continuation is a gate projection, not later guest
retirement on a continuously DMA-active processor. -/
namespace FormLang.Architecture.ServicePlatformDma
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open ServicePlatformFirstEntry ServicePlatformFirstWalk ServicePlatformFirstEffect
open ServicePlatformUserSeed ServicePlatformUserTables ServicePlatformStepMarks ServicePlatformInitBytes
open ServicePlatform (reserved)
open ServicePlatformRun (Started)
open ServicePlatformFirstResume (Output)
open ServicePlatformFirst (afterFetch)
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)

/-- The branch into first resume checks the live PC. No use of `memory`,
`merge`, `backing` or an uninterrupted run in the execution function. -/
def execute (ram : Bytes) (scratch : St) (s : Schedule) (last : Batch) (t : Tenant)
    (ip : Nat := 0x100049) : Option (Output × List ServiceDma.Reply) := do
  let (x,m,rs) ← returned ram s last ip
  let o ← ServicePlatformFirstResume.run t x m scratch
  return (o,rs)

variable {initial ram m n : Bytes} {x : XSt} {B k : Nat} {lsr : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch : St} {gf : Nat → Nat}
  {retire : BootInterrupt.Hook} {p : ServiceRun.Pair staged B lsr}

private theorem Same.live (eq : Same m n) (live : Live ram n) : Live ram m := by
  refine ⟨eq.valid live.valid,⟨?_,?_,?_⟩,?_⟩
  · exact (eq.block (by decide) (by decide)).trans live.code.gate
  · exact (eq.block (by decide) (by decide)).trans live.code.resume
  · exact (eq.block (by decide) (by decide)).trans live.code.restore
  · intro a ha
    exact (eq a (by unfold reserved; omega)).trans (live.kept a ha)

private theorem put_merge (m n : Bytes) (a v : Nat) (lo : 0x100000 ≤ a) (hi : a+8 ≤ 0x800000) :
    ServicePlatformFirstWrites.put (merge m n) a v =
      merge (ServicePlatformFirstWrites.put m a v) n := by
  funext j
  by_cases hj : reserved j
  · rw [inside _ _ _ hj]
    simp only [ServicePlatformFirstWrites.put,inside _ _ _ hj]
  · rw [outside _ _ _ hj,ServicePlatformFirstWrites.off _ _ _ _ (by unfold reserved at hj; omega),
      outside _ _ _ hj]

private theorem final_merge (t : Tenant) (m n : Bytes) :
    finalRam t (merge m n) = merge (finalRam t m) n := by
  rw [canonical,canonical,post_merge,post_merge,put_merge _ _ _ _ (by decide) (by decide),
    put_merge _ _ _ _ (by decide) (by decide)]

private theorem user_merge (m n : Bytes) : afterFetch (merge m n) = merge (afterFetch m) n := by
  have post (u : Bytes) : ServicePlatformUserTextWalk.post (merge u n) .a =
      merge (ServicePlatformUserTextWalk.post u .a) n := by
    simp only [ServicePlatformUserTextWalk.post]
    rw [mark_merge _ _ _ (by unfold reserved; decide),mark_merge _ _ _ (by unfold reserved; decide),
      mark_merge _ _ _ (by unfold reserved; decide),mark_merge _ _ _ (by unfold reserved; decide)]
  rw [afterFetch,post,post]; rfl

/-- The real first dispatch, projected gate and both later guests, plus the
exact RAM comparison before and after reading both bytes of the user INT. -/
structure Entry (ram : Bytes) (x : XSt) (scratch : St) (gf : Nat → Nat) (retire : BootInterrupt.Hook)
    (p : ServiceRun.Pair staged B lsr) (s : Schedule) (last : Batch) (t : Tenant) (o : Output) : Prop where
  result : execute ram scratch s last t = some (o,(ServiceDma.run (requests last s) ram).2)
  restore : Returned t x (memory ram s last x) scratch o
  tables : Tables o.ram
  instruction : ServicePlatformUserFetch.fetch o = some (.int 128,2,afterFetch o.ram)
  post : Tables (afterFetch o.ram)
  paid : ∀ i, let a := 8 * Sys.KBootQuota.saved i
    ram a = 0 ∧ o.ram a = 2
  joined : ∀ pad, Joined p (ServicePlatformSnapshot.image ram pad) x scratch gf retire o
  comparison : ∃ quiet, ServicePlatformFirst.execute ram scratch (roots s) t = some quiet ∧
    o.ram = merge quiet.ram (ServiceDma.run (requests last s) ram).1 ∧
    afterFetch o.ram = merge (afterFetch quiet.ram) (ServiceDma.run (requests last s) ram).1

/-- No new supervisor, pair, or independent guest RAM. The DMA batches,
root choices and first pre-switch walk root are universally quantified. -/
theorem first (h : ServicePlatform.Handoff initial ram)
    (started : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) (t : Tenant)
    (len : s.length = k+49) : ∃ o, Entry ram x scratch gf retire p s last t o := by
  have c := (started.connected h).1
  have size := (roots_length s).trans len
  have tab := (ServicePlatformUserWalk.prefix_run h c (roots s) (pc := 0x10011b) (y := x)
    (by rw [size]; exact ServicePlatformStepCuts.trace c.path)).2
  have ref := ServicePlatformFirstWalk.start h c.returned.frame (c.finish (roots s) size).2.1
  have eq : Same (memory ram s last x) (backing ram (marks (roots s) (byte x))) := inside _ _
  have live := eq.live (ServicePlatformUserLive.live ref tab)
  obtain ⟨o,ret,_⟩ := enter h started live ram t
  have tables : Tables o.ram := by rw [ret.bytes]; exact (eq.tables tab).finish t
  obtain ⟨user,post⟩ := ServicePlatformUserFetch.first ret tables
  obtain ⟨quiet,refRun,refRet,_,_,_,paid,_⟩ := ServicePlatformFirst.first h started (roots s) t size
  have bytes : o.ram = merge quiet.ram (ServiceDma.run (requests last s) ram).1 := by
    rw [ret.bytes,refRet.bytes]; exact final_merge _ _ _
  refine ⟨o,?_,ret,tables,user,post,?_,?_,quiet,refRun,bytes,by rw [bytes,user_merge]⟩
  · simp only [execute,exact_return h started,ite_eq_left len,Option.bind_eq_bind,
      Option.bind_some,ret.execute,pure]
  · intro i
    refine ⟨(paid i).1,?_⟩
    rw [bytes,inside _ _ _ (by cases i <;> unfold reserved <;> decide)]
    exact (paid i).2
  · intro pad
    obtain ⟨other,r,joined⟩ := enter h started live pad t
    exact Option.some.inj (r.execute.symm.trans ret.execute) ▸ joined

/-- Neither a strict prefix nor an extra boundary can reach the first IRET. -/
theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (started : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) (t : Tenant) :
    (execute ram scratch s last t).isSome ↔ s.length = k+49 := by
  constructor
  · intro ok
    by_cases len : s.length = k+49
    · exact len
    · simp [execute,exact_return h started,len] at ok
  · intro len
    obtain ⟨o,e⟩ := first h started s last t len
    exact Option.isSome_iff_exists.mpr ⟨_,e.result⟩

#print axioms first
#print axioms exact_length
end FormLang.Architecture.ServicePlatformDma
