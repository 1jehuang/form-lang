import FormLang.Architecture.ServicePlatformYield

/-! The last permitted device batch precedes the first job gate. Keep its
actual replies and exterior through the interrupt and the first dispatcher.
No interleaved device actions are assumed during that suffix. -/
namespace FormLang.Architecture.ServicePlatformYieldDma
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformRun (Started)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformYield (advance Selected)
open ServicePlatformDma (Batch Schedule roots requests merge)
open ServicePlatformInitBytes (byte)

def execute (ram : Bytes) (scratch : St) (gf : Nat → Nat) (s : Schedule) (last : Batch)
    (t : Tenant) : Option (XSt × List ServiceDma.Reply) := do
  let (o,rs) ← ServicePlatformDma.execute ram scratch s last t
  let w ← advance o gf
  return (w,rs)

variable {initial ram : Bytes} {x : XSt} {B k : Nat} {lsr : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch : St} {gf : Nat → Nat}
  {retire : BootInterrupt.Hook} {p : ServiceRun.Pair staged B lsr}
  {s : Schedule} {last : Batch} {t : Tenant} {o : Output} {e : Event} {w : XSt}

private theorem reg (d : ServicePlatformInt.Delivered ram x scratch gf retire p o e)
    (r : Nat) (hr : r ∈ BootInterrupt.regs) : (e.kernel o.cpu).r r = o.user.gpr r := by
  have ne : r ≠ RSP := fun eq => (show RSP ∉ BootInterrupt.regs by decide) (eq ▸ hr)
  have eq := congrFun d.normal.regs r
  change _ = X86.upd o.user.gpr RSP (BootInterrupt.frame false + 120) r at eq
  rw [X86.upd,ite_eq_right ne] at eq
  exact eq

/-- Interior equality uses the actual saved registers. This comparison
does not equate exterior bytes or substitute a quiet device transcript. -/
theorem compare (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (len : s.length = k+49)
    (entry : ServicePlatformDma.Entry ram x scratch gf retire p s last t o)
    (r : Selected ram x scratch gf retire p o e w) :
    ∃ v, ServicePlatformYield.execute ram scratch gf (roots s) t = some v ∧
      byte w = merge (byte v) (ServiceDma.run (requests last s) ram).1 := by
  obtain ⟨q,run,same⟩ := ServicePlatformIntDma.compare h start len entry r.delivered
  obtain ⟨u,f,base,d,other⟩ := ServicePlatformInt.first h start (roots s) t
    ((ServicePlatformDma.roots_length s).trans len)
  have eq := Option.some.inj (run.symm.trans other)
  subst q
  obtain ⟨v,idle⟩ := ServicePlatformYield.select h start base.2.1 (ts := roots s) (fun _ _ => rfl) d
  refine ⟨v,by rw [ServicePlatformYield.execute,base.1,Option.bind_some,idle.result],
    ServicePlatformYieldImage.merge r.live.image idle.live.image ?_ same⟩
  intro a ha
  rw [reg r.delivered a ha, reg d a ha, entry.restore.first.regs _ ha, base.2.1.first.regs _ ha]

theorem first (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) (t : Tenant)
    (len : s.length = k+49) :
    let dev := ServiceDma.run (requests last s) ram
    ∃ o e w v, ServicePlatformDma.Entry ram x scratch gf retire p s last t o ∧
      Selected ram x scratch gf retire p o e w ∧ execute ram scratch gf s last t = some (w,dev.2) ∧
      ServicePlatformYield.execute ram scratch gf (roots s) t = some v ∧
      byte w = merge (byte v) dev.1 := by
  obtain ⟨o,entry⟩ := ServicePlatformDma.first h start s last t len
  obtain ⟨e,d⟩ := ServicePlatformIntDma.deliver h start len entry
  obtain ⟨w,r⟩ := ServicePlatformYield.select h start entry.restore (ts := roots s)
    (ServicePlatformDma.inside _ _) d
  obtain ⟨v,idle,eq⟩ := compare h start len entry r
  refine ⟨o,e,w,v,entry,r,?_,idle,eq⟩
  simp only [execute,entry.result,Option.bind_eq_bind,Option.bind_some,r.result,pure]

theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (s : Schedule) (last : Batch) (t : Tenant) :
    (execute ram scratch gf s last t).isSome ↔ s.length = k+49 := by
  constructor
  · intro ok
    apply (ServicePlatformDma.exact_length h start s last t).mp
    cases eq : ServicePlatformDma.execute ram scratch s last t with
    | none => simp [execute,eq] at ok
    | some => rfl
  · intro len
    obtain ⟨_,_,_,_,_,_,run,_⟩ := first h start s last t len
    exact Option.isSome_iff_exists.mpr ⟨_,run⟩

open ServicePlatformDma in
/-- Nonvacuity, including a write above the reservation, two device refusals
and a successful final read. No downstream resume or end-to-end time bound. -/
theorem witness (initial : Bytes) (scratch : St) (gf : Nat → Nat) :
    let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
    ram 0x800000 = 0 ∧
    ∃ (p : ServiceRun.Pair staged 1 (fun _ => 0x20)) (x : XSt) (k : Nat)
      (o : Output) (e : Event) (w : XSt),
      Started ram ServiceModeSwitch.exampleInput scratch gf ServiceResume.silent p x k ∧
      k+49 ≤ 878 ∧ Selected ram x scratch gf ServiceResume.silent p o e w ∧
      execute ram scratch gf (Example.busy (k+48)) Example.last .b = some (w,Example.transcript (k+48)) ∧
      w.r 0 = 0x113000 ∧ byte w 0x800000 = 0xa5 := by
  let ram := (ServiceDma.run Example.pre (ServiceLoader.load staged initial)).1
  have h : ServicePlatform.Handoff initial ram := ⟨Example.pre,rfl⟩
  obtain ⟨zero,p,x,k,o,start,bound,_,entry,run,_,value⟩ := ServicePlatformDma.witness initial scratch gf
  have len : (Example.busy (k+48)).length = k+49 := by simp [Example.busy]
  obtain ⟨e,d⟩ := ServicePlatformIntDma.deliver h start len entry
  obtain ⟨w,r⟩ := ServicePlatformYield.select h start entry.restore (ts := roots (Example.busy (k+48)))
    (inside _ _) d
  refine ⟨zero,p,x,k,o,e,w,start,bound,r,?_,r.live.selected,?_⟩
  · simp only [execute,run,Option.bind_eq_bind,Option.bind_some,r.result,pure]
  · exact (r.live.outside _ (ServicePlatformYieldPaid.exterior (by
      unfold ServicePlatform.reserved; decide))).trans
      ((d.outside _ (by decide)).trans value)

end FormLang.Architecture.ServicePlatformYieldDma
