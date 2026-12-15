import FormLang.Architecture.ServicePlatformFirstEntry
import FormLang.Architecture.ServicePlatformFirstPC
import FormLang.Architecture.ServicePlatformUserLive
import FormLang.Architecture.ServicePlatformUserFetch

/-! A single walked startup and first return. Only the outer RET can enter
this continuation. No relaunch, new frame, independent RAM or guest pair.
The loaded bytes, data access model and projected interrupt assumptions are
those of StepLaunch, FirstResume and FirstEntry. The final read checks
both instruction bytes by fresh CPL3 walks, not the TLB or a physical CPU. -/
namespace FormLang.Architecture.ServicePlatformFirst
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformFirstEntry ServicePlatformFirstPC ServicePlatformFirstResume
open ServicePlatformStepMarks ServicePlatformInitBytes ServicePlatformRun
open ServicePlatformUserTables (Tables)
open ServicePlatformUserSeed (backing)

/-- Run one startup instruction per supplied root. Refuse an early stop or
an overrun. The last argument chooses the walk root *before* MOV CR3. -/
def execute (ram : Bytes) (scratch : St) (ts : List Tenant) (t : Tenant) : Option Output := do
  let (x,m) ← ServicePlatformFirstPC.resume ram ts
  run t x m scratch

/-- Exactly two ordered byte translations under the restored CPU's root.
The result retains the second walk's accessed bits for the next consumer. -/
def instruction (ram : Bytes) (scratch : St) (ts : List Tenant) (t : Tenant) :=
  (execute ram scratch ts t).bind ServicePlatformUserFetch.fetch

def afterFetch (m : Bytes) :=
  ServicePlatformUserTextWalk.post (ServicePlatformUserTextWalk.post m .a) .a

variable {B k : Nat} {lsr : Nat → Nat} {s : ServiceModeSwitch.Input} {gf : Nat → Nat}
  {retire : BootInterrupt.Hook} {p : ServiceRun.Pair staged B lsr}
  {initial ram : Bytes} {x : XSt} {scratch : St}

def Entry (ram : Bytes) (x : XSt) (scratch : St) (gf : Nat → Nat) (retire : BootInterrupt.Hook)
    (p : ServiceRun.Pair staged B lsr) (ts : List Tenant) (t : Tenant) (o : Output) :=
  execute ram scratch ts t = some o ∧
  Returned t x (backing ram (marks ts (byte x))) scratch o ∧
  Tables o.ram ∧
  instruction ram scratch ts t = some (.int 128,2,afterFetch o.ram) ∧
  Tables (afterFetch o.ram) ∧
  (∀ i, let a := 8 * Sys.KBootQuota.saved i
    ram a = 0 ∧ o.ram a = 2) ∧
  ∀ pad, Joined p (ServicePlatformSnapshot.image ram pad) x scratch gf retire o

/-- Every assignment of low roots throughout the startup works. The result
is independent of uninstalled padding, even for the two later guests. -/
theorem first (h : ServicePlatform.Handoff initial ram)
    (started : Started ram s scratch gf retire p x k) (ts : List Tenant) (t : Tenant)
    (len : ts.length = k + 49) : ∃ o, Entry ram x scratch gf retire p ts t o := by
  have c := (started.connected h).1
  have tab := (ServicePlatformUserWalk.prefix_run h c ts (pc := 0x10011b) (y := x)
    (by rw [len]; exact ServicePlatformStepCuts.trace c.path)).2
  have prev := ServicePlatformFirstWalk.start h c.returned.frame (c.finish ts len).2.1
  have live := ServicePlatformUserLive.live prev tab
  obtain ⟨o,ret,_⟩ := enter h started live ram t
  have done : execute ram scratch ts t = some o := by
    simp only [execute,physical_return h c,ite_eq_left len,Option.bind_eq_bind,
      Option.bind_some,ret.execute]
  have endTables : Tables o.ram := by rw [ret.bytes]; exact tab.finish t
  obtain ⟨read,post⟩ := ServicePlatformUserFetch.first ret endTables
  refine ⟨o,done,ret,endTables,?_,post,?_,fun pad => ?_⟩
  · simp only [instruction,done,Option.bind_some,read,afterFetch]
  · intro i
    obtain ⟨cold,paid⟩ := (c.finish ts len).2.2 i
    refine ⟨cold,?_⟩
    rw [ret.bytes]
    exact (ServicePlatformUserLive.slot ram _ t i).trans paid
  · obtain ⟨other,r,joined⟩ := enter h started live pad t
    exact Option.some.inj (r.execute.symm.trans ret.execute) ▸ joined

/-- Termination is exact, not an upper bound with implicit stuttering. -/
theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (started : Started ram s scratch gf retire p x k) (ts : List Tenant) (t : Tenant) :
    (execute ram scratch ts t).isSome ↔ ts.length = k + 49 := by
  constructor
  · intro ok
    by_cases len : ts.length = k + 49
    · exact len
    · simp only [execute,physical_return h (started.connected h).1,ite_eq_right len,
        Option.bind_eq_bind,Option.bind_none,Option.isSome_none,Bool.false_eq_true] at ok
  · intro len
    obtain ⟨o,ret,_⟩ := first h started ts t len
    exact Option.isSome_iff_exists.mpr ⟨o,ret⟩

/-- The user instruction is defined at exactly the same schedule length as
successful return. In particular, fetch cannot consume a stopped prefix. -/
theorem instruction_iff (h : ServicePlatform.Handoff initial ram)
    (started : Started ram s scratch gf retire p x k) (ts : List Tenant) (t : Tenant) :
    (instruction ram scratch ts t).isSome ↔ ts.length = k + 49 := by
  constructor
  · intro ok
    apply (exact_length h started ts t).mp
    unfold instruction at ok
    cases e : execute ram scratch ts t with
    | none => simp [e] at ok
    | some => rfl
  · intro len
    obtain ⟨o,_,_,_,read,_⟩ := first h started ts t len
    exact Option.isSome_iff_exists.mpr ⟨_,read⟩

/-- Nonvacuity with an idle traffic trace, silent hooks and an always-ready
UART. The previous counted-slice bound does not price this additional return. -/
theorem witness (initial : Bytes) (scratch : St) (gf : Nat → Nat) :
    let ram := ServiceLoader.load staged initial
    ∃ (p : ServiceRun.Pair staged 1 (fun _ => 0x20)) (x : XSt) (k : Nat),
      Started ram ServiceModeSwitch.exampleInput scratch gf ServiceResume.silent p x k ∧
      k + 49 ≤ 878 ∧ p.counted + 44 + (k+49) ≤ 25733 ∧
      ∀ ts : List Tenant, ∀ t, ts.length = k + 49 →
        ∃ o, Entry ram x scratch gf ServiceResume.silent p ts t o := by
  have idle (m : Bytes) : Hardware.ServiceDma.Traffic ServicePlatform.reserved m m := ⟨[],rfl⟩
  have h : ServicePlatform.Handoff initial (ServiceLoader.load staged initial) := idle _
  obtain ⟨p,x,k,st,c,cost⟩ := connected_witness initial scratch gf
  exact ⟨p,x,k,st,c.bound,cost,first h st⟩

#print axioms first
#print axioms exact_length
#print axioms instruction_iff
#print axioms witness
end FormLang.Architecture.ServicePlatformFirst
