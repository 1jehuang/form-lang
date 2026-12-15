import FormLang.Architecture.ServicePlatformInitInput
import FormLang.Architecture.ServicePlatformInitGuard
import FormLang.Architecture.ServicePlatformInitUnique
import FormLang.Architecture.ServicePlatformInitReturn

/-! Paired start_service, from the projected startup CALL to the first restore.
The five lowered bodies run in sequence on one machine, not separately seeded
quota examples. Caller MOVs, guards and control transfers are projections of
the pinned wrapper. Table cells use the X86 index convention during warming.
This is not continuous instruction fetch or a time bound. -/
namespace FormLang.Architecture.ServicePlatformLaunch
open Backend.X64 Backend.X64ShippedAccept BootByteWalk ServicePlatformSnapshot
open Sys.KBootQuota ServicePlatformInitABI ServicePlatformInitCode ServicePlatformInitLane
open ServicePlatformInitInput ServicePlatformInitReset ServicePlatformInitReturn
open Sys.KAdmission (Mem)
open ServicePlatformInitGuard

/-- The file offsets used by the body decoders follow from the rel32 CALLs. -/
theorem targets {b : ByteArray} (code : ServicePlatformInitCode.Linked b) (i : Bool) :
    callAt b (reservePC i) = some (0xff000 + offset i .reserve, reservePC i) ∧
    callAt b (dispatchPC i) = some (0xff000 + offset i .dispatch, dispatchPC i) := by
  rw [code.reserve, code.dispatch]
  cases i <;> decide

/-- Retain the *same* intermediate ledgers and XSts at every join. -/
structure Body (b : ByteArray) (r : Mem) (x y v p : XSt) (w u n : Mem) (a d : Nat) : Prop where
  reset : Reset r (ledger x) 0xc0040 14 w
  path : XSteps Scrub.reset 0 (enter x) 28 y 173
  last : fetchX Scrub.reset 28 = some .ret
  destination : Guest.RetAccess.destination y = some 0x100420
  cleared : State (back y) w
  left : Launch r w false u
  reserved : Held u false (ledger x (data false + 2)) false
  right : Launch r u true n
  first : Lane b false (back y) v w u a
  second : Lane b true v p u n d
  live : ∀ i, Held n i 1 false
  frame : Frame x p

theorem Body.start {b r x y v p w u n a d} (t : Body b r x y v p w u n a d) :
    Start r (ledger x) n := ⟨w,u,t.reset,t.left,t.reserved,t.right⟩

/-- The saved reservation and all seven physical ledger cells, not just the
success bit. The spare words were cleared by the preceding reset. -/
def Charged (z : XSt) (i : Bool) :=
  z.m.mem (8*Sys.KBootQuota.saved i) = 2 ∧ Row (ledger z) i 257 2 0 2

private theorem charged {p n} (s : State p n) (i : Bool) (h : Held n i 1 false) :
    Charged p i := by
  have eq (j : Nat) (hj : j < 7) : ledger p (addr i+j) = n (addr i+j) := by
    refine s.view _ (.inr ?_)
    cases i <;> simp only [show addr false = 0xc0040 from rfl,
      show addr true = 0xc0047 from rfl] <;> omega
  have row : Row n i 257 2 0 2 := h.2.2
  exact ⟨(s.reservation i).trans h.1,(eq 0 (by decide)).trans row.capacity,
    (eq 1 (by decide)).trans row.phase,(eq 2 (by decide)).trans row.epoch,
    (eq 3 (by decide)).trans row.charge,(eq 4 (by decide)).trans row.spare.1,
    (eq 5 (by decide)).trans row.spare.2.1,(eq 6 (by decide)).trans row.spare.2.2⟩

structure Run (ram : Bytes) (b : ByteArray) (r : Mem) (z : XSt) (k : Nat) : Prop where
  code : ServicePlatformInitCode.Linked b
  guards : Guards b
  warm : ServicePlatformInitWarm.Ready (ServicePlatformCall.after ram) (input ram)
  resetBytes : b.extract 0x1cb0 (0x1cb0+100) = ⟨Scrub.resetBytes.toArray⟩
  path : ∃ y v p w u n a d, Body b r (input ram) y v p w u n a d ∧
    Ended ram p ∧ z = out p ∧ k = 173 + a + d
  sp : z.r RSP = BootInterrupt.frame false
  ready : ServiceEntry.Ready staged z.m.mem
  slots : ∀ i, z.m.mem (8*BootPair.slot i) = BootPair.token i
  retained : ∀ i, BootRestore.Retained i (ServiceLoader.state staged ram) z
  charged : ∀ i, Charged z i
  bound : k ≤ 829

/-- Keep the machine abstract while composing the calls. No new initial
contents are chosen for either account, stack, or reservation. -/
private theorem body {b : ByteArray} (ok : PairedImage.accept b) {t x : XSt}
    (warm : ServicePlatformInitWarm.Ready t x) (fits : Quota.Low.Fits (ledger x))
    (fuel : ∀ i, ledger x (data i + 2) = 1) (r : Mem) :
    ∃ y v p w u n a d, Body b r x y v p w u n a d := by
  obtain ⟨n,⟨w,u,reset,la,held,lb⟩,live⟩ := Sys.KBootQuota.start r (ledger x)
    (fun i => by rw [fuel]; decide)
  obtain ⟨y,path,last,pc,s,frame⟩ := ServicePlatformInitReset.run warm.sp warm.hot
    warm.stack warm.words fits reset
  obtain ⟨v,a,left⟩ := ServicePlatformInitLane.launch ok s la
  obtain ⟨p,d,right⟩ := ServicePlatformInitLane.launch ok left.ready lb
  refine ⟨y,v,p,w,u,n,a,d,reset,path,last,pc,s,la,held,lb,left,right,?_,
    (frame.trans left.frame).trans right.frame⟩
  intro i
  simpa only [fuel] using live i

theorem run {initial ram : Bytes} (h : ServicePlatform.Handoff initial ram)
    (pad : Bytes) (r : Mem) : ∃ z k, Run ram (image ram pad) r z k := by
  have ok := (admitted h pad).1
  obtain ⟨y,v,p,w,u,n,a,d,t⟩ := body ok (x := input ram)
    (ServicePlatformInitWarm.ready h) (fits h) (gas h) r
  have endp := finish h (ret h) (keep h) t.second.ready t.frame
  refine ⟨out p,173+a+d,linked h pad,guards h pad,ServicePlatformInitWarm.ready h,
    (Scrub.Low.linked ok .a p).1,
    ⟨y,v,p,w,u,n,a,d,t,endp,rfl,rfl⟩,endp.sp,endp.ready,endp.slots,endp.retained,
    fun i => charged t.second.ready i (t.live i),?_⟩
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl 173) t.first.bound) t.second.bound

/-- Each projected JA and JNE consumes the actual loaded fuel or the actual
return value on the branch that continues into the next call. -/
theorem continues {b i x z m n k} (g : Guards b) (l : Lane b i x z m n k) :
    gasPC b i (x.m.mem (8*(data i + 2))) = some (reservePC i - 31) ∧
    ∃ y u a d, Decision b i .reserve (reservePC i) (prepare x i) y (setup m i) u a ∧
      reserveNext b i (y.r 0) = some (reservePC i + 10) ∧
      Decision b i .dispatch (dispatchPC i) y z u n d ∧
      dispatchNext b i (z.r 0) = some (dispatchPC i + 10) ∧ k = a + d := by
  obtain ⟨y,u,a,d,left,right,count⟩ := l.calls
  refine ⟨?_,y,u,a,d,left,?_,right,?_,count⟩
  · rw [g.fuel, ite_eq_left l.fuel]
  · rw [g.reserve, left.guard]; rfl
  · rw [g.dispatch, right.guard]; rfl

/-- Determinism and the non-stepping RET bound any prefix, including the
empty prefix. The pending instruction and the suffix use the same state. -/
theorem before_ret {P : List XInstr} {a b p : Int} {x y t : XSt} {n k : Nat}
    (full : XSteps P a x b y n) (stop : fetchX P b = some .ret)
    (other : XSteps P a x p t k) :
    k ≤ n ∧ XSteps P p t b y (n-k) ∧ ∃ i, fetchX P p = some i := by
  induction full generalizing k with
  | refl =>
    cases other with
    | refl => exact ⟨Nat.le_refl _,.refl,_,stop⟩
    | step f h _ => rw [stop] at f; cases f; cases h
  | step f h rest ih =>
    cases other with
    | refl => exact ⟨Nat.zero_le _,.step f h rest,_,f⟩
    | step g z tail =>
      rw [f] at g; cases g
      rw [h] at z; cases z
      obtain ⟨le,path,atPC⟩ := ih stop tail
      exact ⟨Nat.succ_le_succ le,by rw [Nat.succ_sub_succ_eq_sub]; exact path,atPC⟩

open Scrub.Low.Access (Startup)

/-- Every prefix of the 14-word reset, with no caller-supplied termination,
hit, or alignment assumptions. The six save slots exclude the return PC. -/
theorem Run.reset_prefix {ram b r z k p y j} (s : Run ram b r z k)
    (steps : XSteps Scrub.reset 0 (enter (input ram)) p y j) :
    j ≤ 173 ∧ Dispatch.Low.Stable (enter (input ram)) y ∧
    (∀ a, ¬Startup a → y.m.mem a = (enter (input ram)).m.mem a) ∧
    ∀ i, fetchX Scrub.reset p = some i → Scrub.Low.Access.allowed p i ∧
      ∀ a w, Scrub.Low.Access.attempt y i = some (a,w) → a % 8 = 0 ∧
        ∀ d < 8, Startup (a+d) ∧ X86.xlate y.m (a+d) w = (some (a+d),y.m.tlb,0,y.m.mem) := by
  obtain ⟨_,_,_,_,_,_,_,_,t,_⟩ := s.path
  exact ⟨(before_ret t.path t.last steps).1,
    ServicePlatformInitReset.prefix_safe s.warm.sp s.warm.hot s.warm.stack steps⟩

/-- No choice of image padding, abstract scratch registers or call witnesses
changes the resulting projected supervisor machine or its body step count. -/
theorem Run.unique {ram b b' r r' z z' k k'} (s : Run ram b r z k)
    (s' : Run ram b' r' z' k') : z = z' ∧ k = k' := by
  obtain ⟨_,_,_,_,_,_,_,_,a,_,rfl,rfl⟩ := s.path
  obtain ⟨_,_,_,_,_,_,_,_,d,_,rfl,rfl⟩ := s'.path
  obtain ⟨rfl,_⟩ := ret_det a.last a.path d.path
  obtain ⟨rfl,rfl⟩ := ServicePlatformInitUnique.lane a.first d.first
  obtain ⟨rfl,rfl⟩ := ServicePlatformInitUnique.lane a.second d.second
  exact ⟨rfl,rfl⟩

/-- Choose one returned machine and instruction count before choosing the
uninstalled file bytes or the logical source evaluator's scratch registers. -/
theorem uniform {initial ram : Bytes} (h : ServicePlatform.Handoff initial ram) :
    ∃ z k, ∀ pad r, Run ram (image ram pad) r z k := by
  obtain ⟨z,k,ref⟩ := run h ram (fun _ => 0)
  refine ⟨z,k,?_⟩
  intro pad r
  obtain ⟨z',k',other⟩ := run h pad r
  obtain ⟨rfl,rfl⟩ := ref.unique other
  exact other

private theorem sized {x : XSt} {n : Mem} (s : State x n) : Quota.Low.Fits (ledger x) := by
  intro j hj
  rw [ledger, s.view j hj]
  exact s.fits j hj

theorem Run.fits {ram b r z k} (h : Run ram b r z k) : Quota.Low.Fits (ledger z) := by
  obtain ⟨_,_,p,_,_,_,_,_,t,_,rfl,_⟩ := h.path
  exact sized (x := p) t.second.ready

theorem Run.held {ram b r z k} (h : Run ram b r z k) (i : Bool) :
    Held (ledger z) i 1 false :=
  ⟨(h.charged i).1,by decide,(h.charged i).2⟩

#print axioms Run.fits
#print axioms Run.held
#print axioms uniform
#print axioms continues
#print axioms Run.reset_prefix
#print axioms Run.unique
#print axioms targets
#print axioms Body.start
#print axioms run
end FormLang.Architecture.ServicePlatformLaunch
