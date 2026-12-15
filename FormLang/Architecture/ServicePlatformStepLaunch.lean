import FormLang.Architecture.ServicePlatformStepBody
import FormLang.Architecture.ServicePlatformStepWalk
import FormLang.Architecture.ServicePlatformWrapArgs
import FormLang.Architecture.ServicePlatformWrapEnds
import FormLang.Architecture.ServicePlatformWrapPrepare
import FormLang.Architecture.ServicePlatformWrapResult

/-! Connected start_service path. Instructions are decoded from the current
machine at each step, including all caller branches, CALLs and RETs. The
initial state is still the warmed supervisor projection. See ServicePlatformStep
for the absolute data operand, flag and fetch conventions. -/
namespace FormLang.Architecture.ServicePlatformStepLaunch
open Backend.X64 BootByteWalk Sys.KBootQuota
open ServicePlatformInitABI ServicePlatformInitCode ServicePlatformInitInput
open ServicePlatformInitPrefix ServicePlatformInitReturn ServicePlatformStep

variable {initial ram : Bytes} {x z : XSt} {b : ByteArray} {m n : Sys.KAdmission.Mem}
  {i : Bool} {k : Nat}

private theorem afterTest (live : Intact ram x) : Intact ram (tested x) :=
  ⟨live.frame,live.wrapper,live.reads⟩

private theorem invoke {op pc} (c : Routine ram b i op pc x z m n k) :
    Path ram (0xff000 + offset i op) (issue x i pc) pc z (k+1) := by
  obtain ⟨_,v,_,_,_,ret,rfl,body⟩ := c
  exact ServicePlatformStepBody.run body (by cases i <;> cases op <;> decide) ret

/-- The last decision returns via CMP/JNE. Its flags carry into the next
phase, even though the next comparison or stack adjustment overwrites them. -/
private theorem lane (h : ServicePlatform.Handoff initial ram)
    (calls : TenantCalls ram b i x z m n k) (fuel : x.m.mem (8*(data i+2)) ≤ 256)
    {start : XSt} (atEntry : start = x ∨ start = tested x) :
    Path ram (reservePC i - 75) start (dispatchPC i + 10) (tested z) (k+21) ∧
      Intact ram (tested z) := by
  obtain ⟨live,pre,_,y,u,a,d,left,mid,_,right,last,_,count⟩ := calls
  have beginPath : Path ram (reservePC i - 75) start (reservePC i - 20) (prepare x i) 7 := by
    rcases atEntry with rfl|rfl
    · exact ServicePlatformWrapPrepare.run h live fuel
    · exact ServicePlatformWrapPrepare.run (i := i) h (afterTest live) fuel
  have args := ServicePlatformWrapArgs.reserve pre i
  have reserve := ServicePlatformWrapResult.reserve mid left.1.guard i
  rw [show reservePC i + 10 = dispatchPC i - 20 by cases i <;> decide] at reserve
  have again := ServicePlatformWrapArgs.dispatch (afterTest mid) i
  have dispatch := ServicePlatformWrapResult.dispatch last right.1.guard i
  have first := ((beginPath.trans args).trans (invoke left)).trans reserve
  have second := (again.trans (invoke (x := y) right)).trans dispatch
  refine ⟨?_,afterTest last⟩
  rw [show k + 21 = 7 + 4 + (a+1) + 2 + (4 + (d+1) + 2) by omega]
  exact first.trans second

/-- Four entry instructions, two 19-instruction lanes, two exit instructions,
and five callee returns extend the existing lowered cost by exactly 49. -/
theorem run {pad r} (h : ServicePlatform.Handoff initial ram)
    (l : ServicePlatformLaunch.Run ram (ServicePlatformSnapshot.image ram pad) r z k) :
    Path ram 0x10040d (input ram) 0x10011b z (k+49) := by
  have c := coverage h l
  obtain ⟨y,v,p,w,u,n,a,d,t,e,rfl,cost,reset,left,right⟩ := c.path
  have entry := ServicePlatformWrapEnds.enter c.initial l.warm.sp
  have init := entry.trans (ServicePlatformStepBody.run reset (by decide) t.destination)
  obtain ⟨first,_⟩ := lane h left t.first.fuel (.inl rfl)
  obtain ⟨second,last⟩ := lane h right t.second.fuel (.inr rfl)
  have endp : Ended ram (tested p) :=
    ⟨e.target,e.sp,e.ready,e.slots,e.retained,e.mem⟩
  have leave := ServicePlatformWrapEnds.leave last t.second.ready.sp endp
  rw [show k + 49 = 4 + (173+1) + (a+21) + (d+21) + 2 by omega]
  exact ((init.trans first).trans second).trans leave

open ServicePlatformStepMemory ServicePlatformStepMarks ServicePlatformInitBytes
open ServicePlatformStepCuts (every at_length trace)
open Sys.KBootPages (Tenant)

/-- One fixed launch outcome and cost, with enough information to execute
from the warmed projection using either low root at each instruction. -/
structure Connected (ram : Bytes) (z : XSt) (n : Nat) : Prop where
  path : Path ram 0x10040d (input ram) 0x10011b z n
  bound : n ≤ 878
  seed : Agrees (byte (input ram)) (input ram)
  returned : Intact ram z
  changed : ∀ i, let a := 8 * saved i
    ram a = 0 ∧ byte z a = 2

theorem connected {pad r} (h : ServicePlatform.Handoff initial ram)
    (l : ServicePlatformLaunch.Run ram (ServicePlatformSnapshot.image ram pad) r z k) :
    Connected ram z (k+49) := by
  have c := coverage h l
  have bound := l.bound
  exact ⟨run h l,by omega,ServicePlatformStepStore.seed h,c.returned,c.changed⟩

variable {pc j : Nat} {y : XSt}

/-- A strict prefix has a safe next instruction. The exact endpoint remains
intact but is stopped. No alternative projection can pass that endpoint. -/
theorem Connected.cut (c : Connected ram z k)
    (p : ServicePlatformStep.Trace 0x10040d (input ram) pc y j) :
    j ≤ k ∧ Path ram 0x10040d (input ram) pc y j ∧ Path ram pc y 0x10011b z (k-j) ∧
      Intact ram y ∧ (j < k → Safe ram pc y) ∧ (j = k → pc = 0x10011b ∧ y = z) := by
  obtain ⟨le,pre,tail,safe,done⟩ := every c.path p
  refine ⟨le,pre,tail,?_,safe,done⟩
  rcases Nat.lt_or_eq_of_le le with lt|eq
  · exact (safe lt).intact
  · rw [(done eq).2]; exact c.returned

/-- Read and execute exactly one instruction per element of the list. -/
def walked (ram : Bytes) (ts : List Tenant) :=
  ServicePlatformStepWalk.run ts 0x10040d (input ram) (byte (input ram))

/-- Every known trace prefix works with any equally long root list. -/
theorem Connected.walk (c : Connected ram z k) (ts : List Tenant)
    (p : ServicePlatformStep.Trace 0x10040d (input ram) pc y ts.length) :
    walked ram ts = some (pc,y,marks ts (byte y)) ∧ Agrees (marks ts (byte y)) y := by
  obtain ⟨_,pre,_,live,_⟩ := c.cut p
  exact ServicePlatformStepWalk.follow pre live ts [] rfl c.seed

/-- The ordered execution succeeds exactly for the direct trace prefixes,
including the empty one. Its data bytes are those of the same XSt, with
exactly the low page-table marks of the supplied root list. -/
theorem Connected.walk_iff (c : Connected ram z k) (ts : List Tenant) (m : Bytes) :
    walked ram ts = some (pc,y,m) ↔
      ServicePlatformStep.Trace 0x10040d (input ram) pc y ts.length ∧
      m = marks ts (byte y) := by
  constructor
  · intro found
    have le : ts.length ≤ k := by
      apply Nat.le_of_not_lt
      intro bad
      have no := ServicePlatformStepWalk.excess c.path c.returned ts (by omega) c.seed
      unfold walked at found
      rw [no] at found
      contradiction
    obtain ⟨q,w,p⟩ := at_length c.path ts.length le
    have eq := (c.walk ts p).1
    obtain ⟨rfl,e⟩ := Prod.mk.inj (Option.some.inj (found.symm.trans eq))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨p,rfl⟩
  · rintro ⟨p,rfl⟩
    exact (c.walk ts p).1

/-- Exact length, not just a maximum. -/
theorem Connected.length_iff (c : Connected ram z k) (ts : List Tenant) :
    (walked ram ts).isSome ↔ ts.length ≤ k := by
  constructor
  · intro ok
    obtain ⟨⟨pc,y,m⟩,found⟩ := Option.isSome_iff_exists.mp ok
    exact (c.cut ((c.walk_iff ts m).mp found).1).1
  · intro le
    obtain ⟨pc,y,p⟩ := at_length c.path ts.length le
    exact Option.isSome_iff_exists.mpr ⟨_,(c.walk ts p).1⟩

/-- The concrete post-fetch byte map also shows both reservations changing
from zero to two. The table bits are not silently restored between steps. -/
theorem Connected.finish (c : Connected ram z k) (ts : List Tenant) (len : ts.length = k) :
    walked ram ts = some (0x10011b,z,marks ts (byte z)) ∧
    Agrees (marks ts (byte z)) z ∧
    ∀ i, let a := 8 * saved i
      ram a = 0 ∧ marks ts (byte z) a = 2 := by
  obtain ⟨result,ok⟩ := c.walk ts (pc := 0x10011b) (y := z) (by rw [len]; exact trace c.path)
  refine ⟨result,ok,fun i => ⟨(c.changed i).1,?_⟩⟩
  have outside : Outside (8 * saved i) := by
    intro t l hl
    have lo : 0x103000 ≤ Sys.KBootPages.root t * 4096 := by cases t <;> decide
    have hi : 8 * saved i < 0x103000 := by cases i <;> decide
    omega
  exact (ok.outside _ outside).trans (c.changed i).2

#print axioms run
#print axioms connected
#print axioms Connected.walk_iff
#print axioms Connected.length_iff
#print axioms Connected.finish
end FormLang.Architecture.ServicePlatformStepLaunch
