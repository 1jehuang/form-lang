import FormLang.Architecture.ServicePlatformInitDecode
import FormLang.Architecture.ServicePlatformInitFetch
import FormLang.Architecture.ServicePlatformInitSlots
import FormLang.Architecture.ServicePlatformInitWindows
import FormLang.Architecture.ServicePlatformQuotaFrame

/-! Startup text in the states that execute the paired reset and quota routines.
Each observation starts with the *current* word map. Walk histories here are
separate projections from that map, not extra steps interleaved with XSteps. -/
namespace FormLang.Architecture.ServicePlatformInitPrefix
open Backend.X64 BootByteWalk Sys.KBootQuota
open Sys.KAdmission (Mem)
open ServicePlatformInitABI ServicePlatformInitCode ServicePlatformInitInput
open ServicePlatformInitLane ServicePlatformInitPC ServicePlatformInitReturn ServicePlatformLaunch
open ServicePlatformInitFetch (Read)
open ServicePlatformInitReset (enter)
open ServicePlatformSnapshot (image admitted)

variable {initial ram pad : Bytes}

/-- Wrapper and both code regions survive the writes. The two reservation
words at 0x101000 and 0x101008 are not code and do change. -/
structure Intact (ram : Bytes) (t : XSt) : Prop where
  frame : Frame (input ram) t
  wrapper : ServiceLoader.block (ServicePlatformInitBytes.byte t) 0x10040d 254 = caller.data.toList
  reads : ∀ v, (0x100000 ≤ v ∧ v < 0x100db4) ∨ (0x117000 ≤ v ∧ v < 0x117c39) ∨
    (0x101010 ≤ v ∧ v < 0x10106b) → Read t v

private theorem intact {t} (h : ServicePlatform.Handoff initial ram) (f : Frame (input ram) t) :
    Intact ram t := ⟨f,ServicePlatformInitWindows.wrapper h f,ServicePlatformInitFetch.read h f⟩

/-- At every cut, including the pending RET, the suffix reaches the original
terminal state. The decoder consumes the exact bytes from the current RIP. -/
structure Covered (ram : Bytes) (base : Nat) (P : List XInstr) (x : XSt)
    (stop : Int) (y : XSt) (n : Nat) : Prop where
  path : XSteps P 0 x stop y n
  last : fetchX P stop = some .ret
  range : (0x100000 ≤ base ∧ base + bpos P P.length ≤ 0x100db4) ∨
    (0x117000 ≤ base ∧ base + bpos P P.length ≤ 0x117c39)
  at_cut : ∀ p t k, XSteps P 0 x p t k → k ≤ n ∧ XSteps P p t stop y (n-k) ∧ Intact ram t ∧
    ∃ i, ServicePlatformInitDecode.Instruction (ServicePlatformInitBytes.byte t) base P p i ∧
      ∀ j, j < blen i → Read t (rip base P p + j)

private theorem cover {P x stop y n base len}
    (h : ServicePlatform.Handoff initial ram) (full : XSteps P 0 x stop y n)
    (last : fetchX P stop = some .ret)
    (keep : ∀ {p t k}, XSteps P 0 x p t k → Frame (input ram) t)
    (range : (0x100000 ≤ base ∧ base + bpos P P.length ≤ 0x100db4) ∨
      (0x117000 ≤ base ∧ base + bpos P P.length ≤ 0x117c39))
    (ok : ∀ i ∈ P, XOk i)
    (enc : ∀ {t}, Frame (input ram) t → encFrom P 0 P =
      .ok (ServiceLoader.block (ServicePlatformInitBytes.byte t) base len)) :
    Covered ram base P x stop y n := by
  refine ⟨full,last,range,?_⟩
  intro p t k steps
  obtain ⟨bound,tail,i,fetch⟩ := before_ret full last steps
  have state := intact h (keep steps)
  have ins := ServicePlatformInitDecode.instruction (enc state.frame) ok fetch
  refine ⟨bound,tail,state,i,ins,?_⟩
  intro j hj
  obtain ⟨lo,hi⟩ := ins.bounds
  apply state.reads
  omega

private theorem reset {y} (h : ServicePlatform.Handoff initial ram)
    (full : XSteps Scrub.reset 0 (enter (input ram)) 28 y 173)
    (last : fetchX Scrub.reset 28 = some .ret) :
    Covered ram 0x100cb0 Scrub.reset (enter (input ram)) 28 y 173 := by
  have w := ServicePlatformInitWarm.ready h
  refine cover (base := 0x100cb0) (len := 100) h full last
    (ServicePlatformInitReset.prefix_frame w.sp w.hot w.stack)
    (.inl ⟨by decide,?_⟩) (fnCode_xok Scrub.native_lowers) ?_
  · rw [Scrub.reset_decoded.2.2.1]; decide
  · intro t f
    rw [ServicePlatformInitWindows.reset h f]
    exact Scrub.reset_encoded

/-- The actual CALL, decoded body and pre-RET machine of a decision. -/
def Routine (ram : Bytes) (b : ByteArray) (i : Bool) (op : Sys.KAdmission.Op) (pc : Nat) (x z : XSt)
    (m n : Mem) (k : Nat) : Prop :=
  Decision b i op pc x z m n k ∧ ∃ v body, Quota.Low.Decoded b i op body ∧
    Quota.Low.Post (issue x i pc) v i n 1 ∧ Guest.RetAccess.destination v = some pc ∧
    z = back v ∧ Covered ram (0xff000 + offset i op) (Quota.Low.text body) (issue x i pc)
      (Quota.Low.stop i op) v k

private theorem routine {x z m n k i op pc} (h : ServicePlatform.Handoff initial ram)
    (s : State x m) (f : Frame (input ram) x)
    (d : Decision (image ram pad) i op pc x z m n k) :
    Routine ram (image ram pad) i op pc x z m n k := by
  obtain ⟨v,⟨body,dec,steps,last,post⟩,ret,out⟩ := d.path
  have gate := (admitted h pad).1
  obtain ⟨sp,frame⟩ := ServicePlatformInitDecision.issue_frame s i pc
  obtain ⟨bytes,ok⟩ := ServicePlatformQuotaExtent.encoded gate dec
  let P := Quota.Low.text body
  refine ⟨d,v,body,dec,post,ret,out,cover (len := bpos P P.length) h steps last ?_ ?_ ok ?_⟩
  · intro p t j path
    apply (f.trans frame).trans
    intro a ha
    apply ServicePlatformQuotaFrame.prefix_frame dec d.entry path a
    · unfold Quota.Low.Outside
      rw [sp]
      have := ha.2.2
      omega
    · intro l _ _
      have lo : 0x80000 ≤ addr i := by cases i <;> decide
      have := ha.1
      omega
  · have range := ServicePlatformQuotaExtent.extent gate dec
    dsimp only at range
    omega
  · intro t keep
    rw [ServicePlatformInitWindows.quota h keep dec]
    exact bytes

open ServicePlatformInitGuard

/-- Both decisions use the actual return states tested by the caller. -/
def TenantCalls (ram : Bytes) (b : ByteArray) (i : Bool) (x z : XSt) (m n : Mem) (k : Nat) : Prop :=
  Intact ram x ∧ Intact ram (prepare x i) ∧
  gasPC b i (x.m.mem (8*(data i + 2))) = some (reservePC i - 31) ∧
  ∃ y u a d, Routine ram b i .reserve (reservePC i) (prepare x i) y (setup m i) u a ∧
    Intact ram y ∧ reserveNext b i (y.r 0) = some (reservePC i + 10) ∧
    Routine ram b i .dispatch (dispatchPC i) y z u n d ∧
    Intact ram z ∧ dispatchNext b i (z.r 0) = some (dispatchPC i + 10) ∧ k = a + d

private theorem tenantCalls {i x z m n k} (h : ServicePlatform.Handoff initial ram)
    (g : Guards (image ram pad)) (s : State x m) (f : Frame (input ram) x)
    (l : Lane (image ram pad) i x z m n k) : TenantCalls ram (image ram pad) i x z m n k := by
  obtain ⟨gas,y,u,a,d,left,skip,right,pc,cost⟩ := continues g l
  have small : m (data i + 2) ≤ 256 := by rw [← s.gas i]; exact l.fuel
  obtain ⟨pre,frame,_⟩ := ServicePlatformInitPrepare.prepare_state s small
  have fp := f.trans frame
  have fy := fp.trans left.frame
  exact ⟨intact h f,intact h fp,gas,y,u,a,d,routine h pre fp left,
    intact h fy,skip,routine h left.ready fy right,intact h (f.trans l.frame),pc,cost⟩

/-- A single path through all five bodies, with its original machines, ledgers,
step counts and guards. No claim that the entire PT_LOAD is immutable. -/
structure Coverage (ram : Bytes) (b : ByteArray) (r : Mem) (z : XSt) (k : Nat) : Prop where
  initial : Intact ram (input ram)
  returned : Intact ram z
  changed : ∀ i, let a := 8 * Sys.KBootQuota.saved i
    ram a = 0 ∧ ServicePlatformInitBytes.byte z a = 2
  path : ∃ y v p w u n a d, Body b r (input ram) y v p w u n a d ∧ Ended ram p ∧
    z = out p ∧ k = 173 + a + d ∧ Covered ram 0x100cb0 Scrub.reset (enter (input ram)) 28 y 173 ∧
    TenantCalls ram b false (back y) v w u a ∧ TenantCalls ram b true v p u n d

theorem coverage {r z k} (h : ServicePlatform.Handoff initial ram)
    (run : ServicePlatformLaunch.Run ram (image ram pad) r z k) : Coverage ram (image ram pad) r z k := by
  obtain ⟨y,v,p,w,u,n,a,d,t,e,eq,cost⟩ := run.path
  have c := reset h t.path t.last
  have after : Frame (input ram) (back y) := (c.at_cut 28 y 173 t.path).2.2.1.frame
  have final : Frame (input ram) z := by rw [eq]; exact t.frame
  exact ⟨intact h (fun _ _ => rfl),intact h final,ServicePlatformInitSlots.changed h run,
    y,v,p,w,u,n,a,d,t,e,eq,cost,c,
    tenantCalls h run.guards t.cleared after t.first,
    tenantCalls h run.guards t.first.ready (after.trans t.first.frame) t.second⟩

#print axioms coverage
end FormLang.Architecture.ServicePlatformInitPrefix
