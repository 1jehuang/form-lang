import FormLang.Architecture.ServicePlatformDmaWrapper

/-! No projected startup step can publish a byte outside the reservation.
Lift the reset and quota prefix frames to the decoded PC path, then connect
them to the wrapper's intermediate machines, calls and translated returns.
This bound on CPU writes is needed for DMA reply independence, in addition
to the exclusion of DMA reads and writes from the service region. -/
namespace FormLang.Architecture.ServicePlatformDma
open Backend.X64 BootByteWalk ServicePlatformInitABI ServicePlatformInitCode
open ServicePlatformInitInput ServicePlatformInitPrefix ServicePlatformInitReturn
open ServicePlatformStep ServicePlatformInitPC
open ServicePlatform (reserved)
open Sys.KBootQuota (data addr offset)

variable {initial ram : Bytes} {x z : XSt} {k : Nat}

private theorem decoded {base P stop y p t j i} (h : Covered ram base P x stop y k)
    (lo : 0x10050b ≤ base) (pre : XSteps P 0 x p t j) (f : fetchX P p = some i) :
    fetch (rip base P p) t = some (.inr (withRel (relAt P p.toNat i) i), blen i) := by
  obtain ⟨_,_,_,op,d,_⟩ := h.at_cut _ _ _ pre
  obtain rfl := Option.some.inj (d.fetch.symm.trans f)
  have high := Nat.le_trans lo d.bounds.1
  rw [fetch,decodeWindow,ite_eq_right (by omega),ite_eq_left high,ServicePlatformStepWidth.decode d]
  rfl

private theorem callee {base P stop y ra} (h : Covered ram base P x stop y k)
    (lo : 0x10050b ≤ base) (ret : Guest.RetAccess.destination y = some ra)
    (frame : ∀ {p t j}, XSteps P 0 x p t j → Framed x t) :
    Local base x ra (back y) (k+1) := by
  have body {p t j q u n} (pre : XSteps P 0 x p t j) (tail : XSteps P p t q u n) :
      Local (rip base P p) t (rip base P q) u n := by
    induction tail generalizing j with
    | refl => exact .refl
    | @step p t i p' _ _ _ f a _ ih =>
      have more := pre.trans (.one f a)
      have op : step (rip base P p) t = some (rip base P p',exec1 i t) := by
        rw [step,decoded h lo pre f]
        change lowered _ _ _ = _
        rw [lowered,Int.natCast_add,successor base f a]
        have same : exec1 (withRel (relAt P p.toNat i) i) t = exec1 i t := by cases i <;> rfl
        simp [same]
      have fr : Framed t (exec1 i t) := fun v hv =>
        (frame more v hv).trans (frame pre v hv).symm
      exact .cons (framed_step op fr) op (ih more)
  have prefixPath := body .refl h.path
  rw [show rip base P 0 = base by simp [rip,bpos]] at prefixPath
  have op : step (rip base P stop) y = some (ra,back y) := by
    rw [step,decoded h lo h.path h.last]
    change popPC y = _
    rw [popPC,ret]; rfl
  exact prefixPath.trans (Steps.one (framed_step op (fun _ _ => rfl)) op)

variable {b : ByteArray} {m n : Sys.KAdmission.Mem} {i : Bool}

private theorem invoke {op pc} (s : State x m) (c : Routine ram b i op pc x z m n k) :
    Local (0xff000 + offset i op) (issue x i pc) pc z (k+1) := by
  obtain ⟨d,v,_,dec,_,ret,rfl,body⟩ := c
  apply callee body (by cases i <;> cases op <;> decide) ret
  intro p t j path a ha
  unfold reserved at ha
  apply ServicePlatformQuotaFrame.prefix_frame dec d.entry path a
  · unfold Quota.Low.Outside
    rw [(ServicePlatformInitDecision.issue_frame s i pc).1]
    omega
  · have range : 0xc0040 ≤ addr i ∧ addr i ≤ 0xc0047 := by cases i <;> decide
    intro r _ _; omega

private theorem tested_live (l : Intact ram x) : Intact ram (tested x) :=
  ⟨l.frame,l.wrapper,l.reads⟩

private theorem lane (h : ServicePlatform.Handoff initial ram) (s : State x m)
    (calls : TenantCalls ram b i x z m n k) (fuel : x.m.mem (8*(data i+2)) ≤ 256)
    {start : XSt} (atEntry : start = x ∨ start = tested x) :
    Local (reservePC i - 75) start (dispatchPC i + 10) (tested z) (k+21) ∧
      Intact ram (tested z) := by
  obtain ⟨live,pre,_,y,u,a,d,left,mid,_,right,last,_,count⟩ := calls
  have ready := (ServicePlatformInitPrepare.prepare_state (i := i) s (by rw [← s.gas]; exact fuel)).1
  have beginPath : Local (reservePC i - 75) start (reservePC i - 20) (prepare x i) 7 := by
    rcases atEntry with rfl|rfl
    · exact Wrapper.prepare fuel (ServicePlatformWrapPrepare.run h live fuel)
    · exact Wrapper.prepare (x := tested x) fuel (ServicePlatformWrapPrepare.run h (tested_live live) fuel)
  have args := Wrapper.arguments ready i (.inl rfl) (ServicePlatformWrapArgs.reserve pre i)
  have reserve := Wrapper.result i (.inl rfl) (ServicePlatformWrapResult.reserve mid left.1.guard i)
  rw [show reservePC i + 10 = dispatchPC i - 20 by cases i <;> decide] at reserve
  have ready' : State (tested y) u := by
    obtain ⟨sp,stack,hot,words,view,fits,gas,slot⟩ := left.1.ready
    exact ⟨sp,stack,hot,words,view,fits,gas,slot⟩
  have again := Wrapper.arguments ready' i (.inr rfl) (ServicePlatformWrapArgs.dispatch (tested_live mid) i)
  have dispatch := Wrapper.result i (.inr rfl) (ServicePlatformWrapResult.dispatch last right.1.guard i)
  have first := ((beginPath.trans args).trans (invoke ready left)).trans reserve
  have second := (again.trans (invoke (x := y) left.1.ready right)).trans dispatch
  refine ⟨?_,tested_live last⟩
  rw [show k + 21 = 7 + 4 + (a+1) + 2 + (4 + (d+1) + 2) by omega]
  exact first.trans second

/-- Every projected write from initial SUB to outer RET, including all
intermediate callee prefixes, is framed against the device exterior. -/
theorem frame {pad r} (h : ServicePlatform.Handoff initial ram)
    (l : ServicePlatformLaunch.Run ram (ServicePlatformSnapshot.image ram pad) r z k) :
    Local 0x10040d (input ram) 0x10011b z (k+49) := by
  have c := coverage h l
  obtain ⟨y,v,p,w,u,n,a,d,t,e,rfl,cost,reset,left,right⟩ := c.path
  have entry := Wrapper.enter c.initial l.warm.sp l.warm.stack
  have init := callee reset (by decide) t.destination (by
    intro pc x j path q hq
    apply (l.reset_prefix path).2.2.1 q
    unfold reserved at hq
    unfold Scrub.Low.Access.Startup
    omega)
  obtain ⟨first,_⟩ := lane h t.cleared left t.first.fuel (.inl rfl)
  obtain ⟨second,last⟩ := lane h t.first.ready right t.second.fuel (.inr rfl)
  have endp : Ended ram (tested p) := ⟨e.target,e.sp,e.ready,e.slots,e.retained,e.mem⟩
  have leave := Wrapper.leave (ServicePlatformWrapEnds.leave last t.second.ready.sp endp)
    (fun _ _ => rfl)
  rw [show k + 49 = 4 + (173+1) + (a+21) + (d+21) + 2 by omega]
  exact (((entry.trans init).trans first).trans second).trans leave

#print axioms frame
end FormLang.Architecture.ServicePlatformDma
