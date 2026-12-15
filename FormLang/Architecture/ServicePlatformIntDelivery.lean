import FormLang.Architecture.ServicePlatformIntLive

/-! The slot view and byte stack of either software interrupt use one
post-fetch byte map. Neither the current token nor the stack top is supplied
by a second image. The comparison is on aligned words only. -/
namespace FormLang.Architecture.ServicePlatformIntDelivery
open Backend.X64 BootByteWalk ServicePlatformFirstResume ServicePlatformFirstEntry
open ServicePlatformIntRun ServicePlatformIntFrame ServicePlatformIntLive
open ServicePlatformFirstData (replace)
open ServiceStart (afterInt Initial)
open Sys.X86Trap (St cpl)
open ServiceHandoff (jobId)
open BootPair (token)

/-- The hardware source at the decoded length already contains the current
word used by the slot model and the TSS stack used by delivery. -/
theorem prior_at (i : Bool) (s : XSt) {u : St} {m : Bytes} (top : 8*u.rsp0 = token i + 16384)
    (tss : word m 0x1010c4 = token i + 16384) (cur : word m 0x101128 = token i) :
    source u m 2 = BootGate.prior (replace s m) i (afterInt u) := by
  have eq : (fun j => word m (8*j)) = (BootGate.prior (replace s m) i (afterInt u)).mem := by
    funext j
    change word m (8*j) = if 8*j = 0x101128 then token i else word m (8*j)
    split
    · next h => rw [h,cur]
    · rfl
  have rsp : word m (0x1010c0+4) / 8 = u.rsp0 := by
    change word m 0x1010c4 / 8 = _
    omega
  unfold source BootTSS.fromBytes
  rw [eq,rsp]
  rfl

theorem prior (s : XSt) {u : St} {m : Bytes} (top : 8*u.rsp0 = 0x10d000)
    (tss : word m 0x1010c4 = 0x10d000) (cur : word m 0x101128 = 0x109000) :
    source u m 2 = BootGate.prior (replace s m) false (afterInt u) :=
  prior_at false s top tss cur

def event (o : Output) (gf : Nat → Nat) (m : Bytes) (i : Bool := false) : Event :=
  ⟨BootGate.enter (replace o.cpu m) i .yield (afterInt o.user) gf, saved m o.user⟩

def model (o : Output) (gf : Nat → Nat) (m : Bytes) (i : Bool := false) : XSt :=
  BootInterrupt.install (replace o.cpu m) i (BootGate.trap .yield (afterInt o.user) gf)

variable {initial ram b m : Bytes} {x : XSt} {t : Sys.KBootPages.Tenant}
  {scratch : St} {o : Output}

/-- Fetch under the interrupted job's root *after* the five hardware stores.
The stub walk is idempotent because setup already marked this low path. -/
theorem deliver_at (i : Bool) (h : ServicePlatform.Handoff initial ram)
    (root : o.cpu.m.cr3 = Sys.KBootPages.root (jobId i) * 4096) (user : cpl o.user = 3)
    (top : 8*o.user.rsp0 = token i + 16384) (l : Live ram o m i) (gf : Nat → Nat) :
    deliverAt i o gf 128 2 m = some (event o gf m i) := by
  have hw := prior_at i o.cpu top l.tss l.current
  have low : 0x100232 ≤ BootInterrupt.frame i + 136 := by cases i <;> decide
  have fetched : ServicePlatformNormalize.execute false (jobId i)
      (Sys.X86Trap.deliver 0x100229 gf (source o.user m 2)) (hardware m (source o.user m 2))
      (ServicePlatformNormalize.cost false) =
      some (ServicePlatformNormalize.finish false (Sys.X86Trap.deliver 0x100229 gf (source o.user m 2))
        (hardware m (afterInt o.user))) := by
    have a := ServicePlatformNormalizeWalk.yield_at (jobId i) h
      (hardware_tables_at i (u := afterInt o.user) l.tables top).valid
      (fun a lo hi => (hardware_off_at i m (u := afterInt o.user) top a
        (.inl (Nat.lt_of_lt_of_le hi low))).trans (l.code a lo hi))
    rw [ServicePlatformIntMarks.commute_at i m (u := afterInt o.user) top,l.marked] at a
    rw [hw]
    exact ServicePlatformNormalize.complete (exit := false) (gf := gf)
      (u := BootGate.prior (replace o.cpu m) i (afterInt o.user)) (post := hardware m (afterInt o.user)) a
  simp only [deliverAt,user,root,l.target,l.tss,and_self,guard,↓reduceIte,pure,
    Option.bind_eq_bind,Option.bind_some,fetched]
  rw [hw]
  rfl

theorem execute_at (i : Bool) (h : ServicePlatform.Handoff initial ram)
    (root : o.cpu.m.cr3 = Sys.KBootPages.root (jobId i) * 4096) (user : cpl o.user = 3)
    (top : 8*o.user.rsp0 = token i + 16384) (l : Live ram o m i) (gf : Nat → Nat) :
    ServicePlatformIntRun.runAt i o gf = some (event o gf m i) := by
  simp only [ServicePlatformIntRun.runAt,l.fetched,Option.bind_eq_bind,Option.bind_some]
  exact deliver_at i h root user top l gf

theorem execute (h : ServicePlatform.Handoff initial ram) (ret : Returned t x b scratch o)
    (l : Live ram o m) (gf : Nat → Nat) : ServicePlatformIntRun.run o gf = some (event o gf m) :=
  execute_at false h ret.switched.root ret.first.user ret.top l gf

structure Normal (o : Output) (gf : Nat → Nat) (m : Bytes) (e : Event) (i : Bool := false) : Prop where
  kernel : cpl e.trap = 0
  pc : e.trap.rip = 0x100239
  stack : 8*e.trap.rsp = BootInterrupt.frame i + 120
  regs : (e.kernel o.cpu).m.reg = (model o gf m i).m.reg
  df : (e.kernel o.cpu).df = (model o gf m i).df
  aligned : ∀ a, a%8 = 0 → (e.kernel o.cpu).m.mem a = (model o gf m i).m.mem a

theorem normalized_at (i : Bool) (init : Initial i o.user) (top : 8*o.user.rsp0 = token i + 16384)
    (l : Live ram o m i) (gf : Nat → Nat) : Normal o gf m (event o gf m i) i := by
  obtain ⟨_,kernel,pc,same⟩ := BootGate.normalized (i := i) (u := afterInt o.user)
    init.cs top (replace o.cpu m) .yield gf
  have regs := congrArg (fun z : XSt => z.m.reg) same
  have df := congrArg XSt.df same
  have mem := ServicePlatformIntFrame.words_at i init top l.current o.cpu gf
  refine ⟨kernel,pc,?_,regs,df,mem⟩
  change 8*(o.user.rsp0-5-1-1) = _
  have len : BootInterrupt.frame i + 176 = token i + 16384 := by cases i <;> rfl
  omega

theorem normalized (ret : Returned t x b scratch o) (l : Live ram o m) (gf : Nat → Nat) :
    Normal o gf m (event o gf m) :=
  normalized_at false ret.first ret.top l gf

theorem invoke_at (i : Bool) {code : ByteArray} (cert : PairedImage.accept code = true)
    (init : Initial i o.user) (top : 8*o.user.rsp0 = token i + 16384) (gf : Nat → Nat) (m : Bytes) :
    BootIDT.invoke code 128 true (replace o.cpu m) i (afterInt o.user) gf = some (model o gf m i) :=
  (BootIDT.delivers cert .yield _ i _ gf).trans
    (BootGate.run_correct (i := i) (u := afterInt o.user) cert init.cs top _ .yield gf)

theorem invoke {code : ByteArray} (cert : PairedImage.accept code = true)
    (ret : Returned t x b scratch o) (gf : Nat → Nat) (m : Bytes) :
    BootIDT.invoke code 128 true (replace o.cpu m) false (afterInt o.user) gf = some (model o gf m) :=
  invoke_at false cert ret.first ret.top gf m

#print axioms prior_at
#print axioms deliver_at
#print axioms execute_at
#print axioms normalized_at
#print axioms invoke_at
end FormLang.Architecture.ServicePlatformIntDelivery
