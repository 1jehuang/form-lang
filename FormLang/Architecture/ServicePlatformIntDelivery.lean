import FormLang.Architecture.ServicePlatformIntLive

/-! The slot view and the byte stack of the first software interrupt use
one post-fetch byte map. Neither the current token nor the stack top is
supplied by a second image. The comparison is on aligned words only. -/
namespace FormLang.Architecture.ServicePlatformIntDelivery
open Backend.X64 BootByteWalk ServicePlatformFirstResume ServicePlatformFirstEntry
open ServicePlatformIntRun ServicePlatformIntFrame ServicePlatformIntLive
open ServicePlatformFirstData (replace)
open ServiceStart (afterInt)
open Sys.X86Trap (St cpl)

/-- The hardware source at the decoded length already contains the
current word used by the slot model and the TSS stack used by delivery. -/
theorem prior (s : XSt) {u : St} {m : Bytes} (top : 8*u.rsp0 = 0x10d000)
    (tss : word m 0x1010c4 = 0x10d000) (cur : word m 0x101128 = 0x109000) :
    source u m 2 = BootGate.prior (replace s m) false (afterInt u) := by
  have eq : (fun j => word m (8*j)) = (BootGate.prior (replace s m) false (afterInt u)).mem := by
    funext j
    change word m (8*j) = if 8*j = 0x101128 then 0x109000 else word m (8*j)
    split
    · next h => rw [h,cur]
    · rfl
  have rsp : word m (0x1010c0+4) / 8 = u.rsp0 := by
    change word m 0x1010c4 / 8 = _
    omega
  unfold source BootTSS.fromBytes
  rw [eq,rsp]
  rfl

def event (o : Output) (gf : Nat → Nat) (m : Bytes) : Event :=
  ⟨BootGate.enter (replace o.cpu m) false .yield (afterInt o.user) gf, saved m o.user⟩

def model (o : Output) (gf : Nat → Nat) (m : Bytes) : XSt :=
  BootInterrupt.install (replace o.cpu m) false (BootGate.trap .yield (afterInt o.user) gf)

variable {initial ram b m : Bytes} {x : XSt} {t : Sys.KBootPages.Tenant}
  {scratch : St} {o : Output}

/-- Fetch the stub *after* the five hardware stores. Its walk is idempotent
on this RAM, since the earlier setup fetches already set the accessed bits. -/
theorem execute (h : ServicePlatform.Handoff initial ram) (ret : Returned t x b scratch o)
    (l : Live ram o m) (gf : Nat → Nat) : ServicePlatformIntRun.run o gf = some (event o gf m) := by
  have hw := prior o.cpu ret.top l.tss l.current
  have fetched : ServicePlatformIntStub.run (Sys.X86Trap.deliver 0x100229 gf (source o.user m 2)).rip
      (hardware m (source o.user m 2)) = some (128,0x100239,hardware m (afterInt o.user)) := by
    have a := ServicePlatformIntStub.fetch h (hardware_tables (u := afterInt o.user) l.tables ret.top).valid
      (fun a lo hi => (hardware_off m (u := afterInt o.user) ret.top a (by omega)).trans (l.code a lo hi))
    rw [ServicePlatformIntMarks.commute m (u := afterInt o.user) ret.top,l.marked] at a
    rw [hw]
    exact a
  simp only [ServicePlatformIntRun.run,l.fetched,Option.bind_eq_bind,Option.bind_some,
    ServicePlatformIntRun.deliver,ret.first.user,ret.switched.root,l.target,l.tss,and_self,
    guard,↓reduceIte,pure,fetched]
  rw [hw]
  rfl

structure Normal (o : Output) (gf : Nat → Nat) (m : Bytes) (e : Event) : Prop where
  kernel : cpl e.trap = 0
  pc : e.trap.rip = 0x100239
  stack : 8*e.trap.rsp = 0x10cfc8
  regs : (e.kernel o.cpu).m.reg = (model o gf m).m.reg
  df : (e.kernel o.cpu).df = (model o gf m).df
  aligned : ∀ a, a%8 = 0 → (e.kernel o.cpu).m.mem a = (model o gf m).m.mem a

theorem normalized (ret : Returned t x b scratch o) (l : Live ram o m) (gf : Nat → Nat) :
    Normal o gf m (event o gf m) := by
  obtain ⟨_,kernel,pc,same⟩ := BootGate.normalized (i := false) (u := afterInt o.user)
    ret.first.cs ret.top (replace o.cpu m) .yield gf
  have regs := congrArg (fun z : XSt => z.m.reg) same
  have df := congrArg XSt.df same
  have mem := ServicePlatformIntFrame.words ret.first ret.top l.current o.cpu gf
  refine ⟨kernel,pc,?_,regs,df,mem⟩
  change 8*(o.user.rsp0-5-1-1) = _
  have top := ret.top
  omega

theorem invoke {code : ByteArray} (cert : PairedImage.accept code = true)
    (ret : Returned t x b scratch o) (gf : Nat → Nat) (m : Bytes) :
    BootIDT.invoke code 128 true (replace o.cpu m) false (afterInt o.user) gf = some (model o gf m) :=
  (BootIDT.delivers cert .yield _ false _ gf).trans
    (BootGate.run_correct (i := false) (u := afterInt o.user) cert ret.first.cs ret.top _ .yield gf)

#print axioms prior
#print axioms execute
#print axioms normalized
#print axioms invoke
end FormLang.Architecture.ServicePlatformIntDelivery
