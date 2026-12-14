import FormLang.Architecture.ServicePilotIretLink
import FormLang.Architecture.ServicePilotTableRun

/-! Discharging the `record` premise of `ServicePilotIretLink` from the loaded run.

The job record words `token t + 8` (`0x109008`, `0x113008`) are fixed by every
step of the loaded pilot run, exactly as `ServicePilotTableRun` fixes the table
cells: user run and INT 129 delivery, reset wrapper, dispatch and reload, RAM
inheritance from A to B, and the voluntary-yield roundtrip. Hence
`run_record`: `p.d.out.m.mem (token t + 8) = jobCR3 b t` for both tenants.
The pilot frame `ServicePilotFrame.build` does not write them (`build_record`)
nor any table cell (`build_tables`), giving `loaded_path_ready` /
`loaded_pilot_path` without the `record` and `ByteTables` premises.

Tenant B: the checked publish code loads `MOV EAX, token false` at `0x4fc`
(`ServicePilotIretLink.sites`), so `supervisorPath` reads the record word at
`token false + 8` on every memory. `only_a` shows that on the loaded pilot the
path's CR3 is `jobCR3 b .a`, which differs from `jobCR3 b .b`. B is not
reachable from this site; `run_record` covers its record word for a future B
site. The GPR restore of `restoreBytes` is still not put into `MSt.reg`. -/
namespace FormLang.Architecture.ServicePilotRecordLink
open Backend.X64 Guest BootPair ServiceRun ServiceCertificate ServiceHandoff ServiceReuse
open ServiceRetirement
open ServicePilotTableBridge (ByteTables)
open BootCallSite (reload service)

/-- The two job record CR3 words. -/
def Rec (a : Nat) : Prop := a = token false + 8 ∨ a = token true + 8

theorem rec_range {a : Nat} (h : Rec a) : a = 0x109008 ∨ a = 0x113008 := by
  rcases h with rfl | rfl <;> decide

variable {b : Image} {uart : Receipt.Bytes} {B : Nat} {lsr : Nat → Nat}

theorem rec_guest_cells (ok : ServiceCapstone.check b = some uart) {i : Bool} {irq : XSt}
    (e : ExitAt b i irq) {a : Nat} (c : Rec a) : irq.m.mem a = e.x.m.mem a := by
  obtain ⟨valid, shim, _⟩ := ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1
  have cert := (gate valid).1
  have r := rec_range c
  let s := ServiceExitGate.supervisor e.kernel (Exit.publish (exec1 .ret e.z))
  let u := BootTSS.setStack (BootTSS.planned b i) e.user
  have hit := BootIDT.delivers cert .exit s i u e.gf
  rw [BootGate.run_correct cert (show u.cs = 0x23 from e.cs)
    (BootTSS.stack cert (BootTSS.selected cert i) e.user).1] at hit
  have eq := Option.some.inj (e.entered.symm.trans hit)
  have keep := BootSecondEntry.outside_writes valid shim e.start e.shim e.path a
    (by cases i <;> simp only [Low.Wrapper.Outside, Low.Wrapper.stackPA, jobId,
          Sys.KBootQuota.job, ↓reduceIte, Bool.false_eq_true, Sys.KBootPages.root, Low.Wrapper.pageVA, Low.Wrapper.top] <;> omega)
    (by cases i <;> simp only [Shim.slotPA, jobId, Sys.KBootQuota.job, ↓reduceIte, Bool.false_eq_true, Sys.KBootPages.root] <;> omega)
    (by cases i <;> simp only [Placement.dataPA, jobId, Sys.KBootQuota.job, ↓reduceIte, Bool.false_eq_true, Sys.KBootPages.root] <;> omega)
    (by cases i <;> simp only [Placement.dataPA, jobId, Sys.KBootQuota.job, ↓reduceIte, Bool.false_eq_true, Sys.KBootPages.root] <;> omega)
  refine Eq.trans (b := s.m.mem a) ?_ keep
  rw [eq]
  have f : BootInterrupt.frame i = if i then 1142608 else 1101648 := by cases i <;> rfl
  have cur : BootInterrupt.current = 1052968 := rfl
  have ne (k : Nat) (hk : k ≤ 48) : a ≠ BootInterrupt.frame i + 120 + k := by
    rw [f]; cases i <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have n0 : a ≠ BootInterrupt.frame i + 120 := ne 0 (by decide)
  simp only [BootInterrupt.install, ite_eq_right (show a ≠ BootInterrupt.current by omega),
    ite_eq_right n0, ite_eq_right (ne 8 (by decide)), ite_eq_right (ne 16 (by decide)),
    ite_eq_right (ne 24 (by decide)), ite_eq_right (ne 32 (by decide)),
    ite_eq_right (ne 40 (by decide)), ite_eq_right (ne 48 (by decide))]



theorem rec_reset_cells {i : Bool} (l : Lane b i B lsr) {a : Nat} (c : Rec a) :
    l.y.m.mem a = l.irq.m.mem a := by
  have r := rec_range c

  refine (l.effect.frame a ?_ ?_).trans (l.ready.rest a ?_)
  · unfold Scrub.Low.outside
    cases i <;> simp only [Scrub.Low.stack, BootTSS.tenant, Sys.KBootPages.root, ↓reduceIte,
      Bool.false_eq_true] <;> omega
  · intro n hn
    cases i <;> simp only [Scrub.Low.first, BootTSS.tenant, Sys.KBootPages.root, ↓reduceIte,
      Bool.false_eq_true] <;> omega
  · have w : BootSerialAccess.word i 2 = if i then 1142584 else 1101624 := by cases i <;> rfl
    have f : BootInterrupt.frame i = if i then 1142608 else 1101648 := by cases i <;> rfl
    unfold BootExitToReset.Outside
    rw [w, f]; cases i <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

open Dispatch BootWrapped BootCallSite in
/-- Terminal dispatch and branch reload fix table cells. -/
theorem rec_dispatch_cells {i : Bool}
    (l : Lane b i B lsr) {a : Nat} (c : Rec a) : l.out.m.mem a = l.y.m.mem a := by
  have r := rec_range c
  have h := ServiceDispatch.ready l.incoming l.ready l.effect
  obtain ⟨args,e,sv,_,mem,read⟩ := prepare h
  obtain ⟨_,sp,_⟩ := issued h
  obtain ⟨w,path,stop,_,_,_,_,cells,hits⟩ := Low.wrapped e _ sv
  obtain ⟨rfl,_⟩ := Backend.X64.ret_det stop l.branch.run path
  have out : a < stack i - 48 ∨ stack i + 8 ≤ a := by
    have s : stack i = if i then 1142600 else 1101640 := by cases i <;> rfl
    rw [s]; cases i <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have nd : a ≠ 8*result := by
    have e : 8*result = 1052976 := rfl
    omega
  have ns : a ≠ stack i := by omega
  have nsl : a ≠ 8*slot i := by
    have e : 8*slot i = if i then 1126400 else 1085440 := by cases i <;> rfl
    rw [e]; cases i <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have safe : Low.Outside (issue service (ServiceDispatch.stage l.y)) a := by
    rw [Low.Outside,sp]; exact out
  have cur : (issue service (ServiceDispatch.stage l.y)).r 7 = slot i := args.1
  have dest : (issue service (ServiceDispatch.stage l.y)).r 1 = result := args.2.2.2
  have zero : (issue service (ServiceDispatch.stage l.y)).r 2 = 0 := args.2.2.1
  unfold Lane.out
  rw [BootScheduleFrame.reload_mem (site := service) (hits _ _ read),cells _ safe,
    Low.writes,cur,dest,zero,mem]
  simp only [X86.upd,ite_eq_right nd,ite_eq_right ns,ite_eq_right nsl]
  rfl

/-- One lane: guest run, IRQ, reset wrapper, dispatch and reload. -/
theorem rec_lane_cells (ok : ServiceCapstone.check b = some uart) {i : Bool}
    (l : Lane b i B lsr) {a : Nat} (c : Rec a) : l.out.m.mem a = l.guest.x.m.mem a :=
  (rec_dispatch_cells l c).trans ((rec_reset_cells l c).trans (rec_guest_cells ok l.guest c))

/-- The whole pair, including the RAM inheritance from A to B. -/
theorem rec_pair_cells (ok : ServiceCapstone.check b = some uart) (p : Pair b B lsr)
    {a : Nat} (c : Rec a) : p.d.out.m.mem a = p.a.guest.x.m.mem a := by
  have eq : p.d.guest.x.m.mem = p.a.out.m.mem := by rw [p.inherited]; rfl
  rw [rec_lane_cells ok p.d c, eq, rec_lane_cells ok p.a c]


section Yield
open Guest BootInterrupt BootCallSite ServiceStart
open BootWrapped (stack)

private theorem save_outside {i x} (inc : Incoming x i) (p : Nat)
    (away : p < frame i ∨ frame i + 168 < p) : (save x).m.mem p = x.m.mem p := by
  have sp : (cld x).r RSP = frame i + 120 := inc.sp
  have hits (k) (hk : k < regs.length) :
      Dispatch.Low.Hit (cld x).m ((cld x).r RSP - 8*(k+1)) true := by
    rw [sp]; change k < 15 at hk
    rw [show frame i + 120 - 8*(k+1) = frame i + (120-8*(k+1)) by omega]
    exact (operand_hits inc).2.2 true _ (by omega)
  obtain ⟨_,_,rest,_⟩ := Dispatch.Low.pushes regs (cld x) (by decide)
    (by rw [sp]; change 120 ≤ _; omega) hits
  apply rest
  rw [sp,show 8*regs.length = 120 by rfl]; omega

open BootGate Sys.X86Trap in
private theorem projected (s : XSt) (i : Bool) (u : St) (pc vec next : Nat) (gf : Nat → Nat)
    (top : 8*u.rsp0 = token i + 16384) (p : Nat) (ne : p ≠ current)
    (sep : p < frame i ∨ frame i + 168 < p) :
    let hw := deliver pc gf (prior s i u)
    (project s {push vec (push 0 hw) with rip := next}).m.mem p = s.m.mem p := by
  have size : frame i + 176 = token i + 16384 := by cases i <;> decide
  simp only [project,push,deliver,prior,Sys.X86Trap.upd,frameMem]
  have pos : 8*u.rsp0 = frame i + 176 := top.trans size.symm
  clear top size
  generalize frame i = f at pos sep
  generalize u.rsp0 = t at pos ⊢
  by_cases ha : p % 8 = 0
  · rw [ite_eq_left ha,show 8*(p/8) = p by omega]
    have low : 7 ≤ t := by omega
    have off (j : Nat) (hj : t - 7 ≤ j) (up : j < t) : p / 8 ≠ j := by omega
    rw [ite_eq_right (show p ≠ 8*(t-5-1-1+5) by omega),
      ite_eq_right (off _ (by omega) (by omega)),ite_eq_right (off _ (by omega) (by omega)),
      ite_eq_right (off _ (by omega) (by omega)),ite_eq_right (off _ (by omega) (by omega)),
      ite_eq_right (off _ (by omega) (by omega)),ite_eq_right (off _ (by omega) (by omega)),
      ite_eq_right (off _ (by omega) (by omega)),ite_eq_right ne]
  · rw [ite_eq_right ha]

private theorem gate_outside {b s i u gf x}
    (gate : BootIDT.invoke b 128 true s i
      (BootTSS.setStack (BootTSS.planned b i) u) gf = some x)
    (p : Nat) (ne : p ≠ current) (sep : p < frame i ∨ frame i + 168 < p) :
    x.m.mem p = s.m.mem p := by
  have top : 8*(BootTSS.setStack (BootTSS.planned b i) u).rsp0 = token i + 16384 := by
    change 8*((token i+16384)/8) = token i+16384
    cases i <;> decide
  unfold BootIDT.invoke at gate
  simp only [bind,Option.bind_eq_some_iff] at gate
  obtain ⟨pc,_,⟨vec,next⟩,_,_,_,gate⟩ := gate
  cases gate
  exact projected s i _ pc vec next gf top p ne sep

private theorem charge_outside {i x y} (inc : Incoming x i)
    (bypass : y = classify ((save x).set 3 ((save x).m.mem current)))
    (p : Nat) (ne : p ≠ token i + 40) : y.m.mem p = (save x).m.mem p := by
  have act := (save_correct inc).active
  rw [bypass,act]
  generalize save x = a
  have job : (a.set 3 (token i)).r 3 = token i := rfl
  have mem : (a.set 3 (token i)).m.mem = a.m.mem := rfl
  generalize a.set 3 (token i) = v at job mem ⊢
  simp only [classify,set_mem,charge,job]
  split
  · simp only [XSt.setM,X86.upd,ite_eq_right ne,mem]
  · rw [mem]

private theorem rec_yield_step {b i u gf s x y z retire}
    (gate : BootIDT.invoke b 128 true s i
      (BootTSS.setStack (BootTSS.planned b i) u) gf = some x)
    (inc : Incoming x i) (live : decision x i = true)
    (handled : handler ServiceResume.silent retire x = some y)
    (bypass : y = classify ((save x).set 3 ((save x).m.mem current)))
    (path : XSteps Dispatch.program 0 (issue service y) 24 z 22)
    {p : Nat} (c : Rec p) : (reload service z).m.mem p = s.m.mem p := by
  obtain ⟨w,hw,ready,_⟩ := to_call inc ServiceResume.silent retire
  rw [handled] at hw; cases hw
  rw [live] at ready
  obtain ⟨_,rest⟩ := ServiceResume.published ready path
  have r := rec_range c
  have k : 8*result = 1052976 := rfl
  have st : stack i = if i then 1142600 else 1101640 := by cases i <;> rfl
  have fr : frame i = if i then 1142608 else 1101648 := by cases i <;> rfl
  have sl : 8*slot i = if i then 1126400 else 1085440 := by cases i <;> rfl
  have tk : token i = if i then 0x113000 else 0x109000 := by cases i <;> rfl
  have cur : current = 1052968 := rfl
  have sep : p < frame i ∨ frame i + 168 < p := by
    rw [fr]; cases i <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  rw [rest _ (by rw [st]; cases i <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega)
      (by rw [sl]; cases i <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega) (by omega),
    charge_outside inc bypass p (by rw [tk]; cases i <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega),
    save_outside inc p sep]
  exact gate_outside gate p (by omega) sep

/-- The yield roundtrip leaves every table cell at its cold image value. -/
theorem rec_roundtrip_cells {b : ByteArray} {scratch gf retire u x y z v x' y' z' w}
    (h : ServiceResume.Roundtrip b scratch gf retire u x y z v x' y' z' w)
    {p : Nat} (c : Rec p) : (reload service z').m.mem p = BootCacheWalk.byteImageMem b p :=
  (rec_yield_step h.invokeB h.entryB h.liveB h.handlerB h.bypassB h.pathB c).trans
    (rec_yield_step h.invokeA h.entryA h.liveA h.handlerA h.bypassA h.pathA c)

end Yield
theorem rec_of (t : Bool) : Rec (token t + 8) := by cases t <;> simp [Rec]

/-- The job record word of either tenant in the cold image is its `jobCR3`. -/
theorem record_image (b : ByteArray) (t : Bool) :
    BootCacheWalk.byteImageMem b (token t + 8) =
      Sys.KBootPages.jobCR3 b (if t then .b else .a) := by
  cases t <;> rfl

/-- Loaded run: both job record words of the retired pilot memory are the image's `jobCR3`. -/
theorem run_record (ok : ServiceCapstone.check b = some uart) {p : Pair b B lsr}
    {scratch : Sys.X86Trap.St} {gf : Nat → Nat} {retire : BootInterrupt.Hook}
    (h : ServiceLoaded.Result p uart scratch gf retire) (t : Bool) :
    p.d.out.m.mem (token t + 8) = Sys.KBootPages.jobCR3 b (if t then .b else .a) := by
  obtain ⟨u,x,y,z,v,x',y',z',w,_,rt,_,mem,_⟩ := h.entries
  rw [rec_pair_cells ok p (rec_of t), mem, rec_roundtrip_cells rt (rec_of t), record_image]

section Build
open ServicePilotFrame

/-- `build` writes only `0x107000 + 8j` (`j < count`) and the frame at `0x10cf50..0x10cff8`. -/
theorem build_frame (x : XSt) (q : Request) (small : q.count ≤ 256) (a : Nat)
    (away : a < 0x107000 ∨ (0x107800 ≤ a ∧ a < 0x10cf50) ∨ 0x10d000 ≤ a) :
    (build x q).m.mem a = x.m.mem a := by
  have st : BootPair.token false + 16384 - 22*8 = 0x10cf50 := by decide
  have pa : Placement.dataPA .a = 0x107000 := by decide
  simp only [build, X86.upd]
  have n (k : Nat) (hk : k ≤ 168) : a ≠ 0x10cf50 + k := by omega
  show (if a = 0x10cf50 + 168 then _ else if a = 0x10cf50 + 160 then _ else
    if a = 0x10cf50 + 152 then _ else if a = 0x10cf50 + 144 then _ else
    if a = 0x10cf50 + 136 then _ else if a = 0x10cf50 + 96 then _ else
    if a = 0x10cf50 + 88 then _ else if a = 0x10cf50 + 80 then _ else
    if a = 0x10cf50 + 72 then _ else
    (if 0x10cf50 ≤ a ∧ (a-0x10cf50) % 8 = 0 ∧ (a-0x10cf50)/8 < 22 then _ else
    (if 0x107000 ≤ a ∧ (a-0x107000) % 8 = 0 ∧ (a-0x107000)/8 < q.count then _ else x.m.mem a))) = _
  rw [ite_eq_right (n 168 (by decide)), ite_eq_right (n 160 (by decide)), ite_eq_right (n 152 (by decide)),
    ite_eq_right (n 144 (by decide)), ite_eq_right (n 136 (by decide)), ite_eq_right (n 96 (by decide)),
    ite_eq_right (n 88 (by decide)), ite_eq_right (n 80 (by decide)), ite_eq_right (n 72 (by decide))]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem build_record (x : XSt) (q : Request) (small : q.count ≤ 256) (t : Bool) :
    (build x q).m.mem (token t + 8) = x.m.mem (token t + 8) :=
  build_frame x q small _ (by cases t <;> decide)

theorem build_tables {b' : ByteArray} (x : XSt) (q : Request) (small : q.count ≤ 256)
    (h : ByteTables b' x.m.mem) : ByteTables b' (build x q).m.mem :=
  ServicePilotTableRun.transport h fun a c => build_frame x q small a (by
    have := ServicePilotTableRun.cell_range c; omega)

end Build

section Path
open X86 Sys.KBootPages BootCacheLive BootCacheWalk ServicePilotTlb ServicePilotFrame
  ServicePilotIretLink

/-- `ServicePilotIretLink.pilot_path` on the loaded pilot frame, no premises
beyond the image checks, the run and the request size. -/
theorem loaded_pilot_path (ok : ServiceCapstone.check b = some uart)
    (cert : PairedImage.accept b = true) (enter : ServicePilotEnter.check b)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    (q : Request) (small : q.count ≤ 256) :
    let k := ServicePilotReadyDerive.supervisor b (build p.d.out q).m.mem .a
    ∃ s, supervisorPath b (build p.d.out q).m.mem k =
        some (s, ⟨entry q, 0x23, 0x202, 0x205000, 0x1b⟩) ∧
      s = ServicePilotReadyDerive.entered (loaded b k) 1 ∧ Ready b .a s :=
  pilot_path cert enter p.d.out q
    ((build_record _ q small false).trans (run_record ok run false))
    (build_tables _ q small (ServicePilotTableRun.loaded_tables ok run))

/-- `ServicePilotIretLink.path_ready` on the loaded pilot frame for any
supervisor state over Ready tables: `record` and the IRET slots discharged. -/
theorem loaded_path_ready (ok : ServiceCapstone.check b = some uart)
    (cert : PairedImage.accept b = true) (enter : ServicePilotEnter.check b)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    (q : Request) (small : q.count ≤ 256) (k : MSt) (tables : Tables b k.mem)
    (g : BootCache.NoGlobalUser k) :
    ∃ s u, supervisorPath b (build p.d.out q).m.mem k = some (s, u) ∧ Ready b .a s ∧
      s.cr3 = jobCR3 b .a ∧ s.cpl = 3 ∧ s.mem = k.mem :=
  path_ready cert enter _ k (ServicePilotFrame.word q)
    ((build_record _ q small false).trans (run_record ok run false))
    (fun i _ hi => slots p.d.out q i hi) (by simp [ServicePilotFrame.word]) tables g

/-- Only tenant A is reachable from the checked site: on the loaded pilot the
path's CR3 is `jobCR3 b .a`, distinct from `jobCR3 b .b`, because the publish
immediate is `token false` (`sites`). -/
theorem only_a (ok : ServiceCapstone.check b = some uart)
    (cert : PairedImage.accept b = true) (enter : ServicePilotEnter.check b)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    (q : Request) (small : q.count ≤ 256) (k : MSt) {s : MSt} {u : User}
    (h : supervisorPath b (build p.d.out q).m.mem k = some (s, u)) :
    s.cr3 = jobCR3 b .a ∧ s.cr3 ≠ jobCR3 b .b ∧ s.reg 0 = token false := by
  have e := (path_raw cert enter _ k (ServicePilotFrame.word q)
    ((build_record _ q small false).trans (run_record ok run false))
    (fun i _ hi => slots p.d.out q i hi) (by simp [ServicePilotFrame.word])).symm.trans h
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
  have c := kboot cert
  have ca : jobCR3 b .a = 259*4096 := by
    have := c; simp only [Sys.KBootPages.accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at this
    exact this.2 .a (by simp)
  have cb : jobCR3 b .b = 269*4096 := by
    have := c; simp only [Sys.KBootPages.accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at this
    exact this.2 .b (by simp)
  have cr : (ServicePilotReadyDerive.entered (loaded b k) 1).cr3 = jobCR3 b .a := by
    show (loaded b k).reg 1 % 2^63 = _
    simp only [loaded, upd, ite_true]
    exact Nat.mod_eq_of_lt (jobCR3_small c .a)
  refine ⟨cr, by rw [cr, ca, cb]; decide, ?_⟩
  show (loaded b k).reg 0 = _
  simp [loaded, upd]

end Path

end FormLang.Architecture.ServicePilotRecordLink
