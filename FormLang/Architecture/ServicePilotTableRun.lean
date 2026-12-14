import FormLang.Architecture.ServicePilotTableBridge
import FormLang.Architecture.ServiceReuseChain
import FormLang.Architecture.ServiceYieldRAM

/-! Table frame for the paired pilot run, discharging the `ByteTables`
premise of `ServicePilotTableBridge`.

Every step of `ServiceRun.Pair` fixes the byte-layout table cells
(`Cell`, pages 259..262 and 269..272): the user run and INT 129 delivery
(`guest_cells`), the reset wrapper (`reset_cells`), terminal dispatch and
reload (`dispatch_cells`), and the RAM inheritance from A to B (`pair_cells`).
The voluntary-yield roundtrip of `ServiceLoaded` fixes them at the cold image
value (`roundtrip_cells`) and warm `ServiceReuseChain` links also preserve
them (`chain_tables`). Hence `loaded_tables` gives `ByteTables b p.d.out.m.mem`
for the loaded pilot, and `load_word`/`load_byte` drop the table premise.

The equalities are exact (stronger than `Same`). The modeled run has no
hardware A/D writes, so none appear. -/
namespace FormLang.Architecture.ServicePilotTableRun
open Backend.X64 Guest BootPair ServiceRun ServiceCertificate ServiceHandoff ServiceReuse
open ServiceRetirement
open ServicePilotTableBridge (ByteTables)
open BootCallSite (reload service)

/-- A byte-layout table cell of either tenant. -/
def Cell (a : Nat) : Prop :=
  ∃ t l j, l < 4 ∧ j < 512 ∧ a = (Sys.KBootPages.root t + l)*4096 + 8*j

theorem cell_range {a : Nat} (h : Cell a) :
    (0x103000 ≤ a ∧ a < 0x107000) ∨ (0x10d000 ≤ a ∧ a < 0x111000) := by
  obtain ⟨t, l, j, hl, hj, rfl⟩ := h
  cases t <;> simp only [Sys.KBootPages.root] <;> omega

theorem cell_of {t : Sys.KBootPages.Tenant} {l j : Nat} (hl : l < 4) (hj : j < 512) :
    Cell ((Sys.KBootPages.root t + l)*4096 + 8*j) := ⟨t, l, j, hl, hj, rfl⟩

/-- Transport along any memory map fixing every table cell. -/
theorem transport {b : ByteArray} {m m' : Nat → Nat} (h : ByteTables b m)
    (eq : ∀ a, Cell a → m' a = m a) : ByteTables b m' := by
  intro t l hl j hj
  rw [eq _ (cell_of hl hj)]; exact h t l hl j hj

variable {b : Image} {uart : Receipt.Bytes} {B : Nat} {lsr : Nat → Nat}

/-- User run, publication and INT 129 delivery fix table cells. -/
theorem guest_cells (ok : ServiceCapstone.check b = some uart) {i : Bool} {irq : XSt}
    (e : ExitAt b i irq) {a : Nat} (c : Cell a) : irq.m.mem a = e.x.m.mem a := by
  obtain ⟨valid, shim, _⟩ := ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1
  have cert := (gate valid).1
  have r := cell_range c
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
  have f : 0x107000 ≤ BootInterrupt.frame i + 120 ∧
      (BootInterrupt.frame i + 120 + 48 < 0x10d000 ∨ 0x111000 ≤ BootInterrupt.frame i + 120) := by
    cases i <;> decide
  have cur : BootInterrupt.current = 1052968 := rfl
  have ne (k : Nat) (hk : k ≤ 48) : a ≠ BootInterrupt.frame i + 120 + k := by omega
  have n0 : a ≠ BootInterrupt.frame i + 120 := by omega
  simp only [BootInterrupt.install, ite_eq_right (show a ≠ BootInterrupt.current by omega),
    ite_eq_right n0, ite_eq_right (ne 8 (by decide)), ite_eq_right (ne 16 (by decide)),
    ite_eq_right (ne 24 (by decide)), ite_eq_right (ne 32 (by decide)),
    ite_eq_right (ne 40 (by decide)), ite_eq_right (ne 48 (by decide))]



theorem reset_cells {i : Bool} (l : Lane b i B lsr) {a : Nat} (c : Cell a) :
    l.y.m.mem a = l.irq.m.mem a := by
  have r := cell_range c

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
theorem dispatch_cells {i : Bool}
    (l : Lane b i B lsr) {a : Nat} (c : Cell a) : l.out.m.mem a = l.y.m.mem a := by
  have r := cell_range c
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
theorem lane_cells (ok : ServiceCapstone.check b = some uart) {i : Bool}
    (l : Lane b i B lsr) {a : Nat} (c : Cell a) : l.out.m.mem a = l.guest.x.m.mem a :=
  (dispatch_cells l c).trans ((reset_cells l c).trans (guest_cells ok l.guest c))

/-- The whole pair, including the RAM inheritance from A to B. -/
theorem pair_cells (ok : ServiceCapstone.check b = some uart) (p : Pair b B lsr)
    {a : Nat} (c : Cell a) : p.d.out.m.mem a = p.a.guest.x.m.mem a := by
  have eq : p.d.guest.x.m.mem = p.a.out.m.mem := by rw [p.inherited]; rfl
  rw [lane_cells ok p.d c, eq, lane_cells ok p.a c]

theorem pair_tables (ok : ServiceCapstone.check b = some uart) (p : Pair b B lsr)
    {b' : ByteArray} (h : ByteTables b' p.a.guest.x.m.mem) : ByteTables b' p.d.out.m.mem :=
  transport h (fun _ c => pair_cells ok p c)

/-- Cold-image start: tables of the retired pilot memory match the image. -/
theorem image_tables (ok : ServiceCapstone.check b = some uart) (p : Pair b B lsr)
    (init : p.a.guest.x.m.mem = BootCacheWalk.byteImageMem b) : ByteTables b p.d.out.m.mem :=
  pair_tables ok p (by rw [init]; exact ServicePilotTableBridge.byteTables_image b)

/-- `construct` with the table conclusion. -/
theorem construct (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    (gf : Nat → Nat) (w : BootSerialReturn.Within B lsr) : ∃ p : Pair b B lsr,
    p.a.guest.x.m.mem = BootCacheWalk.byteImageMem b ∧ p.a.guest.gf = gf ∧
    p.d.guest.gf = gf ∧ ByteTables b p.d.out.m.mem := by
  have cert := (gate (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1).1
  have ready : ServiceEntry.Ready b (BootCacheWalk.byteImageMem b) :=
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, (PairedImage.initialization cert (fun _ => 0)).1 true⟩
  obtain ⟨p, init, fa, fd, _⟩ := inheritRAM ready ok exit gf w
  have m : p.a.guest.x.m.mem = BootCacheWalk.byteImageMem b := by rw [init]; rfl
  exact ⟨p, m, fa, fd, image_tables ok p m⟩

/-! Voluntary-yield roundtrip before the pilot pair. Copies of the private
frame lemmas of `ServiceYieldRAM`, restricted to memory. -/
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

private theorem yield_step {b i u gf s x y z retire}
    (gate : BootIDT.invoke b 128 true s i
      (BootTSS.setStack (BootTSS.planned b i) u) gf = some x)
    (inc : Incoming x i) (live : decision x i = true)
    (handled : handler ServiceResume.silent retire x = some y)
    (bypass : y = classify ((save x).set 3 ((save x).m.mem current)))
    (path : XSteps Dispatch.program 0 (issue service y) 24 z 22)
    {p : Nat} (c : Cell p) : (reload service z).m.mem p = s.m.mem p := by
  obtain ⟨w,hw,ready,_⟩ := to_call inc ServiceResume.silent retire
  rw [handled] at hw; cases hw
  rw [live] at ready
  obtain ⟨_,rest⟩ := ServiceResume.published ready path
  have r := cell_range c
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
theorem roundtrip_cells {b : ByteArray} {scratch gf retire u x y z v x' y' z' w}
    (h : ServiceResume.Roundtrip b scratch gf retire u x y z v x' y' z' w)
    {p : Nat} (c : Cell p) : (reload service z').m.mem p = BootCacheWalk.byteImageMem b p :=
  (yield_step h.invokeB h.entryB h.liveB h.handlerB h.bypassB h.pathB c).trans
    (yield_step h.invokeA h.entryA h.liveA h.handlerA h.bypassA h.pathA c)

end Yield

/-- Loaded execution: the pair entered after the yield roundtrip. -/
theorem loaded_tables (ok : ServiceCapstone.check b = some uart) {p : Pair b B lsr}
    {scratch : Sys.X86Trap.St} {gf : Nat → Nat} {retire : BootInterrupt.Hook}
    (h : ServiceLoaded.Result p uart scratch gf retire) : ByteTables b p.d.out.m.mem := by
  obtain ⟨u,x,y,z,v,x',y',z',w,_,rt,_,mem,_⟩ := h.entries
  exact pair_tables ok p (transport (ServicePilotTableBridge.byteTables_image b)
    (fun _ c => by rw [mem]; exact roundtrip_cells rt c))

open ServiceReuseChain in
/-- Ingress refill never writes a table cell. -/
theorem refill_cells (x : XSt) (r : Batch) {a : Nat} (c : Cell a) :
    refill x r a = x.m.mem a := by
  have rg := cell_range c
  apply ServiceReuseChain.frame
  intro i
  have tk : token i = if i then 0x113000 else 0x109000 := by cases i <;> rfl
  have sl : 8*slot i = if i then 1126400 else 1085440 := by cases i <;> rfl
  refine ⟨?_, fun hw => ?_, ?_⟩
  · intro f; unfold Field at f; rw [tk] at f
    cases i <;> simp only [↓reduceIte, Bool.false_eq_true] at f <;> omega
  · have d := (within_data (r.input i).len hw).1
    unfold Sys.KBootPages.privateByte at d
    cases i <;> simp only [jobId, Sys.KBootQuota.job, ↓reduceIte, Bool.false_eq_true,
      Sys.KBootPages.root] at d <;> omega
  · rw [sl]; cases i <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

open ServiceReuseChain in
/-- Every warm link preserves the byte-layout tables. -/
theorem chain_tables {b' : ByteArray} : ∀ {x : XSt} {rs : List Batch} {z : XSt},
    Chain x rs z → ByteTables b' x.m.mem → ByteTables b' z.m.mem
  | _, [], _, h, t => by cases h; exact t
  | x, r :: rs, z, ⟨p, init, _, _, _, _, post, tail⟩, t => by
    have start : ByteTables b' p.a.guest.x.m.mem := by
      rw [init]; exact transport t (fun _ c => refill_cells x r c)
    exact chain_tables tail (pair_tables r.ok p start)

section Load
open X86 X86.Ni Sys.KBootPages BootCacheLive BootCacheWalk ServicePilotTlb
  ServicePilotTlbReuse ServicePilotTlbProject ServicePilotTableBridge

/-- `load_word` on the bridged reused memory of the loaded pilot, no table premise. -/
theorem load_word (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    {q : Sys.KService.Request} (small : q.code.length ≤ 256) (i : Bool)
    {t : Tenant} {s : MSt} (h : Ready b t s)
    (rs : Nat) (ops : List (Nat × Nat)) (rd ra : Nat) {pa : Nat} :
    let r := bridge s (reuse p.d.out i q).m.mem t (fun a => (reuse p.d.out i q).m.mem (cell a))
    r.reg rs = jobCR3 b (peer t) →
    (afterSwitch r rs ops).reg ra < KBASE →
    (xlate (afterSwitch r rs ops) ((afterSwitch r rs ops).reg ra) false).1 = some pa →
    ¬ privateByte t pa ∧
    (Shared pa ∨ (privateByte (peer t) pa ∧
      (step (.ld rd ra) (afterSwitch r rs ops)).1.reg rd = ServiceReuse.expected i q pa)) :=
  ServicePilotTableBridge.load_word ok exit p small i h (loaded_tables ok run) rs ops rd ra

/-- `load_byte` on the bridged reused memory of the loaded pilot, no table premise. -/
theorem load_byte (ok : ServiceCapstone.check b = some uart)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    {q : Sys.KService.Request} (small : q.code.length ≤ 256) (i : Bool)
    {t : Tenant} {s : MSt} (h : Ready b t s)
    (rs : Nat) (ops : List (Nat × Nat)) (rd ra : Nat) {pa : Nat} :
    let r := bridge s (reuse p.d.out i q).m.mem t (Scrub.Low.byte (reuse p.d.out i q))
    r.reg rs = jobCR3 b (peer t) →
    (afterSwitch r rs ops).reg ra < KBASE →
    (xlate (afterSwitch r rs ops) ((afterSwitch r rs ops).reg ra) false).1 = some pa →
    ¬ privateByte t pa ∧
    (Shared pa ∨ (privateByte (peer t) pa ∧
      (step (.ld rd ra) (afterSwitch r rs ops)).1.reg rd =
        Isa.getB (ServiceReuse.expected i q pa) (pa%8) 1)) :=
  ServicePilotTableBridge.load_byte run.post small i h (loaded_tables ok run) rs ops rd ra

end Load

end FormLang.Architecture.ServicePilotTableRun
