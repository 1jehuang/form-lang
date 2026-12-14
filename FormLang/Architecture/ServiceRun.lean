import FormLang.Architecture.ServiceEntry
import FormLang.Architecture.ServiceDispatch
import FormLang.Architecture.ServiceSerial
import FormLang.Architecture.ServiceLifecycle

/-! Paired uninterrupted post-yield service. Each serial return feeds the
actual reset wrapper, then terminal dispatch. The second guest receives the
whole RAM after the first branch reload. Quota activity between reset and
staging is projected away. This is not a boot or instruction-fetch model. -/
namespace FormLang.Architecture.ServiceRun
open Backend.X64 Guest BootPair BootInterrupt BootSerialReturn BootSerialAccess
open ServiceCertificate ServiceHandoff ServiceRetirement ServiceExitGate ServiceDispatch
open Sys.KBootPages (privateByte)
open BootCallSite (reload service nextPC)

/-- The interrupt saves the actual register file and slot-addressed stack.
Only CF, ZF and DF are represented in XSt. Unmodeled flags use a fixed
representative, with IF set. The gate transform remains a parameter. -/
def snapshot (z : XSt) : Sys.X86Trap.St :=
  let v := Exit.publish (exec1 .ret z)
  { gpr := v.r, rsp := v.r RSP / 8, rip := 0x200044, cs := 0x23, ss := 0x1b,
    rflags := 0x202 + v.cf.toNat + 64*v.zf.toNat + 1024*v.df.toNat,
    mem := fun i => v.m.mem (8*i), rsp0 := 0, gs := 0, kgs := 0, lstar := 0, fmask := 0 }

structure Lane (b : Image) (i : Bool) (B : Nat) (lsr : Nat → Nat) where
  irq : XSt
  guest : ExitAt b i irq
  captured : guest.user = snapshot guest.z
  incoming : Incoming irq i
  vector : irq.m.mem (irq.r RSP) = 129
  metadata : BootTraceSample.Metadata irq i b
  route : Receipt.route (BootTraceSample.sample irq outer.ra) Receipt.branches = .valid
  t : S
  m : Nat
  serial : BootSerialReturn.Run lsr (code b) (start irq (irq.m.mem (token i + 24))) t m
  bound : m ≤ rowBound B
  pc : t.pc = outer.ra
  ports : Uart t
  ready : BootExitToReset.Ready i irq (BootExitToReset.setup (classify t.x))
  y : XSt
  reset : XSteps Scrub.reset 0 (BootExitToReset.setup (classify t.x)) 28 y 11283
  effect : Scrub.Low.Result (BootTSS.tenant i) (BootExitToReset.setup (classify t.x)) y
  z : XSt
  k : Nat
  branch : Branch i y z k

variable {b : Image} {i : Bool} {uart : Receipt.Bytes} {B : Nat} {lsr : Nat → Nat}

theorem lane (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    {x y z n} (init : Call.Start b (jobId i) x)
    (shim : Shim.Run (Shim.region b) 0x200002 x 0x200050 y 12)
    (path : XSteps Invoke.program 0 y Low.Wrapper.exitPC z n)
    (ctx : ContextAt b i (supervisor (BootExitContext.kernel b i) (Exit.publish (exec1 .ret z))))
    (gf : Nat → Nat) (w : Within B lsr) :
    ∃ l : Lane b i B lsr, l.guest.x = x ∧ l.guest.n = n ∧ l.guest.gf = gf := by
  obtain ⟨irq,e,t,m,initial,last,cost,_,user,flags,inc,vec,md,route,serial,bound,pc,ports,_,rd,call⟩ :=
    ServiceSerial.complete ok exit init shim path ctx (snapshot z) rfl gf w
  obtain ⟨v,run,_,eff⟩ := Scrub.Low.wrapped call
  have cert := (gate (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1).1
  obtain ⟨d,k,br⟩ := ServiceDispatch.execute cert (ServiceDispatch.ready inc rd eff)
  exact ⟨⟨irq,e,user.trans (congrArg snapshot last.symm),inc,vec,md,route,t,m,serial,bound,pc,ports,rd,v,run,eff,d,k,br⟩,initial,cost,flags⟩

def Lane.out (l : Lane b i B lsr) := reload service l.z

theorem Lane.record (l : Lane b i B lsr) (j : Bool) (d : Nat) (hd : d ≤ 40) :
    l.y.m.mem (token j+d) = l.irq.m.mem (token j+d) :=
  (ServiceDispatch.record l.effect j d hd).trans (l.ready.record j d (by omega))

theorem Lane.bytes (l : Lane b i B lsr) (t a) (ha : privateByte t a) :
    Scrub.Low.byte l.out a = Scrub.Low.byte l.y a := by
  have hc : privateByte t (cell a) := by unfold cell privateByte at *; omega
  unfold Scrub.Low.byte Lane.out
  rw [l.branch.payload t _ hc]

theorem successor (ok : ServiceCapstone.check b = some uart) (l : Lane b false B lsr)
    (init : ServiceEntry.Ready b l.guest.x.m.mem) :
    nextPC service l.z = service.resumePC ∧ l.out.r 0 = token true ∧
    BootSecondEntry.Ready b l.out.m.mem := by
  have live : l.y.m.mem (8*slot true) = token true :=
    (l.record true 0 (by decide)).trans (BootScheduleFrame.still_live ok l.guest init.live)
  have sel : l.y.m.mem (8*slot (!false)) = token true := live
  have pc := l.branch.pc
  rw [sel,ite_eq_right (by decide)] at pc
  refine ⟨pc,l.branch.selected.trans sel,(BootSecondEntry.afterA_ready ok l.guest ⟨init.data true,init.record true⟩).transport ?_ ?_⟩
  · intro j hj
    let p := Placement.dataPA .b + 8*j
    have hp : privateByte .b p := by simp [p,Placement.dataPA,privateByte,Sys.KBootPages.root]; omega
    have frame := l.effect.frame p (.inr (by change 0x10cf38 ≤ 0x111000 + 8*j; omega))
      (by intro k hk; change 0x111000 + 8*j ≠ 8*(0x20e00+k); omega)
    exact (l.branch.payload _ _ hp).trans (frame.trans (l.ready.payload _ _ hp).1)
  · intro d hd
    exact (l.branch.metadata _ hd).trans (l.record _ _ (by simp at hd; omega))

/-- B cannot resurrect A by editing its old slot, including during INT 129. -/
theorem keeps_dead (ok : ServiceCapstone.check b = some uart) (l : Lane b true B lsr) :
    l.irq.m.mem (8*slot false) = l.guest.x.m.mem (8*slot false) := by
  obtain ⟨valid,shim,_⟩ := ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1
  have cert := (gate valid).1
  let e := l.guest
  let s := supervisor e.kernel (Exit.publish (exec1 .ret e.z))
  let u := BootTSS.setStack (BootTSS.planned b true) e.user
  have hit := BootIDT.delivers cert .exit s true u e.gf
  rw [BootGate.run_correct cert (show u.cs = 0x23 from e.cs)
    (BootTSS.stack cert (BootTSS.selected cert true) e.user).1] at hit
  have eq := Option.some.inj (e.entered.symm.trans hit)
  have keep := BootSecondEntry.outside_writes valid shim e.start e.shim e.path (8*slot false)
    (.inl (by decide)) (by decide) (by decide) (by decide)
  exact Eq.trans (b := s.m.mem (8*slot false)) (by rw [eq]; rfl) keep

theorem Lane.scan (l : Lane b i B lsr) (ok : ServiceCapstone.check b = some uart) :
    ServiceLifecycle.route l.y.m.mem (l.y.r 3) = some i := by
  have cert := (gate (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1).2
  have ptr := (l.ready.record i 24 (by decide)).trans (BootTraceSample.metadata_eq cert l.metadata).1
  exact (ServiceLifecycle.routed (i := i) l.effect l.ready.df l.ready.job
    (ptr.trans (by cases i <;> rfl))).2

structure Pair (b : Image) (B : Nat) (lsr : Nat → Nat) where
  a : Lane b false B lsr
  d : Lane b true B (fun n => lsr (a.t.reads + n))
  initial : ServiceEntry.Ready b a.guest.x.m.mem
  root : a.guest.x.m.cr3 = (BootExitContext.user b false).m.cr3
  inherited : d.guest.x = BootSecondEntry.user b a.out.m.mem

def firstUser (b : Image) (m : Nat → Nat) : XSt :=
  let x := BootExitContext.user b false
  {x with m := {x.m with mem := m}}

private theorem with_mem (x : XSt) (m : Nat → Nat) :
    ({x with m := {x.m with mem := m}} : XSt).m.cr3 = x.m.cr3 := rfl

private theorem root_first (b : Image) (m : Nat → Nat) :
    (firstUser b m).m.cr3 = (BootExitContext.user b false).m.cr3 := with_mem _ _

/-- No keep sequence, IRQ history, selected token, receipt or final state is supplied. -/
theorem inheritRAM {m : Nat → Nat} (ready : ServiceEntry.Ready b m) (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    (gf : Nat → Nat)
    (w : Within B lsr) : ∃ p : Pair b B lsr,
    p.a.guest.x = firstUser b m ∧ p.a.guest.gf = gf ∧ p.d.guest.gf = gf ∧
    p.a.guest.n + p.d.guest.n + 2 ≤ 95*((job b .a).code.length + (job b .b).code.length) + 152 := by
  have start : Call.Start b (jobId false) (firstUser b m) :=
    BootSecondEntry.rebase (BootExitContext.start b false) (ready.data false)
  obtain ⟨_,_,_,shim,path,cost,ctx⟩ := BootSecondEntry.from_start ok exit start (ready.record false)
  obtain ⟨a,init,ca,fa⟩ := lane ok exit start shim path ctx gf w
  have loaded : ServiceEntry.Ready b a.guest.x.m.mem := by rw [init]; exact ready
  have next := (successor ok a loaded).2.2
  obtain ⟨_,_,_,shim',path',cost',ctx'⟩ := BootSecondEntry.complete ok exit next
  have shifted : Within B (fun n => lsr (a.t.reads + n)) := by
    intro n
    simpa only [Nat.add_assoc] using w (a.t.reads + n)
  obtain ⟨d,ram,cd,fd⟩ := lane ok exit (BootSecondEntry.start next) shim' path' ctx' gf shifted
  refine ⟨⟨a,d,loaded,by rw [init]; exact root_first b m,ram⟩,init,fa,fd,?_⟩
  rw [← ca] at cost
  rw [← cd] at cost'
  change a.guest.n + 1 ≤ 95*(job b .a).code.length + 76 at cost
  change d.guest.n + 1 ≤ 95*(job b .b).code.length + 76 at cost'
  change a.guest.n + d.guest.n + 2 ≤ _
  omega

/-- No keep sequence, IRQ history, selected token, receipt or final state is supplied. -/
theorem construct (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    (gf : Nat → Nat)
    (w : Within B lsr) : ∃ p : Pair b B lsr,
    p.a.guest.gf = gf ∧ p.d.guest.gf = gf ∧
    p.a.guest.n + p.d.guest.n + 2 ≤ 95*((job b .a).code.length + (job b .b).code.length) + 152 := by
  have cert := (gate (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1).1
  have ready : ServiceEntry.Ready b (BootCacheWalk.byteImageMem b) :=
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, (PairedImage.initialization cert (fun _ => 0)).1 true⟩
  obtain ⟨p,_,rest⟩ := inheritRAM ready ok exit gf w
  exact ⟨p,rest⟩

theorem terminal (ok : ServiceCapstone.check b = some uart) (p : Pair b B lsr) :
    p.d.out.r 0 = 0 ∧ nextPC service p.d.z = service.donePC ∧
    ∀ i, p.d.out.m.mem (8*slot i) = 0 := by
  have dead : p.d.y.m.mem (8*slot (!true)) = 0 := by
    have eq : p.d.guest.x.m.mem = p.a.out.m.mem := by rw [p.inherited]; rfl
    exact (p.d.record false 0 (by decide)).trans ((keeps_dead ok p.d).trans
      ((congrFun eq _).trans p.a.branch.dead))
  refine ⟨p.d.branch.selected.trans dead,?_,?_⟩
  · rw [p.d.branch.pc,dead,ite_eq_left rfl]
  · intro i; cases i
    · exact p.d.branch.peer.trans dead
    · exact p.d.branch.dead

theorem cleared (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    (p : Pair b B lsr) : ∀ t a, privateByte t a → Scrub.Low.byte p.d.out a = 0 := by
  intro t a ha
  rw [p.d.bytes _ _ ha]
  cases t with
  | b => exact (Scrub.Low.bytes p.d.effect).1 a ha
  | a =>
    rw [(Scrub.Low.bytes p.d.effect).2 a ha,(p.d.ready.payload _ _ ha).2]
    have hc : privateByte .a (cell a) := by unfold cell privateByte at *; omega
    have eq : p.d.guest.x.m.mem = p.a.out.m.mem := by rw [p.inherited]; rfl
    have same : Scrub.Low.byte p.d.irq a = Scrub.Low.byte p.a.out a := by
      unfold Scrub.Low.byte
      rw [ServiceContinuity.peer_preserved ok exit p.d.guest _ hc,eq]
    rw [same,p.a.bytes _ _ ha]
    exact (Scrub.Low.bytes p.a.effect).1 a ha

/-- The receipt interpreter reads the two actual interrupt samples. This does
not identify its output bytes with the port-event log of the serial model. -/
theorem transcript (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    (p : Pair b B lsr) :
    (Receipt.program b).map (fun program => BootFaultPolicy.run program
      [BootTraceSample.sample p.a.irq outer.ra, BootTraceSample.sample p.d.irq outer.ra]) =
      some (uart,.halt 16) ∧ released b 33 uart = some (answer b .a,some 255) := by
  obtain ⟨valid,_,eq⟩ := ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1
  refine ⟨?_,(ServiceCapstone.proof ok).2.2.1⟩
  rw [(p.a.guest.effect ok exit).2 outer.ra,(p.d.guest.effect ok exit).2 outer.ra,eq]
  exact (BootFaultPolicy.checked_transcript_iff (gate valid).2 _ _ _).mpr (ServiceContinuity.rows _ _)

/-- Walk every byte of the RX ELF user segment with the CR3 at this guest's
RET. Fetch coherence with the image is still a machine-model assumption. -/
structure Fetch (b : Image) (i : Bool) (e : XSt) (u : Sys.X86Trap.St) : Prop where
  ret : RetAccess.Certified b (jobId i) e
  segment : ∀ v, 0x200000 ≤ v → v < 0x200000 + 0x1c2 → ∀ k p,
    Sys.KBootPages.Walk b (e.m.cr3 / 4096) k v p ↔ k ≠ .write ∧ p = v
  ip : u.rip = 0x200039 + Exit.tail.length
  sp : 8*u.rsp = (exec1 .ret e).r RSP
  regs : u.gpr = (Exit.publish (exec1 .ret e)).r

theorem Lane.fetch (l : Lane b i B lsr) (ok : ServiceCapstone.check b = some uart)
    (root : l.guest.x.m.cr3 = (BootExitContext.user b i).m.cr3) :
    Fetch b i l.guest.z l.guest.user := by
  have cert := (gate (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1).1
  have pages := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cert).1).1
  have cr : l.guest.x.m.cr3 = Sys.KBootPages.jobCR3 b (jobId i) := by
    simp only [Sys.KBootPages.accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at pages
    exact root.trans (pages.2 (jobId i) (by cases i <;> simp [jobId,Sys.KBootQuota.job])).symm
  have r := l.guest.ret ok cr
  rw [l.captured]
  refine ⟨r,?_,rfl,?_,rfl⟩
  · intro v lo hi k p
    rw [r.cr3]
    exact RetAccess.text_walk pages _ _ lo (by omega) p
  · change 8*((exec1 .ret l.guest.z).r RSP / 8) = _
    rw [r.popped]

private theorem second_cr3 (b : Image) (m : Nat → Nat) :
    (BootSecondEntry.user b m).m.cr3 = (BootExitContext.user b true).m.cr3 := with_mem (BootExitContext.user b true) m

theorem Pair.fetch (p : Pair b B lsr) (ok : ServiceCapstone.check b = some uart) :
    Fetch b false p.a.guest.z p.a.guest.user ∧ Fetch b true p.d.guest.z p.d.guest.user :=
  ⟨p.a.fetch ok p.root,p.d.fetch ok (by rw [p.inherited]; exact second_cr3 _ _)⟩

end FormLang.Architecture.ServiceRun
