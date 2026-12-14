import FormLang.Architecture.ServiceRun

/-! Observations and instruction counts on the *same* two terminal lanes.
No timing, preemption, physical delivery, or cycle bound is inferred. -/
namespace FormLang.Architecture.ServiceRun
open Backend.X64 BootPair BootCallSite BootWrapped BootSerialAccess BootSerialReturn
open ServiceCertificate ServiceDispatch

variable {b : Image} {uart : Receipt.Bytes} {B : Nat} {lsr : Nat → Nat}

theorem Lane.cost {i} (l : Lane b i B lsr) (ok : ServiceCapstone.check b = some uart) :
    l.k = 7 + Dispatch.ticks (l.out.r 0) + 6 := by
  have cert := (gate (ServicePolicy.admission_iff.mp (ServiceCapstone.accepted ok).1).1).1
  have h := ServiceDispatch.ready l.incoming l.ready l.effect
  obtain ⟨c,dc,_,_,z,run,stop,_⟩ := BootCallSite.execute cert h
  rw [(BootCallSite.linked cert).1] at dc; cases dc
  have eq := (ret_det stop l.branch.run run).2
  have args := (issued h).1
  have reg : (issue service (stage l.y)).r 6 = slot (!i) := args.2.1
  rw [eq,reg,(issued h).2.2.2.1,Lane.out,l.branch.selected,X86.upd,
    ite_eq_right (show 8*slot (!i) ≠ stack i by cases i <;> decide)]
  rfl

/-- Two shims, guest paths including RET, serial rows, reset wrappers and
terminal dispatch wrappers. Not an instruction count for the entire boot. -/
def Pair.counted (p : Pair b B lsr) :=
  24 + (p.a.guest.n + p.d.guest.n + 2) + (p.a.m + p.d.m) + 22566 + (p.a.k + p.d.k)

structure Outcome (p : Pair b B lsr) (uart : Receipt.Bytes) : Prop where
  fetchA : Fetch b false p.a.guest.z p.a.guest.user
  fetchB : Fetch b true p.d.guest.z p.d.guest.user
  scanA : ServiceLifecycle.route p.a.y.m.mem (p.a.y.r 3) = some false
  scanB : ServiceLifecycle.route p.d.y.m.mem (p.d.y.r 3) = some true
  next : nextPC service p.a.z = service.resumePC
  selected : p.a.out.r 0 = token true
  stop : p.d.out.r 0 = 0
  done : nextPC service p.d.z = service.donePC
  dead : ∀ i, p.d.out.m.mem (8*slot i) = 0
  cleared : ∀ t a, Sys.KBootPages.privateByte t a → Scrub.Low.byte p.d.out a = 0
  dispatchA : p.a.k = 22
  dispatchB : p.d.k = 21
  reply : (Receipt.program b).map (fun program => BootFaultPolicy.run program
    [BootTraceSample.sample p.a.irq outer.ra, BootTraceSample.sample p.d.irq outer.ra]) =
      some (uart,.halt 16)
  size : uart.length = 119
  release : released b 33 uart = some (answer b .a,some 255)
  exclusive : ∀ s bytes, released b s bytes ≠ none → s = 33 ∧ bytes = uart

theorem outcome (ok : ServiceCapstone.check b = some uart) (exit : Guest.Exit.check b)
    (p : Pair b B lsr) : Outcome p uart := by
  obtain ⟨a,d⟩ := p.fetch ok
  obtain ⟨next,sel,_⟩ := successor ok p.a p.initial
  obtain ⟨stop,done,dead⟩ := terminal ok p
  obtain ⟨reply,release⟩ := transcript ok exit p
  obtain ⟨_,size,_,unique,_⟩ := ServiceCapstone.proof ok
  refine ⟨a,d,p.a.scan ok,p.d.scan ok,next,sel,stop,done,dead,cleared ok exit p,?_,?_,
    reply,size,release,unique⟩
  · rw [p.a.cost ok,sel]; rfl
  · rw [p.d.cost ok,stop]; rfl

theorem bounded (ok : ServiceCapstone.check b = some uart) (exit : Guest.Exit.check b)
    (gf : Nat → Nat) (w : Within B lsr) :
    ∃ p : Pair b B lsr, Outcome p uart ∧ p.a.guest.gf = gf ∧ p.d.guest.gf = gf ∧
      p.counted ≤ 95*((job b .a).code.length + (job b .b).code.length) + 22785 + 2*rowBound B := by
  obtain ⟨p,a,d,cost⟩ := construct ok exit gf w
  have post := outcome ok exit p
  refine ⟨p,post,a,d,?_⟩
  rw [Pair.counted,post.dispatchA,post.dispatchB]
  have first := p.a.bound
  have second := p.d.bound
  omega

end FormLang.Architecture.ServiceRun
