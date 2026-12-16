import FormLang.Architecture.ServiceResidentDone

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)
open ServiceResidentIdle
open Sys.X86Trap (St frameMem upd canonical)

private theorem parked_overlay {s : S} (p : Mask.Parked s) (m : Bytes) :
    Mask.Parked (overlay m s) := by
  have caller : (Mask.trap (overlay m s)).mem (Mask.trap (overlay m s)).rsp = 0x11e484 := by
    change fill m s.base.m.mem (8*(s.sp/8)) = _
    rw [fill, ite_eq_left (Or.inl (show Safe (8*(s.sp/8)) by rw [p.sp]; decide))]
    exact p.caller
  refine ⟨p.pc,p.sp,p.pos,⟨p.mode.pc,p.mode.kernel,p.mode.masked,?_,.inr caller,
    p.mode.aligned,p.mode.low,p.mode.high⟩,caller⟩
  change fill m s.base.m.mem 0x109000 = 0
  rw [fill, ite_eq_left (Or.inl (show Safe 0x109000 by decide))]
  exact p.mode.dead

private theorem unavailable {s : S} (p : Mask.Parked s) {f : Mask.Supply}
    (h : ¬Mask.Offered f (s.reads-1)) : Mask.wakeAt f s = none := by
  have b := Mask.blocked (st := fun _ => 0) (d := fun _ => 0) p h
  rwa [Mask.advance, ite_eq_left p.pc] at b

private def armed (s : S) :=
  gate ⟨0x102200,0x10063d,0x8e00,0x100125,some 0x10060d⟩ (Mask.trap s)

private def saved (s : S) :=
  frameMem (halted (armed s)) (frame (halted (armed s)))

private def resumed (s : S) (mem : Prime.Mem) : S :=
  {s with
    base := {s.base with m := {s.base.m with mem}},
    pc := 0x11e484, sp := 8*(s.sp/8+1), ax := 0x10, dx := 0x8e00, di := 0x102210}

private def savedMem (s : S) : Prime.Mem := fun a =>
  if a % 8 = 0 then saved s (a/8) else s.base.m.mem a

private theorem saved_eq (s : S) (m : Bytes) (j : Nat) (h : Safe (8*j)) :
    saved (overlay m s) j = saved s j := by
  have eq : (Mask.trap (overlay m s)).mem j = (Mask.trap s).mem j :=
    ite_eq_left (Or.inl h)
  simp only [saved, frameMem, halted, armed, gate, BootGate.push, upd, eq]
  rfl

private def lowAL (s : St) := upd s.gpr 0 (256*(s.gpr 0/256) + 0x20)

private theorem tickResult {b : ByteArray} (l : ServiceResidentIdle.Linked b) (s : St)
    (pc : canonical s.rip) : handler b (deliver 0x10063d s) =
      some ([(0x20,0x20)],{s with gpr := lowAL s, mem := frameMem s (frame s)}) := by
  unfold handler
  rw [l.tick]
  change (Sys.X86Trap.term .iretq {deliver 0x10063d s with gpr := lowAL s}).bind
    (fun k => some ([(0x20,0x20)],k)) = _
  simp [Sys.X86Trap.term,deliver,Sys.X86Trap.cpl,Sys.X86Trap.KCS,frameMem,pc]

private theorem cycleResult {s v : S} {b : ByteArray} {i k : St} {first : Option St}
    (pc : v.pc = 0x11e484) (sp : v.sp = 8*(s.sp/8+1))
    (intr : first = some i) (tick : handler b i = some ([(0x20,0x20)], k))
    (mem : k.mem = saved s)
    (run : (do
      let j ← first
      let (ports,r) ← handler b j
      guard (ports == [(0x20,0x20)])
      return Mask.restore s (gate ⟨0x102200,0x100223,0x8e00,0x100125,none⟩ (cli r))) = some v) :
    v = resumed s (savedMem s) := by
  simp only [intr, tick, Option.bind_eq_bind, Option.bind] at run
  have e : Mask.restore s (gate ⟨0x102200,0x100223,0x8e00,0x100125,none⟩ (cli k)) = v :=
    Option.some.inj run
  subst v
  unfold resumed savedMem
  rw [← pc, ← sp, ← mem]
  rfl

-- Keep the image abstract while normalizing the two gates and IRQ return.
private theorem result {s v : S} {b : ByteArray} {d : Hardware.DeviceBoundary.Irq}
    (w : Wake b d (Mask.trap s)) (pc : v.pc = 0x11e484) (sp : v.sp = 8*(s.sp/8+1))
    (run : (do
      let a := gate (site b 0) (Mask.trap s)
      let i ← interrupt b d (halted a)
      let (ports,k) ← handler b i
      guard (ports == [(0x20,0x20)])
      return Mask.restore s (gate (site b 23) (cli k))) = some v) :
    v = resumed s (savedMem s) := by
  have links := w.gates.links
  have intr : interrupt b d (halted (armed s)) =
      some (deliver 0x10063d (halted (armed s))) := by
    rw [interrupt, ite_eq_left (by
      simp [halted,Sys.X86Trap.cpl,ServicePilotTimerDeliver.ifSet,armed,gate,
        BootGate.push,Mask.trap,Sys.X86Trap.KCS]), w.vector, Option.bind_some, w.gates.idleTimer]
    rfl
  simp only [links.arm, links.disarm] at run
  change (do
    let i ← interrupt b d (halted (armed s))
    let (ports,k) ← handler b i
    guard (ports == [(0x20,0x20)])
    return Mask.restore s (gate ⟨0x102200,0x100223,0x8e00,0x100125,none⟩ (cli k))) = _ at run
  have canon : canonical (halted (armed s)).rip := by
    have loc : (armed s).rip = 0x10060d := by simp [armed,gate,BootGate.push,upd]
    simp only [halted,loc]
    decide
  exact cycleResult pc sp intr (tickResult links _ canon) rfl run

private theorem resolved {s : S} (p : Mask.Parked s) {f : Mask.Supply}
    (h : Mask.Offered f (s.reads-1)) :
    Mask.wakeAt f s = some (resumed s (savedMem s)) ∧
    Mask.Keeps s.base (resumed s (savedMem s)).base := by
  obtain ⟨y,r,run⟩ := Mask.wake p.mode h
  suffices e : Mask.restore s y = resumed s (savedMem s) by
    rw [← e]
    exact ⟨run,Mask.restore_keep p.sp r⟩
  obtain ⟨d,offer,en,pending⟩ := h
  have ports := (ServiceResidentImage.parts resident_image).2.2.1
  simp only [ServiceResidentImage.startup, Bool.and_eq_true] at ports
  have w := ServiceResidentIdle.wake Traffic.resident_idle resident_checks.idt ports.1.2
    p.mode en pending
  simp only [Mask.wakeAt, offer, Option.bind] at run
  have pc : (Mask.restore s y).pc = 0x11e484 := r.pc.trans p.caller
  have sp : (Mask.restore s y).sp = 8*(s.sp/8+1) := congrArg (8*·) r.stack
  exact result w pc sp run

private theorem unsafe_away {a : Nat} (h : ¬Safe a) : Mask.Away a := by
  apply Classical.byContradiction
  intro bad
  apply h
  unfold Mask.Away at bad
  constructor
  · unfold ServiceResidentDma.reserved; omega
  · intro t
    cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega

/-- Exterior RAM installation commutes with a parked wake, including a blocked IRQ. -/
theorem wake_install {s : S} (p : Mask.Parked s) (m : Bytes) (f : Mask.Supply) :
    Mask.wakeAt f (overlay m s) = (Mask.wakeAt f s).map (overlay m) := by
  have q := parked_overlay p m
  by_cases h : Mask.Offered f (s.reads-1)
  · obtain ⟨run,_⟩ := resolved p h
    obtain ⟨run',keep⟩ := resolved q (f := f) h
    rw [run,run',Option.map_some]
    apply congrArg some
    change resumed s (savedMem (overlay m s)) = resumed s (fill m (savedMem s))
    apply congrArg (resumed s)
    funext a
    by_cases al : a % 8 = 0
    · by_cases safe : Safe a
      · rw [fill, ite_eq_left (Or.inl safe), savedMem, savedMem, ite_eq_left al, ite_eq_left al]
        exact saved_eq s m _ (by rwa [show 8*(a/8) = a by omega])
      · have eq : savedMem (overlay m s) a = fill m s.base.m.mem a := keep a (unsafe_away safe)
        rw [eq]
        simp only [fill, safe, al, ne_eq, not_true_eq_false, or_self, ite_false]
    · rw [savedMem, ite_eq_right al, fill, ite_eq_left (Or.inr al), savedMem, ite_eq_right al]
      exact ite_eq_left (Or.inr al)
  · rw [unavailable p h, unavailable q (f := f) h]
    rfl

#print axioms wake_install

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
