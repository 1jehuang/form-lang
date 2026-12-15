import FormLang.Architecture.ServiceResidentDelivery
import FormLang.Architecture.ServiceResidentRingMapping

/-! Complete one 16-owner batch without resetting the machine between calls.
Sweep is indexed by the chronological port operations at publication, the
pre-RET scheduler count, and the separate service count. It records the
actual controller states, not just the list of returned owners. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Controller
open Backend.X64 Sys.KService Sys.KServiceSession Sys.KResident
open Sys.KReady.Progress (Call Round Fragment Drain maskFlag)
open Sys.Kernel (CUR)
open ServicePilotRecurring (counter)
open ServiceResidentCalls (work)

variable {ram : BootByteWalk.Bytes} {f : Inputs} {nonce n p m endN j k : Nat}
  {s t : Bank} {x y z : XSt} {e : Entry} {es ds : List Entry}
  {c last : Call} {cs : List Call} {ops : List Traffic.Op}

/-- The bytes computed at the physical publication cut, including the ACK
which must be observed before taking the next mask branch. -/
def published (y : XSt) (e : Entry) : List Traffic.Op :=
  let w := publish y e.frame.owner
  Traffic.send (Publish.record w e.frame.owner e.response) ++
    Traffic.receive (Publish.ack w e.frame.owner)

private theorem publication (d : Delivery ram f nonce n s t (es.map Entry.frame) x e y k) :
    published y e = Traffic.send (e.bytes nonce) ++ Traffic.receive (e.ack nonce) := by
  simp only [published,publish,d.output.reply,d.output.ticket]

inductive Sweep (ram : BootByteWalk.Bytes) (f : Inputs) (nonce : Nat) (last : Call) :
    XSt → List Call → List Entry → XSt → List Traffic.Op → Nat → Nat → Prop where
  | stop {x y : XSt} {m : Nat} : Scheduler.Mapped (Scheduler.spill .idle x) → Scheduler.Miss x y m last →
      Sweep ram f nonce last x [] [] y (Traffic.send (Publish.nextBytes y))
        (22+16*last.probes) 0
  | step {x u v z : XSt} {m : Nat} {c : Call} {cs : List Call} {e : Entry} {es : List Entry}
      {n : Nat} {s t : Bank} {ops : List Traffic.Op} {a b k : Nat} :
      Scheduler.Mapped (Scheduler.spill .probe x) → Scheduler.Pick x u m c →
      c.owner = e.frame.owner → Delivery ram f nonce n s t (es.map Entry.frame) u e v k →
      Sweep ram f nonce last (complete v e.frame.owner) cs es z ops a b →
      Sweep ram f nonce last x (c::cs) (e::es) z (published v e ++ ops) (22+16*c.probes+a) (k+b)

theorem Live.mapped (l : Live ram nonce n s (es.map Entry.frame) x) (site : Scheduler.Site) :
    Scheduler.Mapped (Scheduler.spill site x) := by
  apply Scheduler.mapped
  cases site with
  | probe => exact l.ready.source
  | idle =>
    apply ServicePilotFrameMachine.Source.transport l.ready.source
    · intro a h
      have := ServicePilotTableRun.cell_range h
      exact ite_eq_right (show a ≠ 0x11af98 by omega)
    · simp only [Scheduler.spill,XSt.setM,X86.upd,
        ite_eq_right (by decide : BootPair.token false + 8 ≠ 0x11af98)]

/-- The terminal idle call is included even if the last selected owner is
the cursor at the beginning of the batch. -/
def receipts (nonce endN : Nat) (es : List Entry) :=
  Traffic.exchange nonce es ++ Traffic.advance endN

structure Swept (ram : BootByteWalk.Bytes) (f : Inputs) (nonce : Nat)
    (x : XSt) (cs : List Call) (last : Call) (es : List Entry)
    (endN : Nat) (t : Bank) (z : XSt) (k : Nat) : Prop where
  steps : Sweep ram f nonce last x cs es z (receipts nonce endN es)
    (Scheduler.cost (cs ++ [last])) k
  live : Live ram nonce endN t [] z
  table : Scheduler.Table z (last.output.mem CUR) 0
  billed : Measured x es z k
  count : counter z ≤ endN

private theorem sweep_end (l : Live ram nonce n s [] x) (cnt : counter x ≤ n)
    (active : Scheduler.Active x p m) (a : Sys.KReady.Progress.Invocation 16 64 p (maskFlag m) last)
    (no : last.output.regs 20 = 0) (f : Inputs) : ∃ z k, Swept ram f nonce x [] last [] n s z k := by
  obtain ⟨y,miss⟩ := Scheduler.miss active l.sp a no
  have done := l.transport miss.call.frame
  have same := miss.call.frame.count
  have path := Sweep.stop (ram := ram) (f := f) (nonce := nonce) (l.mapped (es := []) .idle) miss
  have next : Traffic.send (Publish.nextBytes y) = receipts nonce n [] := by
    rw [(Publish.markers done.seq).1]; rfl
  rw [next] at path
  refine ⟨y,0,?_,done,miss.after,Measured.nil same,by rw [same]; exact cnt⟩
  simpa only [List.nil_append,Scheduler.cost_cons,show Scheduler.cost [] = 0 from rfl,Nat.add_zero]
    using path

private theorem sweep_step {u : XSt} {a : Bank}
    (l : Live ram nonce n s ((e::es).map Entry.frame) x)
    (cnt : counter x ≤ n) (pick : Scheduler.Pick x u m c) (eq : c.owner = e.frame.owner)
    (d : Delivery ram f nonce n s a (es.map Entry.frame) u e y j)
    (tail : Swept ram f nonce (complete y e.frame.owner) cs last es endN t z k) :
    Swept ram f nonce x (c::cs) last (e::es) endN t z (j+k) := by
  have h := Sweep.step (l.mapped .probe) pick eq d tail.steps
  rw [publication d] at h
  have meter := (d.measure (by rw [pick.frame.count]; exact cnt)).pre pick.frame.count
  refine ⟨?_,tail.live,tail.table,meter.append tail.billed,tail.count⟩
  rw [List.cons_append,Scheduler.cost_cons]
  simpa only [receipts,Traffic.exchange,List.flatMap_cons,List.append_assoc] using h

private theorem more (cnt : counter x ≤ n) (billed : Measured x [e] z k) : counter z ≤ n+1 := by
  have bound : ([e].filterMap work).length ≤ 1 := List.length_filterMap_le _ _
  rw [billed.count]; omega

/-- Every completed abstract drain can run against the current machine,
not just a canonical one. The induction follows the *actual* first choice
and reestablishes the invariant on the remaining rows and changed mask. -/
theorem sweep (hist : History n s es endN t) (room : endN < 2^64)
    (l : Live ram nonce n s (es.map Entry.frame) x) (cnt : counter x ≤ n)
    (active : Scheduler.Active x p m) (frag : Fragment 16 64 p (maskFlag m) cs last)
    (no : last.output.regs 20 = 0) (eq : es.map (fun a => a.frame.owner) = cs.map Call.owner)
    (f : Inputs) : ∃ z k, Swept ram f nonce x cs last es endN t z k := by
  induction hist generalizing x p m cs with
  | nil =>
    cases cs with
    | cons => contradiction
    | nil => cases frag with | stop a => exact sweep_end l cnt active a no f
  | @cons n s packet r a es endN t st hist ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      cases frag with
      | step inv yes rest =>
        let e := Entry.mk packet (n+1) r (a packet.owner)
        obtain ⟨owner,order⟩ := List.cons.inj eq
        obtain ⟨u,pick⟩ := Scheduler.pick active l.sp inv yes
        have memory := l.transport pick.frame
        have fit : e.number < 2^64 := by
          change n+1 < 2^64; have := hist.numbers.1; omega
        obtain ⟨y,j,d⟩ := deliver (e := e) (fs := es.map Entry.frame) memory
          (pick.index.trans owner.symm) st rfl fit rfl f
        have idx : c.owner = e.frame.owner := owner.symm
        have gp := pick.after
        rw [idx] at gp
        obtain ⟨live,next⟩ := d.next gp pick.mask
        have bound := more (n := n) (by rw [pick.frame.count]; exact cnt)
          (d.measure (by rw [pick.frame.count]; exact cnt))
        rw [idx,← Scheduler.unmark_flags active.small] at rest
        obtain ⟨z,k,tail⟩ := ih room live bound next rest order
        exact ⟨z,j+k,sweep_step l cnt pick idx d tail⟩

#print axioms sweep
end FormLang.Architecture.ServiceResidentWitnessElf.Controller
