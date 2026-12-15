import FormLang.Architecture.ServiceResidentSweep
import FormLang.Architecture.ServiceResidentTraffic

/-! Split a normal sweep at a publication. The tail describes only the normal
projection. Alternative ACK inputs share the prefix through the record, not
an assumption that a failed execution runs any of the remaining calls. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Controller
open Backend.X64 Sys.KService Sys.KServiceSession Sys.KResident
open Sys.KReady.Progress (Call)
open ServicePilotRecurring (counter)
open ServiceResidentPacked (clear)

variable {ram : BootByteWalk.Bytes} {f : Inputs} {nonce n m k a b : Nat}
  {s t : Bank} {x u v z : XSt} {e : Entry} {es pre post : List Entry}
  {c last : Call} {cs : List Call} {ops : List Traffic.Op}

/-- Completed calls before the selected entry, retaining the pending rows. -/
inductive Through (ram : BootByteWalk.Bytes) (f : Inputs) (nonce : Nat) (rest : List Entry) :
    XSt → List Call → List Entry → XSt → Nat → Prop where
  | nil (x : XSt) : Through ram f nonce rest x [] [] x 0
  | cons {x u v z : XSt} {c : Call} {cs : List Call} {e : Entry} {es : List Entry}
      {m n k b : Nat} {s t : Bank} :
      Scheduler.Mapped (Scheduler.spill .probe x) → Scheduler.Pick x u m c →
      c.owner = e.frame.owner → Delivery ram f nonce n s t ((es ++ rest).map Entry.frame) u e v k →
      Through ram f nonce rest (complete v e.frame.owner) cs es z b →
      Through ram f nonce rest x (c::cs) (e::es) z (k+b)

private theorem one (p : Scheduler.Pick x u m c)
    (d : Delivery ram f nonce n s t (es.map Entry.frame) u e v k)
    (bound : counter x ≤ x.m.mem 0x11b400) :
    Measured x [e] (publish v e.frame.owner) k ∧
    Measured x [e] (complete v e.frame.owner) k ∧
    counter (complete v e.frame.owner) ≤ (complete v e.frame.owner).m.mem 0x11b400 := by
  have seq := p.frame.keep 0x11b400 (by unfold Scheduler.GP; decide) (by unfold Scheduler.Private; decide)
  have h : counter x ≤ n := by rw [← d.before.seq,seq]; exact bound
  have q := (d.measure (by rw [p.frame.count]; exact h)).pre p.frame.count
  refine ⟨⟨?_,q.ticks⟩,q,?_⟩
  · exact (Scheduler.advance_frame (publish v e.frame.owner)).count.symm.trans q.count
  · have len : ([e].filterMap ServiceResidentCalls.work).length ≤ 1 := List.length_filterMap_le _ _
    have num : (complete v e.frame.owner).m.mem 0x11b400 = n+1 := d.output.number.trans d.number
    rw [q.count,num]; omega

/-- Common transfers through the record and a possibly partial ACK. -/
def ackFront (nonce : Nat) (pre : List Entry) (e : Entry) (seen : Bytes) :=
  Traffic.exchange nonce pre ++ Traffic.send (e.bytes nonce) ++ Traffic.receive seen

/-- A wire alternative at the physical post-balance, before the scheduler
mask update. Refusal concerns the comparison target. A poll failure instead
stops the transfer trace, without assuming the comparison is reached. -/
structure AckCut (nonce : Nat) (pre : List Entry) (e : Entry) (t : Bank)
    (v : XSt) (ops : List Traffic.Op) : Prop where
  bank : Admission.Holds t (publish v e.frame.owner)
  balance : e.post = t e.frame.owner
  reply : Publish.record (publish v e.frame.owner) e.frame.owner e.response = e.bytes nonce
  ticket : Publish.ack (publish v e.frame.owner) e.frame.owner = e.ack nonce
  refused : ∀ wire more, Traffic.ackTarget nonce e wire more = 0x77c ↔
    ∀ rest, wire ≠ Publish.ack (Publish.advance (clear v e.frame.owner)) e.frame.owner ++ rest
  stopped : ∀ {status i j k seen byte left},
    Publish.ack (publish v e.frame.owner) e.frame.owner = seen ++ byte::left →
    Traffic.Walk status i (ackFront nonce pre e seen) j true (ackFront nonce pre e seen) →
    Traffic.Poll status j (.rx byte) k false →
    Traffic.Walk status i ops k false (ackFront nonce pre e seen)

private theorem at_record (d : Delivery ram f nonce n s t (post.map Entry.frame) u e v k)
    (pre : List Entry) (ops : List Traffic.Op) :
    AckCut nonce pre e t v (Traffic.exchange nonce pre ++ (Traffic.send (e.bytes nonce) ++
      Traffic.receive (e.ack nonce) ++ ops)) := by
  refine ⟨d.output.bank,d.balance,d.output.reply,d.output.ticket,d.output.ack_refused,?_⟩
  intro status i j k seen byte left splitAck front failure
  have ticket : Publish.ack (publish v e.frame.owner) e.frame.owner = e.ack nonce := d.output.ticket
  rw [ticket] at splitAck
  have stop := front.append (Traffic.Walk.stop (ops := Traffic.receive left ++ ops) failure)
  simpa only [ackFront,splitAck,Traffic.receive,
    List.map_append,List.map_cons,List.append_assoc,List.cons_append,List.append_nil] using stop

/-- Both cost indices split exactly. The counter bound is needed only for
non-wrapping metering, not to obtain the physical cut. -/
theorem Sweep.at_entry (run : Sweep ram f nonce last x cs es z ops a b)
    (cut : es = pre ++ e::post) :
    ∃ prior c later w u v m n s t j k tailOps r l,
      cs = prior ++ c::later ∧ prior.length = pre.length ∧
      Through ram f nonce (e::post) x prior pre w j ∧
      Scheduler.Mapped (Scheduler.spill .probe w) ∧ Scheduler.Pick w u m c ∧
      c.owner = e.frame.owner ∧ Delivery ram f nonce n s t (post.map Entry.frame) u e v k ∧
      Sweep ram f nonce last (complete v e.frame.owner) later post z tailOps r l ∧
      ops = Traffic.exchange nonce pre ++ (Traffic.send (e.bytes nonce) ++
        Traffic.receive (e.ack nonce) ++ tailOps) ∧
      a = Scheduler.cost prior + (22+16*c.probes+r) ∧ b = j+(k+l) ∧
      AckCut nonce pre e t v ops ∧
      (counter x ≤ x.m.mem 0x11b400 → Measured x (pre ++ [e]) (publish v e.frame.owner) (j+k)) := by
  subst es
  induction pre generalizing x cs ops a b with
  | nil =>
    cases run with
    | @step x u v _ m c cs _ _ n s t ops a b k mapped pick idx d tail =>
      have bytes : published v e = Traffic.send (e.bytes nonce) ++ Traffic.receive (e.ack nonce) := by
        simp only [published,publish,d.output.reply,d.output.ticket]
      refine ⟨[],c,cs,x,u,v,m,n,s,t,0,k,ops,a,b,rfl,rfl,.nil _,mapped,pick,idx,d,tail,congrArg (· ++ ops) bytes,
        (Nat.zero_add _).symm,(Nat.zero_add _).symm,by rw [bytes]; exact at_record d [] ops,?_⟩
      · intro h; rw [Nat.zero_add]; exact (one pick d h).1
  | cons head pre ih =>
    cases run with
    | @step x u v _ m c cs _ _ n s t ops a b k mapped pick idx d tail =>
      obtain ⟨prior,c',later,w,u',v',m',n',s',t',j,k',o,r,l,hcs,len,path,mp,p,i,d',rest,eq,ha,hb,_,meter⟩ := ih tail
      have bytes : published v head ++ ops = Traffic.exchange nonce (head::pre) ++
          (Traffic.send (e.bytes nonce) ++ Traffic.receive (e.ack nonce) ++ o) := by
        rw [eq]; simp only [Traffic.exchange,List.flatMap_cons,published,publish,d.output.reply,
          d.output.ticket,List.append_assoc]
      refine ⟨c::prior,c',later,w,u',v',m',n',s',t',k+j,k',o,r,l,by rw [hcs]; rfl,
        congrArg Nat.succ len,.cons mapped pick idx d path,mp,p,i,d',rest,bytes,?_,?_,by rw [bytes]; exact at_record d' _ _,?_⟩
      · rw [Scheduler.cost_cons,ha,← Nat.add_assoc (22+16*c.probes)]
      · rw [hb,Nat.add_assoc]
      · intro h
        obtain ⟨_,q,bound⟩ := one pick d h
        rw [Nat.add_assoc]; exact q.append (meter bound)

#print axioms Sweep.at_entry
end FormLang.Architecture.ServiceResidentWitnessElf.Controller
