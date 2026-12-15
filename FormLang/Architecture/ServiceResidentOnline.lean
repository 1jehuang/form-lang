import FormLang.Architecture.ServiceResident
import FormLang.Sys.KResidentOffer

/-!
# Input-driven resident execution, before DONE

Construct a single boot and a stable boundary after each NEXT. The next
batch need not be known when reaching that boundary. Every finite extension
threads its actual post-RAM, register file, cursor, account table and input
position forward. Neither the stop marker nor the wipe has executed there.
Successful controller accesses, ordinary return plans and faithful ticket
echoes are projections, not physical delivery or timing claims.
-/
namespace FormLang.Architecture.ServiceResident
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open Controller (Inputs Live TurnRun Drained start)
open Sys.KReady.Progress (Round Rounds Drain seed_drain maskFlag drain_play)
open Sys.Kernel renaming rec → address
open ServicePilotRecurring (counter)

variable {ram : BootByteWalk.Bytes} {f : Inputs} {x y z w : XSt} {h : Header}
  {es ds : List Entry} {bs more : List Batch} {rs tail : List Round}
  {r : Round} {b : Batch} {s u v : State} {i o a d : Bytes} {k j : Nat}

/-- There is no constructor for reloading the image between turns. Input
and output refer only to the completed turns, excluding header and stop. -/
inductive Online (ram : BootByteWalk.Bytes) (x : XSt) (f : Inputs) (h : Header) :
    Bytes → Bytes → List Batch → List Round → List Entry → State → XSt → Nat → Prop where
  | start (armed : Startup.Armed ram x) (valid : Header.Valid h) :
      Online ram x f h [] [] [] [] [] h.start (Controller.start x h) 0
  | next {i o : Bytes} {bs : List Batch} {rs : List Round} {es : List Entry} {u : State}
      {y : XSt} {k : Nat} {b : Batch} {r : Round} {z : XSt} {j : Nat} : Online ram x f h i o bs rs es u y k →
      TurnRun ram f h u y b r z j →
      Online ram x f h (i ++ (b.bytes ++ (play u b).acks h.nonce))
        (o ++ (play u b).bytes h.nonce) (bs ++ [b]) (rs ++ [r])
        (es ++ (play u b).entries) (play u b).after z (k+j)

namespace Online

theorem state (p : Online ram x f h i o bs rs es u y k) :
    Startup.Armed ram x ∧ Header.Valid h ∧ Live ram h.nonce u.count (bank u.accounts) [] y ∧
    Scheduler.Table y (address u.cursor) 0 ∧ u.cursor < 16 ∧ counter y ≤ u.count := by
  induction p with
  | start armed valid =>
    obtain ⟨live,table,zero⟩ := Controller.boot valid armed
    exact ⟨armed,valid,live,table,by change 15 < 16; decide,Nat.le_of_eq zero⟩
  | next _ step ih =>
    exact ⟨ih.1,ih.2.1,step.path.live,step.after.1,step.after.2.1,step.path.count⟩

theorem predict (p : Online ram x f h i o bs rs es u y k) :
    Stream.replay? h h.start none (bs.map Batch.bytes) = some ⟨i,o,es,u⟩ := by
  induction p with
  | start => rfl
  | next _ step ih =>
    have one := Stream.step?_turn_iff.mpr ⟨_,step.valid,rfl,rfl⟩
    rw [List.map_append,Stream.replay?_append,ih]
    simp [Stream.replay?,one,Stream.Trace.append,Stream.turnTrace,Stream.echo_turn]

/-- Actual one-turn progress. No drain, chosen owner, ACK, subsequent
arrival or successful trace is a premise. -/
theorem extend (p : Online ram x f h i o bs rs es u y k) (offer : Batch.Valid h u b) :
    ∃ r z j, TurnRun ram f h u y b r z j ∧
      Online ram x f h (i ++ (b.bytes ++ (play u b).acks h.nonce))
        (o ++ (play u b).bytes h.nonce) (bs ++ [b]) (rs ++ [r])
        (es ++ (play u b).entries) (play u b).after z (k+j) := by
  obtain ⟨_,_,live,table,hi,small⟩ := p.state
  obtain ⟨hits,last,drain,_⟩ := seed_drain hi (maskFlag b.mask)
  obtain ⟨z,j,step⟩ := Controller.turn (r := ⟨hits,last⟩) offer hi live table small drain f
  exact ⟨_,z,j,step,p.next step⟩

theorem feed (p : Online ram x f h i o bs rs es u y k) (offer : Offers h u.count more) :
    ∃ a d tail ds v z j, Online ram x f h (i ++ a) (o ++ d) (bs ++ more) (rs ++ tail)
      (es ++ ds) v z (k+j) := by
  induction more generalizing i o bs rs es u y k with
  | nil => exact ⟨[],[],[],[],u,y,0,by simpa using p⟩
  | cons b more ih =>
    obtain ⟨one,rest⟩ := Offers.cons.mp offer
    obtain ⟨r,z,j,_,next⟩ := p.extend one
    obtain ⟨a,d,tail,ds,v,w,n,done⟩ := ih next rest
    refine ⟨b.bytes ++ (play u b).acks h.nonce ++ a,(play u b).bytes h.nonce ++ d,
      r::tail,(play u b).entries ++ ds,v,w,j+n,?_⟩
    simpa only [List.append_assoc,List.singleton_append,Nat.add_assoc] using done

private theorem prepend (step : TurnRun ram f h s x b r y k)
    (line : Dialogue h (play s b).after a d more ds v)
    (tr : Rounds (address (play s b).after.cursor) (more.map Batch.mask) tail (address v.cursor))
    (run : Drained ram f h (play s b).after y more tail ds v z j) :
    Dialogue h s (b.bytes ++ (play s b).acks h.nonce ++ a) ((play s b).bytes h.nonce ++ d)
      (b::more) ((play s b).entries ++ ds) v ∧
    Rounds (address s.cursor) ((b::more).map Batch.mask) (r::tail) (address v.cursor) ∧
    Drained ram f h s x (b::more) (r::tail) ((play s b).entries ++ ds) v z (k+j) := by
  refine ⟨.turn step.valid line,.cons ⟨step.valid.nonempty,step.valid.maskFits⟩
    step.drain.1 step.drain.2 ?_,?_,run.live,run.table,step.after.2.2.append run.measure,
    run.count,run.terminal⟩
  · rwa [(drain_play (b := b) step.cursor step.drain).2.2.2.2.1]
  · rw [List.flatMap_cons,Scheduler.cost_append]
    simpa only [Traffic.rounds,Traffic.turn,Controller.receipts,List.append_assoc]
      using Controller.Loop.turn step run.steps

/-- Plug a compatible continuation into the open prefix. The suffix starts
at the exact machine reached by the prefix, not just the same accounts. -/
theorem commit (p : Online ram x f h i o bs rs es u y k)
    (line : Dialogue h u a d more ds v)
    (tr : Rounds (address u.cursor) (more.map Batch.mask) tail (address v.cursor))
    (run : Drained ram f h u y more tail ds v z j) :
    Execution ram x f (h.bytes ++ (i ++ a)) (h.ready ++ (o ++ d)) h (bs ++ more)
      (es ++ ds) v (rs ++ tail) z (k+j) := by
  induction p generalizing a d more ds tail j with
  | start armed valid =>
    simp only [List.nil_append,Nat.zero_add]
    exact assemble armed (.run valid line) tr run
  | next _ step ih =>
    obtain ⟨w,t,g⟩ := prepend step line tr run
    simpa only [List.append_assoc,List.singleton_append,Nat.add_assoc] using ih w t g

/-- Stop at this exact boundary. No new scheduling, boot, guest CALL, or
balance change occurs between the last NEXT and this DONE. -/
theorem close (p : Online ram x f h i o bs rs es u y k) :
    Execution ram x f (h.bytes ++ (i ++ [0,0])) (h.ready ++ (o ++ done u.count))
      h bs es u rs y k := by
  obtain ⟨_,_,live,table,_,small⟩ := p.state
  have path := Controller.Loop.stop (f := f) (h := h) (s := u) live table
  rw [(Publish.markers live.seq).2] at path
  have run : Drained ram f h u y [] [] [] u y 0 :=
    ⟨path,live,table,Controller.Measured.nil rfl,small,live.terminal⟩
  simpa using p.commit (.stop u) .nil run

end Online

/-- Boot before any future batch is chosen. -/
theorem listen (valid : Header.Valid h) (ram : BootByteWalk.Bytes) (initial : XSt)
    (plan : ServicePilotProbeBoot.Plan) (f : Inputs) : ∃ x, Startup.Run ram initial plan x ∧
      Online ram x f h [] [] [] [] [] h.start (start x h) 0 := by
  obtain ⟨x,boot⟩ := Startup.boot ram initial plan
  exact ⟨x,boot,.start boot.armed valid⟩

/-- Every valid workload has a native-slice realization. Stop or extend
from the very same state, with the same rounds and receipts. -/
theorem serve (valid : Header.Valid h) (offer : Offers h 0 bs) (ram : BootByteWalk.Bytes)
    (initial : XSt) (plan : ServicePilotProbeBoot.Plan) (f : Inputs) :
    ∃ x i o es u rs y k, Startup.Run ram initial plan x ∧ Online ram x f h i o bs rs es u y k ∧
      Execution ram x f (h.bytes ++ (i ++ [0,0])) (h.ready ++ (o ++ done u.count))
        h bs es u rs y k := by
  obtain ⟨x,boot,p⟩ := listen valid ram initial plan f
  obtain ⟨i,o,rs,es,u,y,k,online⟩ := p.feed (more := bs) offer
  simp only [List.nil_append,Nat.zero_add] at online
  exact ⟨x,i,o,es,u,rs,y,k,boot,online,online.close⟩

#print axioms Online.extend
#print axioms Online.predict
#print axioms Online.commit
#print axioms serve
end FormLang.Architecture.ServiceResident
