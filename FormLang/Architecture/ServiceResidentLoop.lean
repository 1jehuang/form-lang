import FormLang.Architecture.ServiceResidentSweep
import FormLang.Architecture.ServiceResidentTerminal

/-! Consecutive turns of the resident service. Only the header load and
the GP installer create the initial state. The final idle scheduler output
of each batch is the input to the next intake, with its actual cursor and
remaining ledger. The serial schedule includes all echoed tickets. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Controller
open Backend.X64 Sys.KResident
open Sys.KReady.Progress (Round Rounds Drain maskFlag drain_play)
open Sys.Kernel (rec CUR)
open ServicePilotRecurring (counter)

variable {ram : BootByteWalk.Bytes} {f : Inputs} {h : Header} {s u : State}
  {x y z : XSt} {b : Batch} {bs : List Batch} {es : List Entry}
  {r : Round} {rs : List Round} {ops : List Traffic.Op}
  {input output : Bytes} {stop j k : Nat}

/-- Inputs for one turn remain loaded while physical calls and publications
are interleaved in cursor order. The permission to start the next turn is
obtained from the final NEXT and empty flag table. -/
structure TurnRun (ram : BootByteWalk.Bytes) (f : Inputs) (h : Header)
    (s : State) (x : XSt) (b : Batch) (r : Round) (y : XSt) (k : Nat) : Prop where
  valid : Batch.Valid h s b
  cursor : s.cursor < 16
  before : Live ram h.nonce s.count (bank s.accounts) [] x
  table : Scheduler.Table x (rec s.cursor) 0
  drain : Drain 16 64 s.cursor (maskFlag b.mask) r.hits r.last
  path : Swept ram f h.nonce (intake x b) r.hits r.last (play s b).entries
    (play s b).after.count (bank (play s b).after.accounts) y k

theorem TurnRun.after (a : TurnRun ram f h s x b r y k) :
    Scheduler.Table y (Sys.Kernel.rec (play s b).after.cursor) 0 ∧ (play s b).after.cursor < 16 ∧
    Measured x (play s b).entries y k := by
  obtain ⟨_,_,_,_,eq,le⟩ := drain_play (b := b) a.cursor a.drain
  have table := a.path.table
  rw [eq] at table
  exact ⟨table,le,a.path.billed.pre (load a.valid a.cursor a.before a.table).2.2⟩

theorem turn (ok : Batch.Valid h s b) (hi : s.cursor < 16)
    (l : Live ram h.nonce s.count (bank s.accounts) [] x)
    (tab : Scheduler.Table x (rec s.cursor) 0) (small : counter x ≤ s.count)
    (dr : Drain 16 64 s.cursor (maskFlag b.mask) r.hits r.last) (f : Inputs) :
    ∃ y k, TurnRun ram f h s x b r y k := by
  obtain ⟨rows,active,same⟩ := load ok hi l tab
  have room : (play s b).after.count < 2^64 := ok.room
  have order := (drain_play (b := b) hi dr).2.2.1
  obtain ⟨y,k,path⟩ := sweep (play_history s b) room rows (same ▸ small) active dr.1 dr.2 order f
  exact ⟨y,k,ok,hi,l,tab,dr,path⟩

/-- Stop reads the two zero bytes and serializes the physical counter. No
extra scheduler call or job occurs on this marker. -/
inductive Loop (ram : BootByteWalk.Bytes) (f : Inputs) (h : Header) :
    State → XSt → List Batch → List Round → List Entry → XSt → List Traffic.Op → Nat → Nat → Prop where
  | stop {s : State} {x : XSt} : Live ram h.nonce s.count (bank s.accounts) [] x →
      Scheduler.Table x (Sys.Kernel.rec s.cursor) 0 →
      Loop ram f h s x [] [] [] x (.idle 0 :: .rx 0 :: Traffic.send (Publish.doneBytes x)) 0 0
  | turn {s : State} {x y z : XSt} {b : Batch} {bs : List Batch} {es : List Entry}
      {r : Round} {rs : List Round} {ops : List Traffic.Op} {a j k : Nat} :
      TurnRun ram f h s x b r y j → Loop ram f h (play s b).after y bs rs es z ops a k →
      Loop ram f h s x (b::bs) (r::rs) ((play s b).entries ++ es) z
        (Traffic.intake b ++ receipts h.nonce (play s b).after.count (play s b).entries ++ ops)
        (Scheduler.cost r.calls + a) (j+k)

structure Drained (ram : BootByteWalk.Bytes) (f : Inputs) (h : Header) (s : State) (x : XSt)
    (bs : List Batch) (rs : List Round) (es : List Entry) (u : State) (z : XSt) (k : Nat) : Prop where
  steps : Loop ram f h s x bs rs es z (Traffic.rounds h s bs)
    (Scheduler.cost (rs.flatMap Round.calls)) k
  live : Live ram h.nonce u.count (bank u.accounts) [] z
  table : Scheduler.Table z (rec u.cursor) 0
  measure : Measured x es z k
  count : counter z ≤ u.count
  terminal : Terminal z

theorem loop (d : Dialogue h s input output bs es u) (hi : s.cursor < 16)
    (l : Live ram h.nonce s.count (bank s.accounts) [] x)
    (tab : Scheduler.Table x (rec s.cursor) 0) (small : counter x ≤ s.count)
    (sched : Rounds (rec s.cursor) (bs.map Batch.mask) rs stop) (f : Inputs) :
    ∃ z k, Drained ram f h s x bs rs es u z k := by
  induction d generalizing x rs with
  | stop =>
    cases sched
    have path := Loop.stop (f := f) (h := h) (s := _) l tab
    rw [(Publish.markers l.seq).2] at path
    exact ⟨_,0,path,l,tab,Measured.nil rfl,small,l.terminal⟩
  | @turn s b _ _ bs es u ok _ ih =>
    cases sched with
    | @cons ptr m ms r rs stop _ frag no tail =>
      have drain : Drain 16 64 s.cursor (maskFlag b.mask) r.hits r.last := ⟨frag,no⟩
      obtain ⟨y,j,a⟩ := turn ok hi l tab small drain f
      obtain ⟨table,cursor,meter⟩ := a.after
      rw [(drain_play (b := b) hi drain).2.2.2.2.1] at tail
      obtain ⟨z,k,next⟩ := ih cursor a.path.live table a.path.count tail
      refine ⟨z,j+k,?_,next.live,next.table,meter.append next.measure,next.count,next.terminal⟩
      rw [List.flatMap_cons,Scheduler.cost_append]
      simpa only [Traffic.rounds,Traffic.turn,receipts,List.append_assoc] using Loop.turn a next.steps

#print axioms loop
end FormLang.Architecture.ServiceResidentWitnessElf.Controller