import FormLang.Architecture.ServiceResidentIssueTurns

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Bank)
open Sys.KResident hiding Bytes
open BootByteWalk (Bytes)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KReady.Progress (Call Round Rounds)
open Sys.KReady.Progress (Drain drain_play maskFlag)
open Controller (Live intake load Measured receipts Terminal)

variable {ram : Bytes} {h : Header} {s u : State} {b : Batch} {r : Round}
  {x y origin : XSt} {f : Controller.Inputs} {xs : List XSt} {a k : Nat}

theorem Turn.after (a : Turn ram f h origin s x b r y xs a k) :
    Scheduler.Table y (Sys.Kernel.rec (play s b).after.cursor) 0 ∧ (play s b).after.cursor < 16 ∧
    Measured x (play s b).entries y k := by
  obtain ⟨_,_,_,_,eq,le⟩ := drain_play (b := b) a.cursor a.drain
  have table := a.path.table
  rw [eq] at table
  exact ⟨table,le,a.path.billed.pre (load a.valid a.cursor a.before a.table).2.2⟩

theorem turn (ok : Batch.Valid h s b) (hi : s.cursor < 16)
    (l : Live ram h.nonce s.count (bank s.accounts) [] x)
    (tab : Scheduler.Table x (Sys.Kernel.rec s.cursor) 0) (small : counter x ≤ s.count)
    (dr : Drain 16 64 s.cursor (maskFlag b.mask) r.hits r.last) (f : Controller.Inputs)
    (keep : Kept origin x) : ∃ y xs a k, Turn ram f h origin s x b r y xs a k := by
  obtain ⟨rows,active,same⟩ := load ok hi l tab
  have order := (drain_play (b := b) hi dr).2.2.1
  obtain ⟨y,xs,a,k,path⟩ := sweep (play_history s b) ok.room rows (same ▸ small) active dr.1 dr.2
    order f (keep.intake ok hi l)
  exact ⟨y,xs,a,k,ok,hi,l,tab,dr,path⟩

/-- Resume from the idle selector returned by the preceding sweep. Only later
turns load packets; the STOP marker neither calls a guest nor changes RAM. -/
theorem drain {input output bs es rs stop} (d : Dialogue h s input output bs es u)
    (hi : s.cursor < 16) (l : Live ram h.nonce s.count (bank s.accounts) [] x)
    (tab : Scheduler.Table x (Sys.Kernel.rec s.cursor) 0) (small : counter x ≤ s.count)
    (sched : Rounds (Sys.Kernel.rec s.cursor) (bs.map Batch.mask) rs stop) (f : Controller.Inputs)
    (keep : Kept origin x) : ∃ z xs a k, Drained ram f h origin s x bs rs es u z xs a k := by
  induction d generalizing x rs with
  | stop =>
    cases sched
    have path := Trace.stop (f := f) (h := h) (s := _) (origin := origin) l tab
    rw [(Publish.markers l.seq).2] at path
    exact ⟨_,[],0,0,path,l,tab,keep,Measured.nil rfl,small,l.terminal⟩
  | @turn s b _ _ bs es u ok _ ih =>
    cases sched with
    | @cons ptr m ms r rs stop _ frag no tail =>
      have dr : Drain 16 64 s.cursor (maskFlag b.mask) r.hits r.last := ⟨frag,no⟩
      obtain ⟨y,xs,a,j,t⟩ := turn ok hi l tab small dr f keep
      obtain ⟨table,cursor,meter⟩ := t.after
      rw [(drain_play (b := b) hi dr).2.2.2.2.1] at tail
      obtain ⟨z,ys,c,k,next⟩ := ih cursor t.path.live table t.path.count tail t.path.kept
      refine ⟨z,xs++ys,a+c,j+k,?_,next.live,next.table,next.kept,meter.append next.measure,
        next.count,next.terminal⟩
      simpa only [Traffic.rounds,Traffic.turn,receipts,List.append_assoc] using Trace.turn t next.steps

#print axioms Turn.after
#print axioms turn
#print axioms drain

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
