import FormLang.Architecture.ServiceResidentDoneEnd
import FormLang.Architecture.ServiceResidentDoneReady
import FormLang.Architecture.ServiceResidentDoneOnly

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

open ServiceResidentWipe

variable {ram x h} {s v : S} {st d : Status} {f : Mask.Supply}
    {n j lo hi : Nat} {ok : Bool} {ops : List Traffic.Op}

/-- No external events are needed to obtain the same live-code obligation. -/
theorem prepared {cpu plan} (boot : Startup.Run ram cpu plan x)
    (a : Enroll.Started ram x st d h s) : Entry ram x h s :=
  entry boot (plain (a.clock false).actual) a.installed

/-- The true return point and cumulative TX prefix of a zero-mask response. -/
structure Reply (x : XSt) (st d : Status) (f : Mask.Supply) (s : S)
    (n j : Nat) (ok : Bool) (ops : List Traffic.Op) (t : S) : Prop extends End x st d f s n t ok where
  zeroMask : Mask.pair d s = 0
  cursor : t.reads = j
  rx : t.rx = s.rx+2
  sent : t.sent = s.sent ++ ops.map Traffic.Op.byte
  complete : ok = true → ops = Traffic.send (done 0)
  short : ok = false → ops.length < 12

theorem Entry.reply (a : Entry ram x h s) (c : Mask.Clock st d f s n v)
    (sel : Mask.Selected d s v) (stop : Mask.pair d s = 0)
    (w : Traffic.Walk st v.reads (Traffic.send (done 0)) j ok ops) :
    ∃ t, Reply x st d f s (n + bill st v.reads j ok ops.length) j ok ops t ∧
      t.base.m.mem = v.base.m.mem := by
  obtain ⟨txt,data,tx,saved⟩ := a.source c.path sel
  have pc : v.pc = 0x11e989 := by rw [sel.pc,Mask.acceptPC,ite_eq_left stop]
  obtain ⟨t,path,r⟩ := returned (d := d) (f := f) txt data tx saved pc sel.stack sel.cx w
  have run := (Flow.cpu c.path).join path.path
  have log := c.path.effect.2.2.1
  obtain ⟨full,partialOut⟩ := bound w
  exact ⟨t,⟨a.close run r.pc r.result r.saved,stop,r.reads,r.rx.trans sel.count,
    r.sent.trans (congrArg (· ++ ops.map Traffic.Op.byte) log),
    fun passed => (full passed).1,fun failed => (partialOut failed).1⟩,r.memory⟩

/-- The minimum time from READY to a successful STOP return needs no
IRQ hypothesis. The subsequent 20,524-step cleanup is separate. -/
theorem Entry.immediate (a : Entry ram x h s) (stop : Mask.pair d s = 0) (f : Mask.Supply) :
    ∃ t, Reply x (fun _ => 0x21) d f s 217 (s.reads+14) true (Traffic.send (done 0)) t := by
  obtain ⟨v,c,sel,read⟩ := a.start.now d f (by rw [stop]; simp)
  obtain ⟨t,r,_⟩ := a.reply c sel stop (now v.reads 0)
  rw [minimum,read] at r
  exact ⟨t,r⟩

#print axioms prepared
#print axioms Entry.reply
#print axioms Entry.immediate

end FormLang.Architecture.ServiceResidentWitnessElf.Done
