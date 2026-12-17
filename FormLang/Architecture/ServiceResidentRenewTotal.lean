import FormLang.Architecture.ServiceResidentRenewDecision
import FormLang.Architecture.ServiceResidentRenewSource
import FormLang.Architecture.ServiceResidentRenewMap

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KResident (done)
variable {x : XSt} {count n j : Nat} {s v : S} {st d : Status} {f : Mask.Supply}
    {ok : Bool} {ops : List Traffic.Op}

/-- Keep the real mask state and current completed count through the writer and RET. -/
theorem Ready.reply (a : Ready x count s) (c : Mask.Clock st d f s n v)
    (sel : Mask.Selected d s v) (stop : Mask.pair d s = 0)
    (w : Traffic.Walk st v.reads (Traffic.send (done count)) j ok ops) :
    ∃ t, Reply x count st d f s (n + Done.bill st v.reads j ok ops.length) j ok ops t ∧
      t.base.m.mem = v.base.m.mem := by
  obtain ⟨txt,data,tx,saved⟩ := a.source c.path
  have pc : v.pc = 0x11e989 := by rw [sel.pc,Mask.acceptPC,ite_eq_left stop]
  obtain ⟨t,path,r⟩ := Done.returned (d := d) (f := f) txt data tx saved pc sel.stack sel.cx w
  have run := (Done.Flow.cpu c.path).join path.path
  have log := c.path.effect.2.2.1
  obtain ⟨full,partialOut⟩ := Done.bound w
  exact ⟨t,⟨a.close run r.pc r.result r.saved,stop,r.reads,r.rx.trans sel.count,
    r.sent.trans (congrArg (· ++ ops.map Traffic.Op.byte) log),
    fun passed => (full passed).1,fun failed => (partialOut failed).1⟩,r.memory⟩

theorem Ready.immediate (a : Ready x count s) (stop : Mask.pair d s = 0) (f : Mask.Supply) :
    ∃ t, Reply x count (fun _ => 0x21) d f s 217 (s.reads+14) true (Traffic.send (done count)) t := by
  obtain ⟨v,c,sel,read⟩ := a.start.now d f (by rw [stop]; simp)
  obtain ⟨t,r,_⟩ := a.reply c sel stop (Done.now v.reads count)
  rw [Done.minimum,read] at r
  exact ⟨t,r⟩

/-- Do not turn a missing wake into a timeout, or assume a successful final send. -/
theorem Ready.total (a : Ready x count s) (st d : Status) (f : Mask.Supply) :
    Outcome x count st d f s := by
  rcases a.start.total st d f with inf | park | ⟨n,t,c,r,cause,b⟩ |
    ⟨lo,hi,v,seen,en,l,b,cap,c,sel,reads⟩
  · exact .inl inf
  · exact .inr (.inl park)
  · exact .inr (.inr ⟨n,t,.refused ⟨cause,c⟩ b (a.close (.cpu c.path) r.pc r.zero r.regs)⟩)
  · subst hi
    have pick : Done.Choice st d f s lo v := ⟨seen,en,l,b,cap,c,sel⟩
    refine .inr (.inr ?_)
    by_cases stop : Mask.pair d s = 0
    · obtain ⟨j,ok,ops,w,_⟩ := ServiceResident.Abort.finite st v.reads _ (Traffic.send_fixed (done count))
      obtain ⟨t,out,m⟩ := a.reply c sel stop w
      exact ⟨_,t,.stop pick w out m⟩
    · have pc : v.pc = 0x11e4c0 := by rw [sel.pc,Mask.acceptPC,ite_eq_right stop]
      exact ⟨_,v,.search pick stop pc⟩

#print axioms Ready.reply
#print axioms Ready.immediate
#print axioms Ready.total

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
