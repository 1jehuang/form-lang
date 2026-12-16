import FormLang.Architecture.ServiceResidentDoneReply
import FormLang.Architecture.ServiceResidentDoneParked

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

variable {ram x h} {s : S} {st d : Status} {f : Mask.Supply}

/-- Both branches use the selected machine. A nonempty mask leaves the
controller at the first search instruction, not at a presumed successful
batch. A STOP consumes a possibly failing walk of the two transmit fields. -/
structure Choice (st d : Status) (f : Mask.Supply) (s : S) (lo : Nat) (v : S) : Prop where
  polls : Mask.Seen st d s lo v.reads
  interrupts : Mask.Enough f s.reads (lo-s.reads-1)
  low : s.reads < lo
  high : lo < v.reads
  cap : v.reads-lo ≤ 1000000
  mask : Mask.Clock st d f s (Mask.acceptedCost (lo-s.reads) (v.reads-lo)) v
  branch : Mask.Selected d s v

inductive Decision (ram : BootByteWalk.Bytes) (x : XSt) (h : Header) (st d : Status)
    (f : Mask.Supply) (s : S) : Nat → S → Prop where
  | refused {n t} (reason : Mask.Cause st d s t) (bound : n ≤ 8*(t.reads-s.reads)+36)
      (result : End x st d f s n t false) : Decision ram x h st d f s n t
  | search {lo t} (selected : Choice st d f s lo t) (nz : Mask.pair d s ≠ 0)
      (pc : t.pc = 0x11e4c0) (start : Enroll.Prepared ram x h t) :
      Decision ram x h st d f s (Mask.acceptedCost (lo-s.reads) (t.reads-lo)) t
  | stop {lo v j ok ops t} (selected : Choice st d f s lo v)
      (walk : Traffic.Walk st v.reads (Traffic.send (done 0)) j ok ops)
      (result : Reply x st d f s
        (Mask.acceptedCost (lo-s.reads) (v.reads-lo) + bill st v.reads j ok ops.length) j ok ops t)
      (mem : t.base.m.mem = v.base.m.mem) : Decision ram x h st d f s
        (Mask.acceptedCost (lo-s.reads) (v.reads-lo) + bill st v.reads j ok ops.length) t

theorem Decision.clock {n t} (p : Decision ram x h st d f s n t) : Clock st d f s n t := by
  cases p with
  | refused _ _ r => exact r.clock
  | search b _ pc _ => exact (Flow.cpu b.mask.path).clock (.inr pc)
  | stop _ _ r _ => exact r.clock

/-- Total classification without assuming either a UART or a timer response. -/
def Outcome (ram : BootByteWalk.Bytes) (x : XSt) (h : Header) (st d : Status)
    (f : Mask.Supply) (s : S) :=
  Mask.Forever st d f s ∨ (∃ n t, Mask.Stuck st d f s n t) ∨ ∃ n t, Decision ram x h st d f s n t

theorem Entry.total (a : Entry ram x h s) (st d : Status) (f : Mask.Supply) :
    Outcome ram x h st d f s := by
  rcases a.start.total st d f with inf | park | ⟨n,t,c,r,cause,b⟩ |
    ⟨lo,hi,v,seen,en,l,b,cap,c,sel,reads⟩
  · exact .inl inf
  · exact .inr (.inl park)
  · exact .inr (.inr ⟨n,t,.refused cause b (a.close (.cpu c.path) r.pc r.zero r.regs)⟩)
  · subst hi
    have pick : Choice st d f s lo v := ⟨seen,en,l,b,cap,c,sel⟩
    refine .inr (.inr ?_)
    by_cases stop : Mask.pair d s = 0
    · obtain ⟨j,ok,ops,w,_⟩ := ServiceResident.Abort.finite st v.reads _ (Traffic.send_fixed (done 0))
      obtain ⟨t,out,m⟩ := a.reply c sel stop w
      exact ⟨_,t,.stop pick w out m⟩
    · have pc : v.pc = 0x11e4c0 := by rw [sel.pc,Mask.acceptPC,ite_eq_right stop]
      exact ⟨_,v,.search pick stop pc (sel.prepared a.installed c.path)⟩

#print axioms Decision.clock
#print axioms Entry.total

end FormLang.Architecture.ServiceResidentWitnessElf.Done
