import FormLang.Architecture.ServiceResidentTransmitWait
import FormLang.Architecture.ServiceResidentTransmitEmit
import FormLang.Architecture.ServiceResidentTransmitSetup

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- No data is emitted for the refused byte. Field arguments are only
required on the edge that can actually enter another field. -/
structure Delivered (v : XSt) (c b : Core) (ops : List Traffic.Op) (ok : Bool) (pc : Nat) : Prop where
  ready : Ready v b
  sent : b.sent = c.sent ++ ops.map Traffic.Op.byte
  next : ok = true → Args v b pc

variable {v : XSt} {c b u : Core} {st : Status} {i j k : Nat}
  {ok : Bool} {ops : List Traffic.Op} {w : Field} {pc : Nat}

theorem Delivered.cons {a : UInt8} {n : Nat}
    (h : Delivered v (wrote w (attempted w c n) a) b ops ok pc) :
    Delivered v c b (.tx a::ops) ok pc := by
  refine ⟨h.ready,?_,h.next⟩
  rw [h.sent, wrote_sent, attempted_sent, List.append_assoc]
  rfl

theorem Delivered.append {xs : List Traffic.Op} {q : Nat}
    (h : Delivered v c b xs true q) (a : Delivered v b u ops ok pc) :
    Delivered v c u (xs++ops) ok pc := by
  refine ⟨a.ready,?_,a.next⟩
  rw [a.sent,h.sent,List.map_append,List.append_assoc]

theorem after_head {xs : List UInt8} {a : UInt8} (p : (w.bytes v).drop k = a::xs) :
    symbol w v k = a ∧ (w.bytes v).drop (k+1) = xs := by
  constructor
  · have h := congrArg (fun ys => ys[0]?) p
    simp only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] at h
    rw [symbol,h]; rfl
  · rw [← List.drop_drop,p]; rfl

theorem extra_add (w : Field) {i m j : Nat} {ok : Bool} {xs : List UInt8} {st : Status}
    {ops : List Traffic.Op} (lt : i < m) (p : Traffic.Walk st m (Traffic.send xs) j ok ops) :
    pulse st i j ok + w.extra * (ops.length+1) =
      8*(m-i) + w.extra + (pulse st m j ok + w.extra * ops.length) := by
  have lo := (sent p).2.2.1
  rw [pulse_join (Nat.le_of_lt lt) (by omega : m ≤ j) (by intro e; rw [e] at lo; simp at lo; omega),
      Nat.mul_succ]
  omega

#print axioms Delivered.cons
#print axioms Delivered.append
#print axioms after_head
#print axioms extra_add

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
