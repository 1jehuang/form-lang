import FormLang.Architecture.ServiceResidentAdvanceCut
import FormLang.Architecture.ServiceResidentAdvanceExterior

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat} {b : Phase}
variable {r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z}

/-- Selection consumes no status or data bytes. First replay the exact
wire state, then the same prefix of the native continuation. -/
theorem scan_cut {price s i j l ie}
    (ex : Refusal.Exchange origin v u w a.first (Echo.cursor a) a.out price (.ack s))
    (link : r.Linked price s) (path : Passage origin x e c gs s y)
    (part : run i (start s) = some j) :
    Cut r ie u w (price+i) l (.scan s j) ⟨s.reads,s.rx,s.sent,j.cpu⟩ := by
  obtain ⟨wire,stop⟩ := ex.execute ie (fun _ => none)
  obtain ⟨_,_,⟨value,atAck⟩,_⟩ := ex.cut r.armed wire
  have eq : value = ⟨s.reads,s.rx,s.sent,Echo.machine s⟩ :=
    Option.some.inj atAck.seen.symm
  subst value
  obtain ⟨_,_,_,_,_,_,_,_,_,_,proof⟩ := link
  obtain ⟨clean,held,_⟩ := path.clean proof part
  have out := (atAck.clean r.receipt.sent.origin).2.2
  refine ⟨rfl,atAck.status,atAck.data,out,clean,held,?_,trivial,?_⟩
  · intro p mem stack gp
    exact (path.exterior part p stack gp).trans (atAck.memory p mem)
  · intro status data g hs hd
    have replay := drive_wire (atAck.replay status data g hs hd)
    change s.pc = 0x11e541 ∨ s.pc = 0x11eb05 at stop
    rw [show latch (.ack s) = .scan s (start s) by rw [latch,ite_eq_left stop]] at replay
    exact append replay (drive_scan part origin ie status data g s)

#print axioms scan_cut

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
