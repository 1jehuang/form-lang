import FormLang.Architecture.ServiceResidentRawOpen
import FormLang.Architecture.ServiceResidentRawOversize
import FormLang.Architecture.ServiceResidentRawEarlier
import FormLang.Architecture.ServiceResidentRawWire
import FormLang.Architecture.ServiceResidentRawSites

/-! Lookahead classifies a possible command, not a completed turn. In particular
an echo mismatch is an alternative path until its input has actually moved.
The extra 272 bytes accommodate all sixteen 17-byte acknowledgments. -/
namespace FormLang.Architecture.ServiceResident.Raw
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic (Op Walk)
open ServicePilotWirePoll (Status)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y v : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es pre post : List Entry}
  {s : State} {k : Nat} {b : Batch} {e : Entry} {status : Status} {i j : Nat} {xs : List Op}
variable {raw wire bad : Bytes} {front ops : List Op} {d : Nat → UInt8} {pass : Bool}

def masked (m : Nat) := Traffic.intake ⟨m,[]⟩

def wide (m : Nat) (ps : List (Nat × Bytes)) (len : Nat) :=
  Traffic.intake ⟨m,ps⟩ ++ Traffic.receive (putLE 2 len)

theorem mask_rx (m : Nat) : Traffic.stream false (masked m) = putLE 2 m := by
  rw [masked,(Traffic.intake_exact _).1,Batch.bytes,List.flatMap_nil,List.append_nil]

theorem wide_rx (m : Nat) (ps : List (Nat × Bytes)) (len : Nat) :
    Traffic.stream false (wide m ps len) = body m ps len := by
  rw [wide,Traffic.stream_append,(Traffic.intake_exact _).1,Traffic.receive_stream]; rfl

theorem drain_rx (s : State) : Traffic.stream false (Abort.drain s) = [0,0] := by
  rw [Abort.drain,Traffic.stream_append,Traffic.send_stream]; rfl

inductive Choice (ram : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs)
    (h : Header) (es : List Entry) (s : State) (y : XSt) (k : Nat) : List Op → Prop where
  | stop : Choice ram x f h es s y k (Abort.drain s)
  | deny {m : Nat} (fit : m < 2^16) (off : m &&& h.enabled ≠ m) :
      Choice ram x f h es s y k (masked m)
  | over {m ps lane len : _} (bad : Oversize h m ps lane len) : Choice ram x f h es s y k (wide m ps len)
  | echo {b wire pre e post bad v : _} (ok : Batch.Valid h s b)
      (a : Abort.Failure ram x f h es s y k b wire pre e post bad v) (len : 17 ≤ bad.length) :
      Choice ram x f h es s y k (Abort.ops h s b wire)
  | next {b : Batch} (ok : Batch.Valid h s b) : Choice ram x f h es s y k (Traffic.turn h s b)

theorem choose (p : Online ram x f h input output bs rs es s y k)
    (d : Nat → UInt8) (pos : Nat) (room : s.count + 16 < 2^64) :
    ∃ ops, Follows d pos ops ∧ Choice ram x f h es s y k ops := by
  have cap : 4594 ≤ (window d pos 4594).length := by simp [window_length]
  rcases batch (h := h) room (Nat.le_trans (by decide : 4322 ≤ 4594) cap) with
    ⟨tail,eq⟩ | ⟨m,tail,fit,off,eq⟩ | ⟨m,ps,lane,len,tail,bad,eq⟩ | ⟨b,wire,parsed⟩
  · exact ⟨_,follows (tail := tail) (n := 4594) (by rw [drain_rx,eq]),.stop⟩
  · exact ⟨_,follows (tail := tail) (n := 4594) (by rw [mask_rx,eq]),.deny fit off⟩
  · exact ⟨_,follows (tail := tail) (n := 4594) (by rw [wide_rx,eq]),.over bad⟩
  cases cmp : readTurn h s (window d pos 4594) with
  | some pair =>
    obtain ⟨t,rest⟩ := pair
    obtain ⟨b',ok,rfl,eq⟩ := readTurn_iff.mp cmp
    refine ⟨_,follows (tail := rest) (n := 4594) ?_,.next ok⟩
    rw [(Traffic.turn_exact _ _ _).1]; exact eq
  | none =>
    obtain ⟨pre,e,post,bad,v,a⟩ := (p.refused_ack parsed).mp cmp
    obtain ⟨ok,eq⟩ := readBatch_iff.mp parsed
    have len := enough a.trace (ack_room parsed cap)
    obtain ⟨tail,rx⟩ := (malformed ok a.trace len).1
    exact ⟨_,follows (eq.trans rx),.echo ok a len⟩

#print axioms batch
#print axioms mask_rx
#print axioms wide_rx
#print axioms drain_rx
#print axioms choose
end FormLang.Architecture.ServiceResident.Raw
