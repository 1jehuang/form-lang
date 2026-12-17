import FormLang.Architecture.ServiceResidentConformSession
import FormLang.Architecture.ServiceResidentConformSeal
import FormLang.Architecture.ServiceResidentConformLedger

namespace FormLang.Architecture.ServiceResidentWitnessElf.Conform
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)
open Sys.KService (Bank)
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result}
variable {p r : Port} {k m : Nat} {t : S} {z : Scrub.S}
variable {u w : Sys.KResident.State} {input output : List UInt8} {bs : List Batch} {es : List Entry}

/-- Replaying from the same raw header, matching frames determine every
field of a publication, including the result, post-debit and serial. -/
private theorem tie (r : Bootstrap.Run ram x ie st d irq q v h b s j y f rows out xs dst)
    (spec : Sys.KResident.Session input output h bs es w)
    (part : ∃ fs, es.map Entry.frame = (log rows xs).map Entry.frame ++ fs)
    (endAt : ∀ {t z}, dst = .exit true t z →
      es.map Entry.frame = (log rows xs).map Entry.frame ∧ t.rx = input.length ∧ (es = log rows xs → t.sent = output)) :
    Bound input output es (log rows xs) dst := by
  obtain ⟨_,hist,_⟩ := r.history
  refine ⟨entries (h := h) hist spec.history part, ?_⟩
  intro t z ok
  obtain ⟨frames,len,sent⟩ := endAt ok
  have eq := (Bootstrap.same_history spec.history hist frames).1
  exact ⟨eq,len,sent eq⟩

private theorem first_sent {i cpu io a} {next sent : List UInt8}
    (r : Bootstrap.Run ram x ie st d irq q v h b s j y f rows out xs dst) (fin : out = .next i cpu io)
    (count : rows.length = (play h.start b).after.count)
    (tail : Aligned h ⟨i,rows.length,a,cpu,io⟩ next sent es (Roundtrip.records xs) dst)
    (yes : dst = .exit true t z) (equal : es = Roundtrip.records xs) :
    t.sent = h.ready ++ ((play h.start b).bytes h.nonce ++ sent) := by
  have data := (r.drain fin).2
  have header : Hello.bytes ++ Enroll.marker = "FORM16\nREADY".toUTF8.toList := by decide +kernel
  have banner : s.sent = h.ready := by rw [r.src.output.1, ← List.append_assoc, header]; rfl
  have output := tail.sent yes equal
  change t.sent = io.sent ++ Notify.payload rows.length ++ sent at output
  rw [output, data, banner, count]
  simp only [Notify.payload, Sys.KResident.Turn.bytes, List.append_assoc]

/-- Only common input bytes are checked. Neither header equality nor a
completed run, acknowledged reply, or predicted output is assumed. -/
theorem bind (r : Bootstrap.Run ram x ie st d irq q v h b s j y f rows out xs dst) {g : Header}
    (spec : Sys.KResident.Session input output g bs es w)
    (same : Agrees d 0 (rx dst) input) :
    g = h ∧ Bound input output es (log rows xs) dst := by
  have limit := first_rx r
  obtain ⟨rfl,len,rest,sent,rfl,rfl,dialogue,matchIn,chunk⟩ := opening r.src spec limit same
  obtain ⟨next,reply,tail,later,rfl,rfl,rfl,rfl,plan⟩ :=
    unpack r.src.opening.valid chunk (len ▸ limit) dialogue matchIn
  refine ⟨rfl,?_⟩
  cases r.rest with
  | refused =>
    apply tie r spec
    · obtain ⟨fs,front⟩ := portion r.first (u := g.start) rfl
      refine ⟨fs ++ later.map Entry.frame,?_⟩
      simp only [log, Roundtrip.records, List.flatMap_nil, List.append_nil,
        List.map_append, front, List.append_assoc]
    · intro t z eq; cases eq
  | @drained i cpu io _ a xs dst _ _ session =>
    obtain ⟨idx,ct,endRx⟩ := advance r.first (u := g.start) rfl rfl rfl
    rw [Nat.zero_add] at ct
    rw [List.append_assoc] at matchIn
    have le := matchIn.drop.drop
    rw [← len, ← endRx] at le
    have future := aligned session ⟨idx,ct⟩ plan le
    have part := future.toMatches.prepend (front := g.bytes ++ (b.bytes ++ (play g.start b).acks g.nonce))
      (i := 0) (entire r.first (u := g.start) rfl rfl)
      (by change io.rx = _; rw [endRx,len,Nat.zero_add,List.length_append,List.length_append,Nat.add_assoc])
    apply tie r spec part.part
    intro t z ok
    obtain ⟨frames,reads⟩ := part.full ok
    refine ⟨frames, ?_, ?_⟩
    · simpa only [ok,rx,Nat.zero_add,List.append_assoc] using reads
    · intro eq
      rw [log,(r.drain rfl).1] at eq
      exact first_sent r rfl ct future ok (List.append_cancel_left eq)

#print axioms bind

end FormLang.Architecture.ServiceResidentWitnessElf.Conform
