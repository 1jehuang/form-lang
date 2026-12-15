import FormLang.Architecture.ServicePilotInterrupted

namespace FormLang.Architecture.ServicePilotCutPair
open Backend.X64 (XSt)
open Sys.KServiceWindow (Packet)
open ServicePilotWireWindow (Bytes Dialog)
open ServicePilotWirePoll (ByteOp cutStatus pump_error_cut pump_silence_cut)
open ServicePilotSession (parsed plan exchange)
open ServicePilotHistory (Schedule)
open ServicePilotFinalScan (Output)
open ServicePilotFailureTail (report failureBytes)
open ServicePilotInterrupted (Interrupted finish)

/-- Counts are status reads, not elapsed time. Emission records OUT bytes. -/
structure Observed (d : Dialog) (pre : List ByteOp) (y : XSt) (o t : Output) : Prop where
  errorPump : exchange (cutStatus pre.length 0x23) d = ⟨pre.length+1,false,pre⟩
  silencePump : exchange (cutStatus pre.length 0) d = ⟨pre.length+1000000,false,pre⟩
  errorMoved : (exchange (cutStatus pre.length 0x23) d).moved = pre
  silenceMoved : (exchange (cutStatus pre.length 0) d).moved = pre
  errorNext : (exchange (cutStatus pre.length 0x23) d).next = pre.length+1
  silenceNext : (exchange (cutStatus pre.length 0) d).next = pre.length+1000000
  errorStatus : o.status = 17
  silenceStatus : t.status = 17
  errorReads : o.reads = 15
  silenceReads : t.reads = 1000000
  errorEmitted : (report y (cutStatus pre.length 0x23) (pre.length+1)).emitted = failureBytes
  silenceEmitted : (report y (cutStatus pre.length 0) (pre.length+1000000)).emitted = []

variable {ps : List Packet} {bs : Bytes} {d : Dialog} {pre rest : List ByteOp} {bad : ByteOp}

/-- Every strict cut admits both a line error and permanent silence, with
identical machine history endpoints and step counts before diagnostics. -/
theorem realize (ram : BootByteWalk.Bytes) (x : XSt) (f : Schedule) (p : parsed ps bs d)
    (eq : plan d = pre ++ bad :: rest) :
    ∃ c w mid y k l o t,
      Interrupted ram x f (cutStatus pre.length 0x23) bs ps d c w mid y k l o ∧
      Interrupted ram x f (cutStatus pre.length 0) bs ps d c w mid y k l t ∧
      Observed d pre y o t := by
  have e : exchange (cutStatus pre.length 0x23) d = ⟨pre.length+1,false,pre⟩ := by
    simpa only [exchange,eq,Nat.zero_add] using
      pump_error_cut 999999 0 pre bad rest 0x23 (by decide +kernel)
  have s : exchange (cutStatus pre.length 0) d = ⟨pre.length+1000000,false,pre⟩ := by
    simpa only [exchange,eq,Nat.zero_add] using pump_silence_cut 999999 0 pre bad rest
  obtain ⟨c,w,mid,y,k,l,o,a⟩ := finish ram x f p (s := cutStatus pre.length 0x23) (by rw [e])
  obtain ⟨c',w',mid',y',k',l',t,b⟩ := finish ram x f p (s := cutStatus pre.length 0) (by rw [s])
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := a.agree b (by rw [e,s])
  have he := a.tail
  have hs := b.tail
  rw [exchange,eq] at he hs
  obtain ⟨_,_,eo,er,_,eb⟩ := ServicePilotPollTail.error_cut pre bad rest he
  obtain ⟨_,_,so,sr,_,sb⟩ := ServicePilotPollTail.silence_cut pre bad rest hs
  exact ⟨_,_,_,_,_,_,_,_,a,b,e,s,by rw [e],by rw [s],by rw [e],by rw [s],eo,so,er,sr,eb,sb⟩

#print axioms realize

end FormLang.Architecture.ServicePilotCutPair
