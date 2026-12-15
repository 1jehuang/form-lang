import FormLang.Architecture.ServicePilotSession

/-! Executable oracle for complete, successful pilot transcripts. It consumes
only the peer's bytes. The model, not the captured guest output or a test's
expected reply list, determines all reply values and the terminal counter.
The oracle never launches or authorizes a guest. Its comparison with QEMU
is differential evidence, not a proof of the oscillator, ports or compiler. -/
namespace FormLang.Architecture.ServicePilotCapture
open Backend.X64 (XSt)
open Sys.KServiceMailbox (committedReceipts)
open Sys.KServiceWindow (Window Packet)
open ServicePilotMailExamples (serial)
open ServicePilotHistory (Schedule)
open ServicePilotRecurring (counter)
open ServicePilotMailbox (calls replies)
open ServicePilotBootWindow (port offered)
open ServicePilotWireWindow (Dialog Bytes Block traffic loop)
open ServicePilotWirePoll (ByteOp Status Within)
open ServicePilotSession (Session plan exchange report)
open ServicePilotReceiptHeader (message)
open ServicePilotMailAdmission (invoked)

/-- Count only INVALID and RESULT in the ordered three-byte reply blocks.
Do not count a stale request, a cancellation, a payload byte or the greeting. -/
def invokedBlocks : List Block → Nat
  | [] => 0
  | .rx _ :: rest => invokedBlocks rest
  | .tx [tag,_,_] :: rest => (if tag = 2 ∨ tag = 3 then 1 else 0) + invokedBlocks rest
  | .tx _ :: rest => invokedBlocks rest

def txBytes (xs : List ByteOp) : Bytes := xs.filterMap fun op => if op.1 then some op.2 else none

def predict (bs : Bytes) : Option (Bytes × Bytes) := do
  let d ← loop 6 serial bs
  return (txBytes (plan d) ++ message true (4 + invokedBlocks d.log), d.unread)

variable {ram : BootByteWalk.Bytes} {x w mid y : XSt} {f : Schedule} {s : Status}
  {bs : Bytes} {ps : List Packet} {d : Dialog} {k l : Nat} {o : ServicePilotFinalScan.Output}

private theorem count {words rs final} (h : Window words ps rs final) (n : Nat) :
    invokedBlocks (traffic n ps rs) = ((rs.map Prod.snd).filter invoked).length := by
  induction h generalizing n with
  | nil => rfl
  | @cons _ _ r _ _ _ _ _ _ _ ih =>
    rw [traffic,invokedBlocks,Sys.KServiceWindow.reply,invokedBlocks,invokedBlocks,ih]
    cases r <;> simp [List.filter_cons,invoked,Sys.KServiceABI.encode,Nat.add_comm]

/-- The physical counted invocations include invalid bytecode, not every
polled slot. Even the four-call offset is checked against the actual cut. -/
theorem physical (h : Session ram x f s bs ps d w mid y k l o) :
    counter mid + invokedBlocks d.log = counter y := by
  have selected : replies port (offered ps) =
      ((committedReceipts port (offered ps)).map Prod.snd).filter invoked := by
    rw [committedReceipts,List.map_map,List.filter_map]; rfl
  have len : (calls port (offered ps)).length = (replies port (offered ps)).length := by
    rw [(ServicePilotMailbox.ordered port (offered ps)).2,List.length_map]
  rw [h.machine.guard,h.machine.count,h.wire.2.2.2,count h.machine.protocol.window,len,selected]

def output (s : Status) (d : Dialog) (y : XSt) :=
  txBytes (exchange s d).moved ++ (report y s d).emitted

theorem exact (h : Session ram x f s bs ps d w mid y k l o) (success : o.status = 16) :
    predict bs = some (output s d y,d.unread) := by
  have eq := physical h
  rw [h.machine.guard] at eq
  rw [predict, h.wire.2.1, output, h.moved, h.receipt.mp success, ← eq]
  rfl

/-- Neither direction assumes any reply or boot count. Conversely, success
of the predictor can always be realized by a modeled session under the given
readiness contract, retaining the exact suffix, including a seventh frame. -/
theorem iff_session (ram : BootByteWalk.Bytes) (x : XSt) (f : Schedule) (fair : Within s 1000000)
    (bs out tail : Bytes) : predict bs = some (out,tail) ↔
    ∃ ps d w mid y k l o, Session ram x f s bs ps d w mid y k l o ∧ o.status = 16 ∧
      out = output s d y ∧ tail = d.unread := by
  constructor
  · intro ok
    cases parsed : loop 6 serial bs with
    | none => rw [predict,parsed] at ok; contradiction
    | some d =>
      obtain ⟨j,a,_⟩ := ServicePilotWirePoll.complete fair 0 (plan d)
      have done : (exchange s d).success := by rw [exchange,a]
      obtain ⟨ps,w,mid,y,k,l,o,h⟩ := ServicePilotSession.accepted ram x f parsed done
      have success := (h.success fair).1
      have eq := Option.some.inj (ok.symm.trans (exact h success))
      exact ⟨_,_,_,_,_,_,_,_,h,success,Prod.mk.inj eq⟩
  · rintro ⟨_,_,_,_,_,_,_,_,h,success,rfl,rfl⟩
    exact exact h success

/-- The invocation envelope is attainable. Empty programs still consume
one global and one channel slot but no byte fuel. The tenth invocation is
reported as lowercase hexadecimal a, not decimal 10. -/
theorem ten (h : Session ram x f s bs ServicePilotMailExamples.allSix d w mid y k l o) :
    counter y = 10 ∧ d.words = ⟨0,0,0,6,0,0,0,true⟩ ∧
    (o.status = 16 ↔ (report y s d).emitted = "000000000000000a FORM BOOT DONE\n".toUTF8.data.toList) := by
  have count : counter y = 10 := by
    rw [h.machine.count,show (calls port (offered ServicePilotMailExamples.allSix)).length = 6 from
      ServicePilotMailExamples.allSix_calls]
  have final := h.machine.protocol.final.symm.trans ServicePilotMailExamples.allSix_final
  refine ⟨count,congrArg Sys.KServiceMailbox.Device.words final,?_⟩
  rw [h.receipt,count,ServicePilotReceiptHeader.small _ (Nat.le_refl _)]
  rfl

/-- The checker compares the complete two results, not only a prefix of
the greeting or a decoded reply. A nonempty trailing request is data to
leave unread, not a seventh request to service. -/
def check (bs out tail : Bytes) := predict bs == some (out,tail)

theorem check_iff (ram : BootByteWalk.Bytes) (x : XSt) (f : Schedule) (fair : Within s 1000000)
    (bs out tail : Bytes) : check bs out tail ↔
    ∃ ps d w mid y k l o, Session ram x f s bs ps d w mid y k l o ∧ o.status = 16 ∧
      out = output s d y ∧ tail = d.unread := by
  rw [check,beq_iff_eq,iff_session ram x f fair]

#print axioms ten
#print axioms check_iff
#print axioms physical
#print axioms exact
#print axioms iff_session

end FormLang.Architecture.ServicePilotCapture
