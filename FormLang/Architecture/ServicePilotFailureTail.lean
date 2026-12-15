import FormLang.Architecture.ServicePilotWirePoll
import FormLang.Architecture.ServicePilotReceiptHeader

/-! Terminal projection after a failed serial return. The live machine `y`,
the earlier guard observations and the number `j` of earlier line-status
reads are inputs. No preceding exchange or machine history is assumed.
As in FinalScan and ReceiptHeader, assume intact control and diagnostic
bytes, successful wipes and completing port operations. Count additional
reads and OUT payloads, not elapsed time or physical delivery. -/
namespace FormLang.Architecture.ServicePilotFailureTail
open Backend.X64 (XSt)
open ServicePilotWirePoll (Status Within console)
open ServicePilotConsole (send poll)
open ServicePilotFinalScan (Post Output run successRoute)
open ServicePilotReceiptHeader (diagnostic message write)
open ServicePilotWitnessElf (pilot)

def failureBytes := "FORM BOOT FAIL\n".toUTF8.data.toList

def report (y : XSt) (s : Status) (j : Nat) := diagnostic y false (console s j)

structure Tail (y : XSt) (s : Status) (j : Nat) (o : Output) : Prop where
  terminal : Post y 1 4 0 (console s j) o
  route : ServicePilotStart.route pilot 1 4 0 = (true,0x100629)
  status : o.status = 17
  reads : (report y s j).reads = o.reads
  bounded : o.reads ≤ 15000000
  diagnostic : (report y s j).emitted <+: failureBytes
  full : (report y s j).emitted = failureBytes ↔ (report y s j).success

variable {y : XSt} {s : Status} {j : Nat} {o : Output}

/-- Serial failure alone rules out a success exit, even without either guard. -/
theorem no_success {boot calls : Nat} {ready : Nat → Bool} (h : Post y boot calls 0 ready o) :
    o.status ≠ 16 := fun good => Nat.zero_ne_one (h.success.mp good).1.2.2

/-- This also covers `terminalWith` when the diagnostic uses scratch memory. -/
theorem of_post (h : Post y 1 4 0 (console s j) o) : Tail y s j o := by
  have route : ServicePilotStart.route pilot 1 4 0 = (true,0x100629) := by rw [h.route]; rfl
  have failed : successRoute 1 4 0 = false := by rw [successRoute,route]; rfl
  have bound := h.bounded
  rw [failed] at bound
  have recpt := ServicePilotReceiptHeader.receipt h
  simp only [failed,ServicePilotReceiptHeader.failure] at recpt
  exact ⟨h,route,h.publicStatus.resolve_left (no_success h),recpt.1,bound,recpt.2.1,recpt.2.2.1⟩

theorem finish (y : XSt) (s : Status) (j : Nat) : Tail y s j (run y 1 4 0 (console s j)) :=
  of_post (ServicePilotFinalScan.terminal y 1 4 0 (console s j))

theorem Tail.registers (h : Tail y s j o) (q : Nat) (hq : q < 16) :
    o.out.r q = if q = 0 then 17 else if q = 4 then 0x11b020 else 0 := by
  rw [h.terminal.registers q hq,h.status]

private theorem report_eq (y : XSt) (s : Status) (j : Nat) :
    report y s j = write (console s j) 1000000 0 failureBytes := by
  rw [report,diagnostic,ServicePilotReceiptHeader.limit_eq,ServicePilotReceiptHeader.loaded_eq,
    ServicePilotReceiptHeader.failure]; rfl

private theorem length : failureBytes.length = 15 := by decide +kernel

theorem Tail.sent (h : Tail y s j o) :
    (o.reads,(report y s j).success) = send (console s j) 1000000 0 15 := by
  rw [← h.reads,report_eq,ServicePilotReceiptHeader.write_send,length]

private theorem sent_ok {reads : Nat} {ok : Bool} {r : Nat × Bool}
    (eq : (reads,ok) = r) (done : r.2) : ok := by
  rw [← eq] at done
  exact done

/-- A fair stream completes the failure diagnostic, not a success receipt. -/
theorem Tail.complete (h : Tail y s j o) (fair : Within s 1000000) :
    (report y s j).emitted = failureBytes :=
  h.full.mpr (sent_ok h.sent (ServicePilotWirePoll.send fair j 0 15))

theorem Tail.no_receipt (h : Tail y s j o) (n : Nat) :
    (report y s j).emitted ≠ message true n := by
  intro eq
  have bound := h.diagnostic.length_le
  rw [eq,ServicePilotReceiptHeader.message_length,length] at bound
  exact absurd bound (by decide)

/-- `k` is relative to `j`. All bytes before the missing byte were sent.
The failed poll starts at stream index `j+k` and consumes the final million reads. -/
theorem Tail.timeout (h : Tail y s j o) :
    (report y s j).success = false ↔ ∃ b rest k,
      failureBytes = (report y s j).emitted ++ b :: rest ∧
      send (console s j) 1000000 0 (report y s j).emitted.length = (k,true) ∧
      poll (console s j) k 1000000 = (o.reads,false) ∧ o.reads = k + 1000000 := by
  constructor
  · rw [← h.reads,report_eq]
    exact ServicePilotReceiptHeader.write_timeout _ _ _ _
  · rintro ⟨b,rest,k,cut,_⟩
    apply Bool.eq_false_iff.mpr
    intro ok
    rw [h.full.mpr ok] at cut
    have len := congrArg List.length cut
    rw [List.length_append,List.length_cons] at len
    omega

private theorem immediate_reads (fuel i n : Nat) :
    send (fun _ => true) (fuel+1) i n = (i+n,true) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [send,poll,ite_true,ih,show i+1+n = i+(n+1) by omega]

theorem always_ready (y : XSt) (j : Nat) :
    let s : Status := fun _ => 0x21
    let o := run y 1 4 0 (console s j)
    o.status = 17 ∧ o.reads = 15 ∧ (report y s j).emitted = failureBytes := by
  intro s o
  have h := finish y s j
  have ready : console s j = (fun _ => true) := by
    funext k
    change ((0x21 : UInt8) &&& 0x20 != 0) = true
    decide +kernel
  have now : send (console s j) 1000000 0 15 = (15,true) := by
    rw [ready,show 1000000 = 999999+1 by rfl,immediate_reads]
  exact ⟨h.status,(Prod.mk.inj (h.sent.trans now)).1,
    h.complete (ServicePilotWirePoll.immediate 999999)⟩

private theorem stalled_write (budget : Nat) (bs : List UInt8) (nonempty : 0 < bs.length) :
    write (fun _ => false) budget 0 bs = ⟨budget,false,[]⟩ := by
  cases bs with
  | nil => exact absurd nonempty (Nat.lt_irrefl 0)
  | cons b bs => rw [write,ServicePilotConsole.stalled,Nat.zero_add]; rfl

theorem never_ready (y : XSt) (j : Nat) :
    let s : Status := fun _ => 0
    let o := run y 1 4 0 (console s j)
    o.status = 17 ∧ o.reads = 1000000 ∧ (report y s j).success = false ∧
      (report y s j).emitted = [] := by
  intro s o
  have h := finish y s j
  have blocked : console s j = (fun _ => false) := by
    funext k
    change ((0 : UInt8) &&& 0x20 != 0) = false
    decide +kernel
  have stalled : report y s j = ⟨1000000,false,[]⟩ := by
    rw [report_eq,blocked,stalled_write]
    rw [length]; decide
  refine ⟨h.status,?_⟩
  rw [← h.reads,stalled]
  exact ⟨rfl,rfl,rfl⟩

#print axioms no_success
#print axioms of_post
#print axioms finish
#print axioms Tail.registers
#print axioms Tail.sent
#print axioms Tail.complete
#print axioms Tail.no_receipt
#print axioms Tail.timeout
#print axioms always_ready
#print axioms never_ready

end FormLang.Architecture.ServicePilotFailureTail
