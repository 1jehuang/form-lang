import FormLang.Architecture.ServicePilotProbeResult
import FormLang.Architecture.ServicePilotPollRejected

/-! Arbitrary status and RX streams, including malformed requests. RX is
indexed by the number of successful receives, not by status reads. The
finite supply below is a proof bound, not a request to prefetch any data.
The result starts at the loaded reset and includes both probes. As in
ProbeResult, this composes the mailbox, C-return, completing-port and scan
projections. It neither executes C nor bounds physical latency. -/
namespace FormLang.Architecture.ServicePilotProbeStream
open Backend.X64 (XSt)
open ServicePilotHistory (Schedule)
open ServicePilotTickHistory (Plans)
open ServicePilotProbeBoot (Startup Plan)
open ServicePilotMailExamples (serial)
open ServicePilotWireWindow (Bytes loop)
open ServicePilotWireStop (stop)
open ServicePilotWirePoll (Status console)
open ServicePilotPollRejected (Reached NeedsByte front)
open ServicePilotProbeStop (Failed)
open ServicePilotSession (exchange Completed)
open ServicePilotCutBytes (rxBytes)
open ServicePilotFinalScan (Post Output)
open ServicePilotReceiptHeader (message diagnostic)
open ServicePilotRecurring (counter)
open ServicePilotBootWindow (offered)

/-- The serial result includes the failed poll in its cursor, never in
its transferred bytes. An explicit protocol rejection is a serial failure
even when every operation in its candidate log was successful. -/
inductive Result (ram : BootByteWalk.Bytes) (x : XSt) (p : Plan) (b : XSt)
    (f : Schedule) (plans : Plans) (s : Status) (bs : Bytes) :
    ServicePilotWirePoll.Result → XSt → XSt → Nat → Nat → Output → Prop where
  | parsed {dlg ps mid y n d o}
      (r : ServicePilotProbeResult.Result ram x p b f plans s bs dlg ps mid y n d o) :
      Result ram x p b f plans s bs (exchange s dlg) mid y n d o
  | rejected {c log unread a j mid y n d o} (r : Reached s bs c log unread a j)
      (bad : Failed ram x p f plans b s a j mid y n d o) :
      Result ram x p b f plans s bs ⟨j,false,(front s log).moved⟩ mid y n d o

variable {ram : BootByteWalk.Bytes} {x b mid y : XSt} {p : Plan} {f : Schedule} {plans : Plans}
  {s : Status} {bs : Bytes} {r : ServicePilotWirePoll.Result} {n d : Nat} {o : Output}

theorem Result.failure (h : Result ram x p b f plans s bs r mid y n d o) (no : r.success = false) :
    ∃ a, stop 6 serial (rxBytes r.moved) = some a ∧ Failed ram x p f plans b s a r.next mid y n d o := by
  cases h with
  | parsed parsed =>
    obtain ⟨a,cut,_,bad⟩ := parsed.interrupted no
    exact ⟨a,cut,bad⟩
  | rejected reached bad => exact ⟨_,reached.cut,bad⟩

theorem Result.completed (h : Result ram x p b f plans s bs r mid y n d o) (ok : r.success) :
    ∃ dlg ps, r = exchange s dlg ∧ ServicePilotProbeBoot.Run ram x p f plans (offered ps) b mid y n d ∧
      Completed s bs ps dlg mid y o := by
  cases h with
  | parsed parsed => exact ⟨_,_,rfl,parsed.completed ok⟩
  | rejected => contradiction

theorem Result.charged (h : Result ram x p b f plans s bs r mid y n d o) :
    ∃ es, ServicePilotProbeBoot.Run ram x p f plans es b mid y n d := by
  cases ok : r.success with
  | false =>
    obtain ⟨_,_,bad⟩ := h.failure ok
    exact ⟨_,bad.run⟩
  | true =>
    obtain ⟨_,_,_,run,_⟩ := h.completed ok
    exact ⟨_,run⟩

theorem Result.terminal (h : Result ram x p b f plans s bs r mid y n d o) :
    Post y 1 (counter mid) r.success.toNat (console s r.next) o := by
  cases h with
  | parsed parsed => exact parsed.terminal
  | rejected _ bad => exact bad.terminal

theorem Result.bounded (h : Result ram x p b f plans s bs r mid y n d o) :
    r.next + o.reads ≤ 1681000000 := by
  cases h with
  | parsed parsed => exact parsed.bounded
  | rejected _ bad => exact Nat.le_trans bad.bounded (by decide)

theorem Result.success (h : Result ram x p b f plans s bs r mid y n d o) :
    o.status = 16 ↔ r.success ∧
      (diagnostic y true (console s r.next)).emitted = message true (counter y) := by
  cases h with
  | parsed parsed => exact parsed.success
  | rejected _ bad =>
    rw [bad.status]
    exact ⟨fun no => by contradiction, fun no => by cases no.1⟩

theorem run (h : Startup ram x p b) (f : Schedule) (plans : Plans) (s : Status)
    (supplied : ¬ NeedsByte s bs) : ∃ r mid y n d o, Result ram x p b f plans s bs r mid y n d o := by
  cases parsed : loop 6 serial bs with
  | some dlg =>
    obtain ⟨_,mid,y,n,d,o,result⟩ := ServicePilotProbeResult.run h f plans s parsed
    exact ⟨_,mid,y,n,d,o,.parsed result⟩
  | none =>
    obtain ⟨_,_,_,_,_,reached⟩ := ServicePilotPollRejected.reach s parsed supplied
    have ref := (ServicePilotWireStop.sound reached.cut (Nat.le_refl _) (Nat.le_refl _) (by decide)).2
    have account := ServicePilotMailStop.realizes ref (Nat.le_refl _) (Nat.le_refl _) (by decide)
    obtain ⟨mid,y,n,d,o,bad⟩ := ServicePilotProbeStop.finish h f plans s account reached.bounded
    exact ⟨_,mid,y,n,d,o,.rejected reached bad⟩

def supply (data : Nat → UInt8) : Bytes := (List.range 1626).map data

private theorem mapped (k : Nat) (data : Nat → UInt8) : ((List.range k).map data).length = k := by
  rw [List.length_map,List.length_range]

theorem capacity (data : Nat → UInt8) : (supply data).length = 1626 := mapped 1626 data

/-- Neither readiness, parsing, nor an assumed startup witness is needed. -/
theorem execute (ram : BootByteWalk.Bytes) (x : XSt) (p : Plan) (f : Schedule) (plans : Plans)
    (s : Status) (data : Nat → UInt8) : ∃ b r mid y n d o,
      Result ram x p b f plans s (supply data) r mid y n d o := by
  obtain ⟨b,h⟩ := ServicePilotProbeBoot.boot ram x p
  exact ⟨b,run (bs := supply data) h f plans s (ServicePilotPollRejected.enough s (Nat.le_of_eq (capacity data).symm))⟩

#print axioms Result.failure
#print axioms Result.completed
#print axioms Result.charged
#print axioms Result.terminal
#print axioms Result.bounded
#print axioms Result.success
#print axioms run
#print axioms execute
end FormLang.Architecture.ServicePilotProbeStream
