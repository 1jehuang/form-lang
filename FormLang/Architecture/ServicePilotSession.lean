import FormLang.Architecture.ServicePilotWirePoll
import FormLang.Architecture.ServicePilotReceiptHeader

/-! The completed six-frame path of the **volatile pilot**, not paired.elf.
The same raw machine crosses the account switch and supplies the hex counter.
The first status sample for the diagnostic follows the last echo. The register,
mailbox, loader and terminal projections have their stated preconditions.
In particular, we project successful C returns for the completed logical
cases, not the C code, its order of stores or any physical port operation.
The two deliberate probe traps are outside the normal-call history.
A protocol or poll failure does not license using the completed history. -/
namespace FormLang.Architecture.ServicePilotSession
open Backend.X64 (XSt)
open Sys.KServiceWindow (Packet transfers)
open Sys.KServiceMailbox (committedReceipts)
open ServicePilotHistory (Schedule)
open ServicePilotRecurring (counter)
open ServicePilotBootWindow (port offered)
open ServicePilotMailExamples (serial regular maximum)
open ServicePilotWireWindow (Dialog Bytes loop traffic peer)
open ServicePilotWirePoll (Status Within console pump ops hello)
open ServicePilotFinalScan (Post Output successRoute)
open ServicePilotReceiptHeader (message diagnostic)
open ServicePilotWitnessElf (pilot)

/-- A parsable window with an arbitrary unread suffix. All tickets and
reply bodies come from the same committed log as the history. -/
def parsed (ps : List Packet) (bs : Bytes) (d : Dialog) : Prop :=
  ps.length = 6 ∧ loop 6 serial bs = some d ∧ bs = peer 6 ps ++ d.unread ∧
    d.log = traffic 6 ps (committedReceipts port (offered ps))

def plan (d : Dialog) := ops (hello :: d.log)

def exchange (s : Status) (d : Dialog) := pump s 1000000 0 (plan d)

def after (s : Status) (d : Dialog) := console s (exchange s d).next

def report (y : XSt) (s : Status) (d : Dialog) := diagnostic y true (after s d)

/-- Wire and diagnostic facts at supplied machine cuts. The caller proves
that its execution reached these states. -/
structure Completed (s : Status) (bs : Bytes) (ps : List Packet) (d : Dialog)
    (mid y : XSt) (o : Output) : Prop where
  wire : parsed ps bs d
  protocol : ServicePilotBootWindow.Exchange ps d.words
  bytes : (plan d).length = 5 + transfers ps
  sent : (exchange s d).success
  moved : (exchange s d).moved = plan d
  route : ServicePilotStart.route pilot 1 (counter mid) 1 = (true,0x1005f9)
  terminal : Post y 1 (counter mid) 1 (after s d) o
  reads : (report y s d).reads = o.reads
  bounded : (exchange s d).next + o.reads ≤ 1681000000
  diagnostic : (report y s d).emitted <+: message true (counter y)
  receipt : o.status = 16 ↔ (report y s d).emitted = message true (counter y)

structure Session (ram : BootByteWalk.Bytes) (x : XSt) (f : Schedule) (s : Status)
    (bs : Bytes) (ps : List Packet) (d : Dialog) (w mid y : XSt) (k l : Nat) (o : Output) : Prop where
  wire : parsed ps bs d
  machine : ServicePilotBootWindow.Run ram x f ps d.words w mid y k l
  bytes : (plan d).length = 5 + transfers ps
  sent : (exchange s d).success
  moved : (exchange s d).moved = plan d
  route : ServicePilotStart.route pilot 1 (counter mid) 1 = (true,0x1005f9)
  terminal : Post y 1 (counter mid) 1 (after s d) o
  reads : (report y s d).reads = o.reads
  bounded : (exchange s d).next + o.reads ≤ 1681000000
  diagnostic : (report y s d).emitted <+: message true (counter y)
  receipt : o.status = 16 ↔ (report y s d).emitted = message true (counter y)

variable {ram : BootByteWalk.Bytes} {x w mid y : XSt} {f : Schedule} {s : Status}
  {bs : Bytes} {ps : List Packet} {d : Dialog} {k l : Nat} {o : Output}

private theorem length (p : parsed ps bs d)
    (protocol : ServicePilotBootWindow.Exchange ps d.words) : (plan d).length = 5 + transfers ps := by
  rw [plan,ServicePilotWirePoll.length,p.2.2.2,← ServicePilotWireWindow.volume_eq protocol.window 6]
  rfl

theorem complete {s : Status} {bs : Bytes} {ps : List Packet} {d : Dialog} {mid y : XSt}
    (p : parsed ps bs d) (protocol : ServicePilotBootWindow.Exchange ps d.words)
    (guard : counter mid = 4) (ok : (exchange s d).success) :
    Completed s bs ps d mid y (ServicePilotFinalScan.run y 1 (counter mid) 1 (after s d)) := by
  have len := length p protocol
  have a := ServicePilotWirePoll.account s 1000000 0 (plan d)
  have sent : (exchange s d).moved = plan d := a.exact.mp ok
  have post := ServicePilotFinalScan.terminal y 1 (counter mid) 1 (after s d)
  have route : ServicePilotStart.route pilot 1 (counter mid) 1 = (true,0x1005f9) := by
    rw [post.route,guard]; rfl
  have success : successRoute 1 (counter mid) 1 = true := by rw [successRoute,route]; rfl
  have recpt := ServicePilotReceiptHeader.receipt post
  simp only [success] at recpt
  refine ⟨p,protocol,len,ok,sent,route,post,recpt.1,?_,recpt.2.1,recpt.2.2.2⟩
  have hi : (exchange s d).next ≤ 0 + (plan d).length * 1000000 := a.limit
  have transfer := protocol.bound
  have console := post.bounded
  simp only [success,↓reduceIte] at console
  omega

theorem finish (p : parsed ps bs d) (r : ServicePilotBootWindow.Run ram x f ps d.words w mid y k l)
    (ok : (exchange s d).success) :
    Session ram x f s bs ps d w mid y k l (ServicePilotFinalScan.run y 1 (counter mid) 1 (after s d)) := by
  have h := complete (y := y) p r.protocol r.guard ok
  exact ⟨p,r,h.bytes,h.sent,h.moved,h.route,h.terminal,h.reads,h.bounded,h.diagnostic,h.receipt⟩

/-- A successful byte parser and completed transfers suffice. In particular,
the controller cannot choose a different guest list from an equal-length
history, change the suffix or select a different set of ready replies. -/
theorem accepted (ram : BootByteWalk.Bytes) (x : XSt) (f : Schedule)
    (h : loop 6 serial bs = some d) (ok : (exchange s d).success) :
    ∃ ps w mid y k l o, Session ram x f s bs ps d w mid y k l o := by
  obtain ⟨ps,rs,six,win,src,log⟩ := ServicePilotWireWindow.sound h (Nat.le_refl _)
    (Nat.le_refl _) (by decide)
  obtain ⟨u,w,mid,y,k,l,run⟩ := ServicePilotBootWindow.execute ram x f six
  obtain ⟨rfl,rfl⟩ := win.unique run.protocol.window
  exact ⟨_,_,_,_,_,_,_,finish ⟨six,h,src,log⟩ run ok⟩

theorem Completed.success (h : Completed s bs ps d mid y o) (guard : counter mid = 4)
    (fair : Within s 1000000) :
    o.status = 16 ∧ (report y s d).emitted = message true (counter y) := by
  have status := h.terminal.success.mpr ⟨⟨rfl,guard,rfl⟩,ServicePilotWirePoll.send fair _ _ _⟩
  exact ⟨status,h.receipt.mp status⟩

theorem Session.success (h : Session ram x f s bs ps d w mid y k l o) (fair : Within s 1000000) :
    o.status = 16 ∧ (report y s d).emitted = message true (counter y) := by
  have done : Completed s bs ps d mid y o :=
    ⟨h.wire,h.machine.protocol,h.bytes,h.sent,h.moved,h.route,h.terminal,h.reads,h.bounded,
      h.diagnostic,h.receipt⟩
  exact done.success h.machine.guard fair

private theorem parsed_peer (six : ps.length = 6) :
    ∃ d : Dialog, ServicePilotBootWindow.Exchange ps d.words ∧
      ∀ suffix : Bytes, parsed ps (peer 6 ps ++ suffix) {d with unread := suffix} := by
  obtain ⟨u,protocol⟩ := ServicePilotBootWindow.exchange six
  refine ⟨⟨u,[],traffic 6 ps (committedReceipts port (offered ps))⟩,protocol,fun suffix =>
    ⟨six,?_,rfl,rfl⟩⟩
  have h := ServicePilotWireWindow.complete protocol.window (by rw [six]; exact Nat.le_refl _)
    (by rw [six]; exact Nat.le_refl _) (by decide) suffix
  rw [six] at h; exact h

theorem parsed.suffix (a : parsed ps bs d) (suffix : Bytes) :
    parsed ps (peer 6 ps ++ suffix) {d with unread := suffix} := by
  obtain ⟨base,_,parse⟩ := parsed_peer a.1
  have old := a.2.1
  rw [a.2.2.1] at old
  have same := Option.some.inj (old.symm.trans (parse d.unread).2.1)
  rw [same]
  exact parse suffix

theorem peer_window {s : Status} {ps : List Packet} (fair : Within s 1000000)
    (six : ps.length = 6) (suffix : Bytes) :
    ∃ d, parsed ps (peer 6 ps ++ suffix) d ∧ ServicePilotBootWindow.Exchange ps d.words ∧
      (exchange s d).success ∧ d.unread = suffix := by
  obtain ⟨base,protocol,parse⟩ := parsed_peer six
  let d := {base with unread := suffix}
  obtain ⟨_,a,_⟩ := ServicePilotWirePoll.complete fair 0 (plan d)
  have ok : (exchange s d).success := by rw [exchange,a]
  exact ⟨d,parse suffix,protocol,ok,rfl⟩

/-- For every background memory, supervisor parameters, six bounded packets
and trailing bytes, under timely, error-free service on this one stream. -/
theorem execute (ram : BootByteWalk.Bytes) (x : XSt) (f : Schedule) (fair : Within s 1000000)
    (six : ps.length = 6) (suffix : Bytes) :
    ∃ d w mid y k l o, Session ram x f s (peer 6 ps ++ suffix) ps d w mid y k l o ∧
      d.unread = suffix ∧ o.status = 16 ∧ (report y s d).emitted = message true (counter y) := by
  obtain ⟨u,w,mid,y,k,l,r⟩ := ServicePilotBootWindow.execute ram x f six
  obtain ⟨d,p,protocol,ok,tail⟩ := peer_window fair six suffix
  obtain ⟨_,rfl⟩ := protocol.window.unique r.protocol.window
  have h := finish p r ok
  exact ⟨d,w,mid,y,k,l,_,h,tail,h.success fair⟩

theorem regular_result (h : Session ram x f s bs regular d w mid y k l o) :
    counter y = 7 ∧ (o.status = 16 ↔
      (report y s d).emitted = "0000000000000007 FORM BOOT DONE\n".toUTF8.data.toList) := by
  have count := ServicePilotBootWindow.regular_count h.machine
  exact ⟨count,by rw [h.receipt,count,ServicePilotReceiptHeader.regular]⟩

theorem maximum_result (h : Session ram x f s bs maximum d w mid y k l o) :
    counter y = 6 ∧ (o.status = 16 ↔
      (report y s d).emitted = "0000000000000006 FORM BOOT DONE\n".toUTF8.data.toList) := by
  have count := ServicePilotBootWindow.maximum_count h.machine
  exact ⟨count,by rw [h.receipt,count,ServicePilotReceiptHeader.maximum]⟩

/-- Six consumed packets are determined by the actual framing, not just
by the total byte count or the post-credit value. -/
private theorem separated {qs : List Packet} {n : Nat} {a b : Bytes}
    (len : ps.length = qs.length) (eq : peer n ps ++ a = peer n qs ++ b) : ps = qs ∧ a = b := by
  induction ps generalizing qs n with
  | nil => cases qs with
    | nil => exact ⟨rfl,eq⟩
    | cons => contradiction
  | cons p ps ih =>
    cases qs with
    | nil => contradiction
    | cons q qs =>
      simp only [peer,List.append_assoc,List.cons_append] at eq
      have first := ServicePilotWireWindow.split_iff.mpr eq
      rw [ServicePilotWireWindow.split_iff.mpr rfl] at first
      obtain ⟨rfl,_,next⟩ := show p = q ∧ (n-1).toUInt8 = (n-1).toUInt8 ∧
          peer (n-1) ps ++ a = peer (n-1) qs ++ b by
        simpa only [Option.some.injEq,Prod.mk.injEq] using first
      obtain ⟨rfl,rfl⟩ := ih (Nat.succ.inj len) next
      exact ⟨rfl,rfl⟩

theorem parsed.unique {qs : List Packet} {d' : Dialog}
    (a : parsed ps bs d) (b : parsed qs bs d') : ps = qs ∧ d = d' :=
  ⟨(separated (a.1.trans b.1.symm) (a.2.2.1.symm.trans b.2.2.1)).1,
    Option.some.inj (a.2.1.symm.trans b.2.1)⟩

/-- Even if the terminal code used different scratch, the machine at each
cut, elapsed poll count, exit status, final bytes and 16 GPRs agree. -/
theorem Session.unique {qs : List Packet} {d' : Dialog} {w' mid' y' : XSt} {k' l' : Nat} {p : Output}
    (a : Session ram x f s bs ps d w mid y k l o)
    (b : Session ram x f s bs qs d' w' mid' y' k' l' p) :
    ps = qs ∧ d = d' ∧ w = w' ∧ mid = mid' ∧ y = y' ∧ k = k' ∧ l = l' ∧
    (o.reads,o.status) = (p.reads,p.status) ∧ ServicePilotLiveDecode.bytes o.out =
      ServicePilotLiveDecode.bytes p.out ∧ ∀ q, q < 16 → o.out.r q = p.out.r q := by
  obtain ⟨rfl,rfl⟩ := a.wire.unique b.wire
  obtain ⟨_,rfl,rfl,rfl,rfl,rfl⟩ := a.machine.unique b.machine
  obtain ⟨obs,regs⟩ := a.terminal.agree b.terminal
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,obs,a.terminal.wiped.trans b.terminal.wiped.symm,regs⟩

/-- An explicit inhabitant of the trusted placement interface. These are
example stack locations and a caller continuation, not a C compiler proof. -/
def exampleSchedule : Schedule := fun i =>
  let layout : ServicePilotRecurring.Layout :=
    ⟨if i < 4 then 0x11b020 else 0x11bb90, 0x11af08, 0x11d100,
      by split <;> constructor <;> decide,by decide,by decide,by decide⟩
  ⟨layout,⟨fun _ => 0,0,0,0,0,0,0,0,fun _ => 0,0,0,0⟩,fun _ => 0⟩

theorem example_run (suffix : Bytes) :
    ∃ d w mid y k l o, Session (fun _ => 0) (ServicePilotSupContext.raw false) exampleSchedule
      (fun _ => 0x21) (peer 6 regular ++ suffix) regular d w mid y k l o ∧
      d.unread = suffix ∧ o.status = 16 ∧ counter y = 7 := by
  obtain ⟨d,w,mid,y,k,l,o,h,tail,ok,_⟩ := execute (fun _ => 0) (ServicePilotSupContext.raw false)
    exampleSchedule (ServicePilotWirePoll.immediate 999999) (show regular.length = 6 by rfl) suffix
  exact ⟨d,w,mid,y,k,l,o,h,tail,ok,(regular_result h).1⟩

#print axioms parsed.unique
#print axioms parsed.suffix
#print axioms Session.unique
#print axioms example_run
#print axioms complete
#print axioms Completed.success
#print axioms peer_window
#print axioms finish
#print axioms accepted
#print axioms Session.success
#print axioms execute
#print axioms regular_result
#print axioms maximum_result

end FormLang.Architecture.ServicePilotSession
