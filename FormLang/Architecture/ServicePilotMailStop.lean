import FormLang.Architecture.ServicePilotMailbox
import FormLang.Architecture.ServicePilotMailWindow
import FormLang.Architecture.ServicePilotWireStop

/-! The concrete mailbox at a buffered wire refusal. The comparison window
acknowledges every paid packet. The actual trace omits the final release if
its echo is absent or wrong. This is the same serialized, atomic mailbox as
in `ServicePilotMailWindow`, without resets or intervening writers. -/
namespace FormLang.Architecture.ServicePilotMailStop
open Sys.KService (Response)
open Sys.KServiceABI (Words encode)
open Sys.KServiceMailbox
open Sys.KServiceWindow (Packet Window request ready reply binding)
open Sys.KServiceAckWire (serial echo read_frame echo_exact)
open ServicePilotWireWindow (Bytes)
open ServicePilotWireStop (Reason Cut Refused)

/-- An incomplete body or an oversized header does not reach the mailbox. -/
def trailing : Reason → List Event
  | .missing p | .wrong p _ => [.offer false (.packet p.val p.property),.poll]
  | .short | .oversized => []

def events (w : Words) (c : Cut) := ServicePilotMailWindow.events w c.released ++ trailing c.reason

abbrev start (w : Words) : Device := ⟨w,.empty,.empty⟩
abbrev final (w : Words) (c : Cut) := (events w c).foldl act (start w)

variable {n : Nat} {w : Words} {bs : Bytes} {c : Cut}

theorem paid_le (h : Refused n w bs c) : c.paid.length ≤ n := by
  have one : c.reason.extra.length ≤ 1 := by cases c.reason <;> simp [Reason.extra]
  rw [Cut.paid,List.length_append]
  exact Nat.le_trans (Nat.add_le_add_left one _) h.1

private theorem snoc (k : Nat) (ps : List Packet) (p : Packet) :
    ServicePilotMailWindow.events.go k (ps ++ [p]) = ServicePilotMailWindow.events.go k ps ++
      [.offer false (.packet p.val p.property),.poll,.release false (k-ps.length-1).toUInt8.toUInt64] := by
  induction ps generalizing k with
  | nil => rfl
  | cons q ps ih =>
    simp only [List.cons_append,ServicePilotMailWindow.events.go,List.length_cons,ih]
    rw [Nat.sub_sub k 1 ps.length,Nat.add_comm 1 ps.length]

/-- Completing the paid trace would add only the matching final release,
never another offer or poll. -/
theorem schedule (w : Words) (c : Cut) :
    ServicePilotMailWindow.events w c.paid = events w c ++
      c.reason.extra.map (fun _ => .release false (w.aSlots.toNat-c.paid.length).toUInt8.toUInt64) := by
  unfold events Cut.paid ServicePilotMailWindow.events
  cases c.reason <;> simp [trailing,Reason.extra,snoc,Nat.sub_sub]

private theorem compare (w : Words) (c : Cut) :
    committed (start w) (events w c) = committed (start w) (ServicePilotMailWindow.events w c.paid) ∧
    (final w c).words = ((ServicePilotMailWindow.events w c.paid).foldl act (start w)).words := by
  rw [schedule,ServicePilotMailbox.log_append,List.foldl_append]
  unfold final
  generalize (events w c).foldl act (start w) = d
  have keep (k : UInt64) : (act d (.release false k)).words = d.words := by
    cases seen : Sys.KServiceMailbox.read d false with
    | none => simp [act,ack,seen]
    | some v => by_cases eq : k = v.1 <;> simp [act,ack,seen,eq,put]
  have silent (k : UInt64) : committed d [.release false k] = [] := rfl
  have idle : committed d [] = [] := rfl
  cases c.reason <;> simp [Reason.extra,idle,silent,keep]

/-- The outstanding payload is the exact final tagged receipt, including for
rejected packets. The byte on the wire identifies the retained credit. -/
def Awaiting (d : Device) (rs : List (Nat × Response)) : Prop :=
  ∃ r, rs = [(0,r)] ∧ d.a = .ready (encode r) ∧ d.b = .empty ∧
    Sys.KServiceMailbox.read d false = some (d.words.aSlots,encode r) ∧
    d.words.aSlots.toUInt8.toUInt64 = d.words.aSlots ∧
    serial d false = some (reply r d.words.aSlots.toUInt8)

def AtCut (why : Reason) (d : Device) (rs : List (Nat × Response)) : Prop :=
  match why with
  | .short | .oversized => rs = [] ∧ d.a = .empty ∧ d.b = .empty
  | .missing _ => Awaiting d rs
  | .wrong _ e => Awaiting d rs ∧ e ≠ d.words.aSlots.toUInt8 ∧ echo d false e = none ∧
      act d (.release false e.toUInt64) = d

private theorem awaiting {t p rs u} (last : Window t [p] rs u) : Awaiting (ready t p) rs := by
  cases last with
  | @cons _ _ r _ _ _ _ out released rest =>
    cases rest
    rw [binding out,ite_eq_left rfl] at released
    generalize ready t p = d at out released ⊢
    obtain ⟨v,a,b⟩ := d
    change some (Device.mk v .empty b) = some ⟨u,.empty,.empty⟩ at released
    cases released
    have seen : Sys.KServiceMailbox.read ⟨u,a,.empty⟩ false =
        some (u.aSlots.toUInt8.toUInt64,encode r) := read_frame out
    cases a <;> simp [Sys.KServiceMailbox.read,slot] at seen
    rw [seen.2] at out ⊢
    exact ⟨r,rfl,rfl,rfl,rfl,seen.1.symm,out⟩

private theorem atCut {t tail why rs u} (fail : Reason.atEnd t tail why)
    (last : Window t why.extra rs u) : AtCut why ((trailing why).foldl act (start t)) rs := by
  cases why with
  | short | oversized => cases last; exact ⟨rfl,rfl,rfl⟩
  | missing p => exact awaiting last
  | wrong p e =>
    change AtCut (.wrong p e) (ready t p) rs
    have bad : echo (ready t p) false e = none := fail.2
    have held := awaiting (p := p) last
    refine ⟨held,?_,bad,?_⟩
    · obtain ⟨_,_,_,_,_,_,out⟩ := held
      intro same
      rw [echo_exact out,ite_eq_left same] at bad
      contradiction
    · unfold echo at bad
      rw [act,bad]; rfl

structure Result (n : Nat) (w : Words) (c : Cut) : Prop where
  bound : c.paid.length ≤ n
  log : committed (start w) (events w c) = committed (start w) (ServicePilotMailWindow.events w c.paid)
  calls : ServicePilotMailbox.calls (start w) (events w c) =
    ServicePilotMailbox.calls (start w) (ServicePilotMailWindow.events w c.paid)
  replies : ServicePilotMailbox.replies (start w) (events w c) =
    ServicePilotMailbox.replies (start w) (ServicePilotMailWindow.events w c.paid)
  words : (final w c).words = ((ServicePilotMailWindow.events w c.paid).foldl act (start w)).words
  frames : committedFrames (start w) (events w c) = c.paid.map request
  slots : (final w c).words.slots.toNat + c.paid.length = w.slots.toNat
  credit : (final w c).words.aSlots.toNat + c.paid.length = w.aSlots.toNat
  peer : (final w c).words.bSlots = w.bSlots
  fuel : ServicePilotMailbox.fuel (final w c) +
    ServicePilotHistory.bytes (ServicePilotMailbox.calls (start w) (events w c)) =
      ServicePilotMailbox.fuel (start w)
  state : AtCut c.reason (final w c) ((committedReceipts (start w) (events w c)).drop c.released.length)

/-- A refused exchange spends exactly its paid prefix. In particular a bad
or missing echo leaves the final receipt readable without undoing its debit. -/
theorem realizes (h : Refused n w bs c) (room : n ≤ w.slots.toNat)
    (credit : n ≤ w.aSlots.toNat) (small : w.aSlots.toNat ≤ 256) : Result n w c := by
  have bound := paid_le h
  have g := Nat.le_trans bound room
  have a := Nat.le_trans bound credit
  obtain ⟨rs,u,win,_,slots,localCost,peer⟩ := Sys.KServiceWindow.complete w c.paid g a small
  obtain ⟨done,frames,receipts⟩ := ServicePilotMailWindow.realizes win g a small
  obtain ⟨log,words⟩ := compare w c
  have retained : (final w c).words = u := words.trans (congrArg Device.words done)
  refine ⟨bound,log,?_,?_,words,?_,?_,?_,?_,(ServicePilotMailbox.debit _ _).1,?_⟩
  · rw [ServicePilotMailbox.calls,ServicePilotMailbox.selected,log]; rfl
  · rw [ServicePilotMailbox.replies,ServicePilotMailbox.selected,log]; rfl
  · rw [committedFrames,log]; exact frames
  · rw [retained]; exact slots
  · rw [retained]; exact localCost
  · rw [retained]; exact peer
  · obtain ⟨lt,_,t,tail,front,_,fail⟩ := h
    obtain ⟨_,left,right⟩ := win.cut c.released.length
    rw [Cut.paid,List.take_left] at left
    rw [Cut.paid,List.drop_left] at right
    obtain ⟨_,rfl⟩ := front.unique left
    have prefixDone := (ServicePilotMailWindow.realizes front
      (Nat.le_trans (Nat.le_of_lt lt) room) (Nat.le_trans (Nat.le_of_lt lt) credit) small).1
    have actual : committedReceipts (start w) (events w c) = rs := by
      rw [committedReceipts,log]; exact receipts
    rw [actual,final,events,List.foldl_append,prefixDone]
    exact atCut fail right

/- Regression: neither frame failure introduces even an idle poll. -/
example (w : Words) (ps : List Packet) :
    events w ⟨ps,.short⟩ = ServicePilotMailWindow.events w ps ∧
    events w ⟨ps,.oversized⟩ = ServicePilotMailWindow.events w ps := by
  simp [events,trailing]

/- At the initial credit limit, a missing echo and an incorrect zero echo
both leave ticket 255 readable, with the only global slot and fuel spent. -/
example :
    let w : Words := ⟨1,256,0,0,1,0,0,false⟩
    let p : Packet := ⟨Sys.KService.Wire.encode ⟨0,0,41,[1],false⟩,by decide⟩
    let frame := ServicePilotWireWindow.framed p
    let d := final w ⟨[],.wrong p 0⟩
    ServicePilotWireStop.stop 1 w frame = some ⟨[],.missing p⟩ ∧
    ServicePilotWireStop.stop 1 w (frame ++ [0]) = some ⟨[],.wrong p 0⟩ ∧
    d = final w ⟨[],.missing p⟩ ∧ d.words = ⟨0,255,0,1,0,0,0,true⟩ ∧
    Sys.KServiceMailbox.read d false = some (255,encode (.result 42)) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms paid_le
#print axioms schedule
#print axioms realizes

end FormLang.Architecture.ServicePilotMailStop
