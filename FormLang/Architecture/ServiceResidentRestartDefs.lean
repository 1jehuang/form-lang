import FormLang.Architecture.ServiceResidentRestartRelabel
import FormLang.Architecture.ServiceResidentRestartLookup
import FormLang.Architecture.ServiceResidentRestartReadback
import FormLang.Architecture.ServiceResidentRestartApproval
import FormLang.Architecture.ServiceResidentRestartReplies
import FormLang.Architecture.ServiceResidentRestartWindow

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident Sys.KResident.Review
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

/-- The private predictor inputs for one VM. Which slot is the principal's
is supplied by the authenticated supervisor, not inferred from the bytes. -/
structure Visit where
  slot : Nat
  header : Bytes
  initial : Bytes
  turns : List Exchange

/-- A reservation on the abandoned path, before a checked guest batch.
For an unsettled publication the recovered row can be either protected
endpoint. After settlement only the committed successor is allowed. -/
structure Lost where
  packet : Bytes
  atTime : Int
  settled : Bool
  db : Snapshot

inductive Part where
  | boot (b : Visit)
  | gap (g : Lost)

def same (s t : Snapshot) : Bool := decide (s.account = t.account ∧ s.bucket = t.bucket)

theorem same_iff (s t : Snapshot) : same s t = true ↔ s = t := by
  cases s; cases t; simp [same]

/-- Never treat view's default value as a recovered slot. -/
def Visit.run (b : Visit) (a : Snapshot) : Option Snapshot := do
  let (h,m) ← start? b.header b.initial
  let s ← m.lookup b.slot
  if same s a then
    let (_,n) ← check h h.start m b.turns
    n.lookup b.slot
  else none

/-- A full replay projects a single serialized principal. Timestamps and
protected snapshot endpoints are external evidence. -/
def Lost.run (g : Lost) (p : Nat) (a : Snapshot) : Option Snapshot :=
  let u := (Rate.reserve a ⟨p,g.packet⟩ g.atTime).2
  if same g.db u || (!g.settled && same g.db a) then some g.db else none

def advance (p : Nat) (a : Snapshot) : Part → Option Snapshot
  | .boot b => b.run a
  | .gap g => g.run p a

def replay (p : Nat) (a : Snapshot) (ps : List Part) := ps.foldlM (advance p) a

/-- Responses of charged entries only, not evidence of delivery. A
slot can change between VMs, but only its owner tag is rewritten. -/
structure Rows (p : Nat) (es : List Entry) (js : List Job) : Prop where
  packets : es.map (fun e => frame p e.frame) = js.map Job.f
  results : es.map Entry.response = js.map answer
  balances : es.map Entry.post = js.map Job.after
  charges : es.map Entry.charge = js.map (fun j => price j.q)
  spent : (es.map fun e => Sys.KServiceLedger.tickets e.response).sum = es.length

structure Linked (p : Nat) (a : Snapshot) (xs : List Record) (z : Snapshot)
    (es : List Entry) : Prop where
  trace : Rate.Trace p a xs z
  selected : ∃ js, js.Sublist (xs.filterMap granted) ∧ Rows p es js

#print axioms same_iff
#print axioms replay

end FormLang.Architecture.ServiceResident.Grant.Restart
