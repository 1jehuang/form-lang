import FormLang.Architecture.ServiceResidentRosterJoint
import FormLang.Architecture.ServiceResidentReuseLedger
import FormLang.Architecture.ServiceResidentReuseGap

/-! Two private predictor visits, captured before STOP, paired with the
public UART through the lost ACK and the completed restart respectively.
The test supervisor supplies the principal-to-slot mapping and frozen clock. -/
open FormLang.Sys.KResident
open FormLang.Architecture.ServiceResident
open FormLang.Architecture.ServiceResident.Grant.Restart

private def require (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError label)

private def wire (v : Visit) (complete : Bool) (rx tx : Bytes) : Bool := Id.run do
  let [t] := v.turns | return false
  let some h := Stream.header? v.header | return false
  let some tr := Stream.predict? v.header [t.data] [0,0] | return false
  let n := if complete then 2 else 1
  -- Header.ready already includes the FORM16 greeting.
  let expected := if complete then tr.input else v.header ++ t.data
  let output := if complete then tr.output else tr.output.take (h.ready.length + 35)
  unless rx == expected && tx == output do return false
  let issued := Charge.ledger rx
  return tr.entries.length == 2 && issued.map (·.frame.owner) == [0,1].take n &&
    issued.flatMap (Entry.bytes h.nonce) == (tx.drop h.ready.length).take (35*n)

private def checkRoster (x y firstRx secondRx : Bytes) (seed first other last finalB : Rate.Snapshot) : IO Unit := do
  let seats := [(0,42),(1,93)]
  let rotated := [(0,93),(1,42)]
  let some b := Roster.read? seats 1 x | throw (IO.userError "first roster capture")
  let some c := Roster.read? rotated 1 y | throw (IO.userError "second roster capture")
  let a : Roster.Directory := fun p => if p = 42 ∨ p = 93 then some seed else none
  let balances := fun (d : Roster.Directory) l r =>
    (d 42).any (same l) && (d 93).any (same r)
  let some seen := b.apply? a | throw (IO.userError "first roster approval")
  require "first roster balances" (balances seen first other)
  let events := [Roster.Event.boot b, .boot c]
  require "joint roster replay" ((Roster.run a events).any fun d => balances d last finalB && (d 94).isNone)
  -- Project one common pair of received prefixes, not the complete forecasts.
  let paid := Charge.ledger firstRx
  let recovered := Charge.ledger secondRx
  let cuts := [paid, recovered]
  let issued := fun p => (Roster.history p events cuts).map fun e => (e.frame.owner, e.charge, e.post.epoch)
  require "joint pre-ACK and restart attribution" (issued 42 == [(0,1,1),(1,2,2)] &&
    issued 93 == [(0,1,2)] && (issued 94).isEmpty)
  -- A third, unseated principal can have a separate abandoned reservation.
  -- This is a synthetic checkpoint, not another observed publication.
  let extra : Roster.Directory := fun p => if p = 94 then some seed else a p
  let packet := FormLang.Sys.KService.Wire.encode ⟨0,0,41,[1],false⟩
  let gap := fun db => Roster.Event.gap 94 ⟨packet,123,true,db⟩
  let between := fun db => [Roster.Event.boot b, gap db, .boot c]
  require "unseated preservation" ((Roster.run extra events).any fun d => (d 94).any (same seed))
  let some endBook := Roster.run extra (between first) | throw (IO.userError "joint gap replay")
  require "joint gap debit" (balances endBook last finalB && (endBook 94).any (same first))
  let predict := fun (v : Roster.Boot) => Stream.predict? v.header (v.turns.map Review.Exchange.data) [0,0]
  let some left := predict b | throw (IO.userError "first forecast")
  let some right := predict c | throw (IO.userError "second forecast")
  let withGap := [paid, [], recovered]
  let absent := (Roster.missed [left.entries,[],right.entries] withGap).flatten
  require "missed pre-ACK cancellation" (
    absent.map (fun e => (e.frame.owner,e.charge,e.post.epoch)) == [(1,0,1)])
  let ps := Roster.principals (between first)
  let gaps := Roster.abandoned extra (between first) ps
  let bill := (withGap.flatten.map Entry.charge).sum + (absent.map Entry.charge).sum +
    (gaps.map (fun j => FormLang.Sys.KServiceRecovery.price j.q)).sum
  require "joint totals including synthetic gap" (ps.length == 3 && gaps.length == 1 && bill == 5 &&
    bill + Roster.balance endBook ps == Roster.balance extra ps &&
    Roster.epochs extra ps + withGap.flatten.length + absent.length + gaps.length == Roster.epochs endBook ps)
  require "unknown or stale gap" ((Roster.run a (between first)).isNone &&
    (Roster.run extra (between seed)).isNone)
  -- Equal seeds cannot authenticate supplied labels: swapping them swaps the fuel debit.
  let relabel := fun s => ({b with seats := s} : Roster.Boot).apply? a
  require "ambiguous first assignment" ((relabel rotated).any fun d => balances d other first)
  require "wrong second assignment" ((({c with seats := seats} : Roster.Boot).apply? seen).isNone)
  require "duplicate principal" (relabel [(0,42),(1,42)]).isNone
  require "missing slot" (relabel [(0,42)]).isNone
  require "duplicate slot" (relabel [(0,42),(0,93)]).isNone
  require "wrong slot order" (relabel [(1,93),(0,42)]).isNone
  require "unknown payer" (relabel [(0,42),(1,94)]).isNone
  require "stale roster" (b.apply? seen).isNone

#print axioms checkRoster

private def check (x y firstRx firstTx secondRx secondTx : Bytes) : IO Unit := do
  let some a := visit? 0 1 x | throw (IO.userError "A: first boot")
  let some b := visit? 1 1 x | throw (IO.userError "B: first boot")
  let some a' := visit? 1 1 y | throw (IO.userError "A: second boot")
  let some b' := visit? 0 1 y | throw (IO.userError "B: second boot")
  let seed : Rate.Snapshot := ⟨⟨0,8⟩,none⟩
  let snap := fun epoch fuel tokens =>
    (⟨⟨epoch,fuel⟩,some ⟨123,tokens * Rate.period⟩⟩ : Rate.Snapshot)
  let first := snap 1 7 7
  let last := snap 2 5 6
  checkRoster x y firstRx secondRx seed first (snap 1 8 7) last (snap 2 7 6)
  require "first approved balances" ((a.run seed).any (same first) &&
    (b.run seed).any (same (snap 1 8 7)))
  require "reordered A and B" ((replay 42 seed [.boot a,.boot a']).any (same last) &&
    (replay 93 seed [.boot b,.boot b']).any (same (snap 2 7 6)))
  for (v,complete,rx,tx) in [(a,false,firstRx,firstTx),(a',true,secondRx,secondTx)] do
    require s!"public restart wire (complete={complete})" (wire v complete rx tx)
    require "public truncation" (!wire v complete rx.dropLast tx && !wire v complete rx tx.dropLast)
    -- First argument after mask, length, epoch and flag; first balance
    -- after the 20-byte greeting/READY and 27-byte record prefix.
    require "public argument mutation" (!wire v complete (rx.modify (v.header.length+13) (· ^^^ 1)) tx)
    require "public fuel mutation" (!wire v complete rx (tx.modify (20+27) (· ^^^ 1)))
  -- Diagnostic forecasts only. The first boot lost its ACK, so these
  -- predictor bytes do not establish actual approvals or deliveries.
  let rows := fun ps => (Reuse.ledger ps).map fun es =>
    es.map fun e => (e.frame.owner, e.charge, e.post.epoch)
  require "rotated forecast ledgers" (
    rows [.boot a,.boot a'] == some [(0,1,1),(1,2,2)] &&
    rows [.boot b,.boot b'] == some [(1,0,1),(0,1,2)])
  require "slot or epoch reuse" ((replay 42 seed [.boot a,.boot b']).isNone &&
    (replay 42 seed [.boot a,.boot a]).isNone && (({a' with slot := 2} : Visit).run first).isNone)
  require "bucket continuity" ((a'.run {first with bucket := none}).isNone &&
    (a'.run (snap 1 7 8)).isNone &&
    (a'.run {first with bucket := some ⟨122,7 * Rate.period⟩}).isNone)
  require "exact framing" ((visit? 0 1 (x ++ [0])).isNone &&
    (visit? 0 1 y.dropLast).isNone && (visit? 0 0 x).isNone && (visit? 0 2 y).isNone)
  let [t] := a'.turns | throw (IO.userError "expected one exchange")
  let changed := {a' with turns := [{t with retained := t.retained ++ [0]}]}
  require "retained batch mutation" ((changed.run first).isNone)
  -- The lost publication case is a separate synthetic cut, not another
  -- physical observation. A durable but unpublished debit is still spent.
  let packet := FormLang.Sys.KService.Wire.encode ⟨0,0,41,[1],false⟩
  let cut := fun settled db => Part.gap ⟨packet,123,settled,db⟩
  for settled in [false,true] do
    let ps := [cut settled first,.boot a']
    let lost := Reuse.abandoned 42 seed ps
    require s!"synthetic gap replay (settled={settled})" ((replay 42 seed ps).any (same last))
    -- The forecast names the new slot. Lost.action decodes the unsent job
    -- under the durable principal, not either of the guest slot numbers.
    require "gap forecast" (rows ps == some [(1,2,2)])
    require "gap principal debit" (
      (lost.map fun j => (j.q.owner, FormLang.Sys.KServiceRecovery.price j.q, j.after.epoch)) ==
        [(42,1,1)])
    require "gap publication" ((omissions 42 seed ps).length == (if settled then 0 else 1))
  require "unpublished reservation" ((replay 42 seed [cut false first,.boot a']).any (same last) &&
    (replay 42 seed [cut false seed,.boot a]).any (same first) &&
    (replay 42 seed [cut true seed]).isNone &&
    (replay 42 seed [cut false (snap 1 6 7)]).isNone &&
    (replay 42 seed [cut false (snap 1 7 8)]).isNone)
  IO.println "PASS: pre-ACK and recovered UART ledgers, reordered restart, exact balances, replay, slot, bucket, framing and loss controls"

#print axioms check

def main (args : List String) : IO Unit := do
  let [left,right,firstRx,firstTx,secondRx,secondTx] := args
    | throw (IO.userError "expected left right firstRx firstTx secondRx secondTx")
  let read := fun path => return (← IO.FS.readBinFile path).data.toList
  check (← read left) (← read right) (← read firstRx) (← read firstTx)
    (← read secondRx) (← read secondTx)
