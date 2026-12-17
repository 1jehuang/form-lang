import FormLang.Architecture.ServiceResidentCustodySupply

namespace FormLang.Architecture.ServiceResidentWitnessElf.Custody
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident
open Sys.KResident.Review (Book Exchange Approved start? start_iff view)
open Sys.KResident.Rate (Snapshot Record)
open Sys.KServiceRecovery (Job)
open ServiceResident
open ServiceResident.Grant (Verified offered)
open ServiceResident.Grant.Restart (Part Visit Lost Linked Audit replay Charged)
open ServiceResidentBus (Pulse ticks)
open Circulate (Row End)
open Roundtrip (Leg Result)

private theorem allGranted {xs} (h : Grant.AllPaid xs) :
    xs.filterMap Grant.Restart.paid = xs.filterMap Grant.granted := by
  induction h with
  | nil => rfl
  | cons _ ih => simp only [List.filterMap_cons, Grant.Restart.paid, Grant.granted, ih]

theorem booked {p a z xs} {b : Visit} (r : b.Booked p a z xs) :
    ∃ tape, Stream.predict? b.header (b.turns.map Exchange.data) [0,0] = some tape ∧
      (Stopped b tape ∨ Complete b tape) ∧
      a.account.epoch + (owned b.slot tape.entries).length = z.account.epoch ∧
      ((owned b.slot tape.entries).map Entry.charge).sum + z.account.fuel = a.account.fuel := by
  obtain ⟨h,m,w,n,bs,t,start,here,_,rfl,v,tr,all,frames⟩ := r
  have cast := v.forecast
  rw [← (start_iff.mp start).2.1] at cast
  have count := congrArg List.length (Grant.Restart.tickets tr)
  rw [List.length_map, allGranted all, List.length_range'] at count
  rw [← Grant.owners v.run b.slot] at frames
  have len := congrArg List.length frames
  simp only [List.length_map] at len
  have epoch := tr.meter.2.1
  rw [← count, len] at epoch
  refine ⟨t,cast,?_,epoch.symm,?_⟩
  · cases bs with
    | cons first rest => exact .inr (complete start v)
    | nil =>
      refine .inl ⟨by simpa using v.order, ?_, ?_⟩
      · suffices ∀ {i o es}, Sys.KResident.Session i o h [] es w → es = [] from this v.run
        intro i o es s
        cases s with
        | run _ trace => cases trace; rfl
      intro ram cpu plan ie tail irq
      obtain ⟨x,boot⟩ := Startup.boot ram cpu plan
      obtain ⟨q,r,replies,ok⟩ := (empty (b := b) v boot ie tail irq).2.2
      exact ⟨x,q,r,replies,boot,ok⟩
  · obtain ⟨log,trace,_,pick⟩ := Grant.Restart.rows v p b.slot
    rw [(Grant.Restart.recovered start here).2.1] at trace
    obtain ⟨js,rest,split,rows⟩ := pick t.entries ⟨[],(List.append_nil _).symm⟩
    have link : Linked p a log (view n b.slot) (owned b.slot t.entries) :=
      ⟨trace,js,split.symm ▸ List.sublist_append_left js rest,rows⟩
    obtain ⟨absent,_,steps,fuel⟩ := link.loss
    rw [← epoch] at steps
    have gone : absent = [] := List.length_eq_zero_iff.mp (Nat.add_left_cancel steps)
    simpa [gone] using fuel

#print axioms booked

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
