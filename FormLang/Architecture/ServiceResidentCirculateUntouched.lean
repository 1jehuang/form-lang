import FormLang.Architecture.ServiceResidentCirculateBatch
import FormLang.Architecture.ServiceResidentCirculateOwners
import FormLang.Architecture.ServiceResidentCirculateHistory
import FormLang.Architecture.ServiceResidentCirculateIndex
import FormLang.Architecture.ServiceResidentCirculateFrame

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}

open Sys.KResident (owned observation)

theorem BatchRun.balance (p : BatchRun ram origin h f i count bank s u w b j y v rows out)
    {idx : Nat} {row : Row} (ix : rows[idx]? = some row) :
    row.entry.frame.owner < 16 ∧ Admission.account Admission.bankLayout row.sel
      row.entry.frame.owner = bank row.entry.frame.owner := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp ix
  let idOf := fun r : Row => r.entry.frame.owner
  have enabled := p.owners.2.2 _ (List.mem_map.mpr ⟨row, List.mem_of_getElem? ix, rfl⟩)
  have bound : row.entry.frame.owner < 16 := List.mem_range.mp (List.mem_filter.mp enabled).1
  have nd : ((rows.take idx).map idOf ++ (rows.drop idx).map idOf).Nodup := by
    rw [← List.map_append, List.take_append_drop]
    exact p.owners.2.1
  have empty : owned row.entry.frame.owner ((rows.take idx).map Row.entry) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    have mem : row ∈ rows.drop idx := by rw [List.drop_eq_getElem_cons lt, eq]; simp
    exact fun h => (List.pairwise_append.mp nd).2.2 _ (List.mem_map_of_mem hr) _
      (List.mem_map_of_mem mem) (eq_of_beq h).symm
  have hist := (p.path.atBank ix).1
  have pref := congrArg (List.take idx) p.path.prefix.1
  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt lt), ← List.map_take] at pref
  rw [← pref] at hist
  have same := hist.noninterference (History.nil 0 bank) (i := row.entry.frame.owner)
    (Repeat.account i count bank bound)
    (by rw [empty]; rfl)
  obtain ⟨t, a⟩ := (p.path.atIndex ix).2
  refine ⟨bound, ((a.before.picked a.scan.pick).live.held _ bound).trans ?_⟩
  rw [← a.source]
  exact congrArg Prod.snd same

#print axioms BatchRun.balance

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
