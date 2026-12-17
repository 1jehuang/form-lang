import FormLang.Architecture.ServiceResidentRejoinAgenda

namespace FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
open Backend.X64
open Sys.KService (Bank Request)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServicePilotRestoreRaw (raw)
open Preemption (Device)
open Fence (Outside Probes)
open Interrupt (Mark Visit)
open Burst (put)
open Sys.KResident (History)
variable {ram : Bytes} {origin : XSt} {hdr : Sys.KResident.Header} {f : Controller.Inputs}
  {st d : ServicePilotWirePoll.Status} {i n k : Nat} {bank : Bank} {tail : List Entry}
  {row : Circulate.Row} {rows : List Circulate.Row} {dst : Circulate.End}

theorem retained {x io}
    (run : Circulate.Chain ram origin hdr f st d row.entry.number row.report.after tail false x io rows dst)
    (lt : row.entry.frame.owner < 16) (off : ∀ e ∈ tail, row.entry.frame.owner ≠ e.frame.owner)
    {other} (hit : rows[k]? = some other) :
    other.entry.frame.owner ≠ row.entry.frame.owner ∧
    Admission.account Admission.bankLayout other.sel row.entry.frame.owner = row.report.after row.entry.frame.owner ∧
    Admission.account Admission.bankLayout other.report.pub row.entry.frame.owner = row.report.after row.entry.frame.owner := by
  obtain ⟨mem, _, a⟩ := run.atIndex hit
  have ne := off _ (List.mem_of_getElem? mem)
  obtain ⟨hist, step⟩ := run.atBank hit
  have empty : Sys.KResident.owned row.entry.frame.owner (tail.take k) = [] := by
    apply List.filter_eq_nil_iff.mpr
    exact fun e he h => off e (List.mem_of_mem_take he) (eq_of_beq h)
  have same := hist.noninterference (History.nil 0 row.report.after)
    (i := row.entry.frame.owner) rfl (by rw [empty]; rfl)
  have before : other.report.before row.entry.frame.owner = row.report.after row.entry.frame.owner :=
    congrArg Prod.snd same
  refine ⟨Ne.symm ne, ((a.before.picked a.scan.pick).live.held _ lt).trans ?_,
    (a.job.source.accounts _ lt).trans (Eq.trans ?_ before)⟩
  · rwa [← a.source]
  · suffices ∀ {s f r t i}, Sys.KServiceSession.Step s f r t → i ≠ f.owner → t i = s i from
      this step ne
    intro s f r t i h diff
    cases h with
    | malformed => rfl
    | decoded ok _ => simp [Sys.KTrace.update, (Sys.KServiceSession.Frame.bounds ok).1, diff]

#print axioms retained

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
