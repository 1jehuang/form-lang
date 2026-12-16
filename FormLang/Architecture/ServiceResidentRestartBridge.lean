import FormLang.Architecture.ServiceResidentRestartDefs
import FormLang.Architecture.ServiceResidentRestartNoReplay

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident Sys.KResident.Review
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

/-- One stale frame for the projected principal rules out a true verdict
for the entire next turn, regardless of the submitted settlement rows. -/
theorem replay_denied {p a xs z j} (tr : Rate.Trace p a xs z) (mem : j ∈ xs.filterMap paid)
    {h : Header} {m : Book} {i : Nat} {s : State} {d : Bytes} {t : Turn}
    {retained rows : Bytes} {n : Book} {b : Batch} {f : Frame} {q : Request}
    (here : m.lookup i = some z) (packet : f ∈ b.submitted) (lane : f.owner = i)
    (read : f.decode = some q) (old : q.epoch ≤ j.q.epoch)
    (turn : Stream.step? h s d = some (.turn t))
    (batch : readBatch h s retained = some (b, [])) :
    confirm? h s m d retained rows ≠ some (n, true) := by
  intro ok
  obtain ⟨c, _, valid, body, copy, _, _, applied⟩ :=
    Review.round (a := ⟨d, retained, rows⟩) turn ok
  have parsed : readBatch h s retained = some (c, []) :=
    readBatch_iff.mpr ⟨valid, by simpa using copy.trans body⟩
  rw [batch] at parsed
  cases parsed
  have unique : (b.submitted.map Frame.owner).Nodup := by
    rw [Batch.submitted, List.map_map]
    change (b.packets.map Prod.fst).Nodup
    rw [valid.ids]
    exact List.filter_sublist.nodup List.nodup_range
  have debit := (Review.apply_at applied unique packet).2
  have current : view m f.owner = z := by simp [view, lane, here]
  rw [current] at debit
  exact (stale tr mem read old 0).2 _ debit

#print axioms replay_denied
end FormLang.Architecture.ServiceResident.Grant.Restart
