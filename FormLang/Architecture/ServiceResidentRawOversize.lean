import FormLang.Architecture.ServiceResidentRawBatch
import FormLang.Architecture.ServiceResidentAbortHeader

namespace FormLang.Architecture.ServiceResident.Raw
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open ServicePilotLiveDecode (bytes)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {x y : XSt} {f : Controller.Inputs} {h : Header}
  {input output : Bytes} {bs : List Batch} {rs : List Round} {es : List Entry}
  {s : State} {k : Nat} {m : Nat} {ps : List (Nat × Bytes)} {lane len : Nat}

private theorem packetBytes (sizes : ∀ p ∈ ps, p.2.length ≤ 268) :
    (ps.flatMap fun p => putPacket p.2).length ≤ 270 * ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have head := sizes p (by simp)
    have tail := ih fun q hq => sizes q (List.mem_cons_of_mem _ hq)
    simp only [List.flatMap_cons, putPacket, List.length_append, putLE_length,
      List.length_cons, Nat.mul_succ] at tail ⊢
    omega

theorem Oversize.bounds (bad : Oversize h m ps lane len) :
    lane < 16 ∧ ps.length < 16 ∧ (body m ps len).length ≤ 4054 := by
  obtain ⟨tail, rows⟩ := bad.rows
  have id : lane ∈ owners m := by simp [rows]
  have limit : (owners m).length ≤ 16 := by
    simpa [owners] using (List.filter_sublist (l := List.range 16)
      (p := fun i => Sys.KReady.Progress.maskFlag m i != 0)).length_le
  rw [rows, List.length_append, List.length_map, List.length_cons] at limit
  refine ⟨List.mem_range.mp (List.mem_filter.mp id).1, by omega, ?_⟩
  have size := packetBytes bad.sizes
  simp only [body, Batch.bytes, List.length_append, putLE_length]
  omega

/-- Only the projected writes and the failure return are modeled here. -/
private theorem refusal (p : Online ram x f h input output bs rs es s y k) {z : XSt}
    (frame : z.r = y.r ∧ ∀ a, (a < 0x11afc8 ∨ 0x11afd0 ≤ a) →
      (a < 0x11c100 ∨ 0x11d1f0 ≤ a) → (a < 0x600000 ∨ 0x601000 ≤ a) →
      z.m.mem a = y.m.mem a) : Abort.Shutdown x y z (z.set 1 0) := by
  obtain ⟨regs, mem⟩ := frame
  have saved := p.close.saved.transport fun a lo hi => mem a (by omega) (by omega) (by omega)
  have live := p.close.run.live
  refine Abort.shutdown_of_post saved (Return.failed (by rw [regs]; exact live.sp) saved.ra) ?_ live.terminal.after
  funext a
  rw [ServiceResidentWipe.exact Return.wipeCode, ServiceResidentWipe.exact Return.wipeCode]
  split
  · rfl
  · next h =>
      unfold ServiceResidentWipe.Written ServiceResidentWipe.Scanned at h
      simp only [bytes, Scrub.Low.byte, mem (cell a) (by unfold cell; omega)
        (by unfold cell; omega) (by unfold cell; omega)]

theorem denied (p : Online ram x f h input output bs rs es s y k) (m n : Nat) :
    let z := Abort.staged y ⟨m,[]⟩ n
    Abort.Shutdown x y z (z.set 1 0) :=
  refusal p (Abort.staged_bounded ⟨m,[]⟩ (by simp) y n)

theorem over (p : Online ram x f h input output bs rs es s y k)
    (bad : Oversize h m ps lane len) (n : Nat) :
    let z := Abort.excessive y m ps lane len n
    Abort.Shutdown x y z (z.set 1 0) := by
  refine refusal p (Abort.excessive_frame y m ps lane len n bad.bounds.1 ?_)
  intro q hq
  obtain ⟨tail, rows⟩ := bad.rows
  have id : q.1 ∈ owners m := by
    rw [rows]
    exact List.mem_append_left _ (List.mem_map_of_mem hq)
  exact ⟨List.mem_range.mp (List.mem_filter.mp id).1, bad.sizes q hq⟩

#print axioms Oversize.bounds
#print axioms denied
#print axioms over
end FormLang.Architecture.ServiceResident.Raw
