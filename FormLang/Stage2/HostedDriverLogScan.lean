import FormLang.Stage2.HostedDriverLogCore

/-! Lines 267–298. Both scans run through the first zero. In particular the
lengths handed to the port exclude the terminator, even for an empty path. -/
namespace FormLang.Stage2.HostedDriver
open Artifact (Bytes)

variable {m n : Mem} {p : Nat} {bs : Bytes}

theorem LogPath.move (h : LogPath m p bs) (same : ∀ i, 100000 ≤ i → n i = m i) :
    LogPath n p bs := by
  refine ⟨h.lo, h.hi, h.short, ?_⟩
  have lo := h.lo
  have words := h.words
  clear h
  induction bs generalizing p with
  | nil => rw [HostPath.Through, same p lo]; exact words
  | cons b bs ih =>
    rw [HostPath.Through] at words ⊢
    exact ⟨(same _ lo).trans words.1, words.2.1, ih (by omega) words.2.2⟩

namespace Reporting

private theorem reset (s : St) (a b : Nat) :
    setReg (setReg s R.p a) R.p b = setReg s R.p b := by
  refine NamedScalar.State.ext ?_ rfl
  funext i
  by_cases eq : i = R.p <;> simp [setReg, HostPort.setReg, eq]

/-- Factor the identical checked loop in the two actual code suffixes. -/
private theorem scan (s : St) (loop stop : Label)
    (code : loop.cursor =
      .branch ⟨.load (.reg R.p), .eq, .lit 0⟩ stop.bytes ::
      .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
      .jump loop.bytes :: .label stop.bytes :: stop.cursor)
    (words : HostPath.Through s.mem p bs) (cap : p + bs.length < 33554432) :
    Run loop.cursor (setReg s R.p p) stop.cursor (setReg s R.p (p + bs.length)) [] := by
  induction bs generalizing p with
  | nil =>
    rw [HostPath.Through] at words
    rw [code]
    exact Run.yes (l := stop) (decide_eq_true words) ⟨trivial, cap⟩ trivial Run.refl
  | cons b bs ih =>
    rw [HostPath.Through] at words
    rw [List.length_cons] at cap
    have nz : s.mem p ≠ 0 := fun eq => words.2.1 (UInt8.toNat_inj.mp (words.1.symm.trans eq))
    have read : p < 33554432 := by omega
    have next : p + 1 < 2^64 := by omega
    rw [code, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm p bs.length]
    refine Run.no (decide_eq_false nz) ⟨trivial, read⟩ trivial ?_
    refine Run.assign ⟨trivial, trivial, next⟩ (Run.jump (l := loop) ?_)
    rw [reset]
    exact ih (p := p+1) words.2.2 (by omega)

private def scanned (s : St) (a len : Nat) := setReg (args s a len) R.p (a + len)

private theorem toPort (s : St) (r : Fin 20) (loop stop : Label) (next : Code)
    (code : loop.cursor =
      .branch ⟨.load (.reg R.p), .eq, .lit 0⟩ stop.bytes ::
      .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
      .jump loop.bytes :: .label stop.bytes :: stop.cursor)
    (endCode : stop.cursor =
      .scalar (.store (.lit 9997) (.bin (.reg R.p) .sub (.reg r))) :: next)
    (other : r ≠ R.p) (h : LogPath s.mem (s.regs r) bs) :
    Run (.scalar (.store (.lit 9996) (.reg r)) :: .scalar (.assign R.p (.reg r)) ::
      .label loop.bytes :: loop.cursor) s next (scanned s (s.regs r) bs.length) [] := by
  let t := store s 9996 (s.regs r)
  have path : LogPath t.mem (s.regs r) bs := h.move fun i hi =>
    ite_eq_right (show i ≠ 9996 by omega)
  have walked := scan t loop stop code path.words (by have := h.hi; have := h.short; omega)
  refine Run.slot (Run.assign trivial (Run.label (walked.thenSilent ?_)))
  rw [endCode]
  refine Run.slot (safe := ⟨trivial, trivial⟩) ?_
  let u := setReg t R.p (s.regs r + bs.length)
  have saved : u.regs r = s.regs r := ite_eq_right other
  change Run next (store u 9997 (s.regs r + bs.length - u.regs r)) next _ []
  rw [saved, Nat.add_sub_cancel_left]
  exact Run.refl

private theorem source (s : St) (mode : s.regs R.mode = 3)
    (path : LogPath s.mem (s.regs R.src) bs) :
    let t := scanned s (s.regs R.src) bs.length
    Trace 2 B.after_266 s B.after_277 (store t 9999 2) [event t 2] := by
  let t := scanned s (s.regs R.src) bs.length
  have prep : Run B.after_266 s B.before_277 t [] := by
    have not5 : s.regs R.mode ≠ 5 := by omega
    have not4 : s.regs R.mode ≠ 4 := by omega
    exact Run.no (decide_eq_false not5) trivial trivial
      (Run.no (decide_eq_false not4) trivial trivial
        (toPort s R.src .scan_source .arrow B.before_277 rfl rfl (by decide) path))
  have call : Trace 2 B.before_277 t B.after_277 (store t 9999 2) [event t 2] := issue trivial rfl
  exact (Trace.silent prep (args_frame s _ _)).trans call

private theorem arrow (s : St) :
    Trace 2 B.after_277 s B.destination (store (args s 3001 4) 9999 2) [event (args s 3001 4) 2] := by
  let t := args s 3001 4
  have prep : Run B.after_277 s B.before_280 t [] := Run.slot (Run.slot Run.refl)
  have call : Trace 2 B.before_280 t B.after_280 (store t 9999 2) [event t 2] := issue trivial rfl
  have jump : Run B.after_280 (store t 9999 2) B.destination (store t 9999 2) [] :=
    Run.jump (l := .destination) Run.refl
  exact ((Trace.silent prep (args_frame s _ _)).trans call).trans (Trace.silent jump (.refl _))

private theorem output (s : St) (path : LogPath s.mem (s.regs R.out) bs) :
    let t := scanned s (s.regs R.out) bs.length
    Trace 2 B.destination s B.after_298 (store t 9999 2) [event t 2] := by
  let t := scanned s (s.regs R.out) bs.length
  have prep : Run B.destination s B.before_298 t [] :=
    toPort s R.out .scan_output .show B.before_298 rfl rfl (by decide) path
  have call : Trace 2 B.before_298 t B.after_298 (store t 9999 2) [event t 2] := issue trivial rfl
  exact (Trace.silent prep (args_frame s _ _)).trans call

theorem paths (s : St) {src dst : Bytes} (mode : s.regs R.mode = 3)
    (a : LogPath s.mem (s.regs R.src) src) (b : LogPath s.mem (s.regs R.out) dst) :
    ∃ t es, Trace 2 B.after_266 s B.after_298 t es ∧
      t.regs R.kind = s.regs R.kind ∧ t.regs R.mode = 3 ∧
      es.map logPair = [(s.regs R.src, src.length), (3001, 4), (s.regs R.out, dst.length)] := by
  let t := store (scanned s (s.regs R.src) src.length) 9999 2
  let u := store (args t 3001 4) 9999 2
  have head := (source s mode a).trans (arrow t)
  have saved : LogPath u.mem (u.regs R.out) dst :=
    b.move fun i hi => head.frame i (by unfold LogStable; omega)
  exact ⟨_, _, head.trans (output u saved), rfl, mode, rfl⟩

end Reporting
end FormLang.Stage2.HostedDriver
