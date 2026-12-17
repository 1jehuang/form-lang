import FormLang.Stage2.HostedDriverLogScan
import FormLang.Stage2.HostedDriverLogDecimal

/-! Complete ordinary slot-22 control after publication. This is a checked
named path with exact, ordered argument pairs. It does not posit a Linux
write, the contents of the two literal table entries or a compiler theorem. -/
namespace FormLang.Stage2.HostedDriver
open Artifact (Bytes)

namespace Reporting

private def sent (s : St) (a n : Nat) := store (args s a n) 9999 2

private theorem send {p q : Code} {s : St} {a n : Nat}
    (prep : Run p s (.scalar (.store (.lit 9999) (.lit 2)) :: q) (args s a n) []) :
    Trace 2 p s q (sent s a n) [event (args s a n) 2] :=
  (Trace.silent prep (args_frame s a n)).trans (issue trivial rfl)

private theorem kind_entry (s : St) (kind : s.regs R.kind = 1) :
    Run B.after_330 s B.before_333 (args s (s.mem 1010) (s.mem 2010)) [] := by
  refine Run.slot (safe := ⟨⟨trivial, trivial, show 1009 + s.regs R.kind < 2^64 by omega⟩,
    show 1009 + s.regs R.kind < 33554432 by omega⟩) ?_
  refine Run.slot (safe := ⟨⟨trivial, trivial, show 2009 + s.regs R.kind < 2^64 by omega⟩,
    show 2009 + s.regs R.kind < 33554432 by omega⟩) ?_
  let a := s.mem (1009 + s.regs R.kind)
  change Run B.before_333 (args s a (Isa.upd s.mem 9996 a (2009 + s.regs R.kind))) _ _ []
  unfold a
  rw [kind]
  exact Run.refl

/-- The last four packets use the selected ELF literal, a space, the closing
literal and newline. Their descriptors are read from current RAM, not from
an assumed string table or a list of abstract actions. -/
theorem suffix (s : St) (kind : s.regs R.kind = 1) :
    ∃ t es, Trace 2 B.after_330 s B.halt t es ∧
      es.map logPair = [(s.mem 1010, s.mem 2010), (3001, 1), (s.mem 1141, s.mem 2141), (3000, 1)] := by
  let a := sent s (s.mem 1010) (s.mem 2010)
  let b := sent a 3001 1
  let c := sent b (b.mem 1141) (b.mem 2141)
  let d := sent c 3000 1
  have first : Trace 2 B.after_330 s B.after_333 a [event (args s (s.mem 1010) (s.mem 2010)) 2] :=
    send (kind_entry s kind)
  have space : Run B.after_333 a B.before_336 (args a 3001 1) [] := Run.slot (Run.slot Run.refl)
  have word : Run B.after_336 b B.before_339 (args b (b.mem 1141) (b.mem 2141)) [] :=
    Run.slot (safe := ⟨trivial, show 1141 < 33554432 by decide⟩)
      (Run.slot (safe := ⟨trivial, show 2141 < 33554432 by decide⟩) Run.refl)
  have line : Run B.after_339 c B.before_343 (args c 3000 1) [] :=
    Run.label (Run.slot (Run.slot Run.refl))
  have endRun : Run B.after_343 d B.halt d [] := Run.jump (l := .halt) Run.refl
  have printed := ((first.trans (send (q := B.after_336) space)).trans
    (send (q := B.after_339) word)).trans (send (q := B.after_343) line)
  exact ⟨_, _, printed.trans (Trace.silent endRun (.refl _)), rfl⟩

end Reporting

/-- The four live registers at the success cut. The two service replies
replace memory, but neither can choose the driver's register bank. -/
theorem success_regs (s : St) (compiler file : Mem) :
    let a := success s compiler file
    a.regs R.src = s.regs R.src ∧ a.regs R.out = s.regs R.out ∧
    a.regs R.kind = 1 ∧ a.regs R.mode = 3 := ⟨rfl, rfl, rfl, rfl⟩

/-- `front`, the decimal event and `back` are taken from this very trace.
A table ID is dereferenced only in the returned file RAM. -/
structure LogReport (s : St) (compiler file : Mem) (src dst : Bytes) (t : St)
    (es : List Event) : Prop where
  source : LogPath file (s.regs R.src) src
  output : LogPath file (s.regs R.out) dst
  frame : LogFrame (success s compiler file).mem t.mem
  logs : LogOnly 2 (success s compiler file).mem es
  packets : ∃ front e back, es = front ++ [e] ++ back ∧
    front.map logPair = [(s.regs R.src, src.length), (3001, 4), (s.regs R.out, dst.length)] ∧
    Reporting.DecimalPacket e ∧
    back.map logPair = [(file 1010, file 2010), (3001, 1), (file 1141, file 2141), (3000, 1)]

namespace LogReport
variable {s t : St} {compiler file : Mem} {src dst : Bytes} {es : List Event}
  (h : LogReport s compiler file src dst t es)
include h

theorem length : es.length = 8 := by
  obtain ⟨front, e, back, rfl, a, _, b⟩ := h.packets
  have first := congrArg List.length a
  have last := congrArg List.length b
  simp only [List.length_map, List.length_cons, List.length_nil] at first last
  rw [List.length_append, List.length_append, first, last]
  rfl

theorem status : t.mem 64 = 0 := h.frame.status

theorem during : ∀ e ∈ es, e.before 64 = 0 ∧ e.after 64 = 0 :=
  fun e hit => (h.logs e hit).status

theorem no_publish : ∀ e ∈ es, e.command ≠ 20 := h.logs.no_publish (by decide)

theorem replies : HostPort.Replies es := h.logs.replies

theorem full_replies (compiled : HostPort.Bounded compiler) (published : HostPort.Bounded file) :
    HostPort.Replies (events s compiler file ++ es) := by
  intro e hit
  rcases List.mem_append.mp hit with old | new
  · exact HostedDriver.replies s compiled (fun _ => published) e old
  · exact h.replies e new

end LogReport

/-- Turn `LogReport.replies` (or `full_replies`) into actual word bounds at
each occurrence once the calling state fits. The port store is included in
the first bound, not dropped when moving to the reply. -/
theorem Run.event_bounds {p q : Code} {s t : St} {es : List Event}
    (path : Run p s q t es) (fit : HostPort.Fits s) (answers : HostPort.Replies es) :
    ∀ e ∈ es, HostPort.Bounded e.before ∧ HostPort.Bounded e.after := by
  induction path with
  | refl => exact fun _ hit => nomatch hit
  | step one safe _ ih =>
    intro e hit
    rcases List.mem_append.mp hit with here | later
    · suffices before : HostPort.Bounded e.before from
        ⟨before, answers _ (List.mem_append_left _ here) before⟩
      cases one <;> simp only [List.not_mem_nil, List.mem_singleton] at here
      subst e
      exact fit.mem.upd _ (fit.eval _ safe.2.1)
    · have next := one.fits safe fit (fun _ h => answers _ (List.mem_append_left _ h))
      exact ih next (fun _ h => answers _ (List.mem_append_right _ h)) e later

/-- Execution from the exact success cut. This constructor works even for
empty path strings and arbitrary table cells. Physical log bounds require
separate hypotheses, not supplied log actions. -/
theorem success_log (s : St) (compiler : Mem) {file : Mem} {src dst : Bytes}
    (source : LogPath file (s.regs R.src) src) (output : LogPath file (s.regs R.out) dst)
    (size : file 73 ≤ 8388608) :
    ∃ t es, Run B.after_266 (success s compiler file) B.halt t es ∧
      LogReport s compiler file src dst t es := by
  let a := success s compiler file
  obtain ⟨srcReg, outReg, kindReg, modeReg⟩ := success_regs s compiler file
  have stable : ∀ i, 100000 ≤ i → a.mem i = file i :=
    fun i lo => (success_status s compiler file).2 i (by omega)
  have srcPath : LogPath a.mem (a.regs R.src) src := source.move stable
  have dstPath : LogPath a.mem (a.regs R.out) dst := output.move stable
  obtain ⟨b, front, head, kind, mode, pairs⟩ := Reporting.paths a modeReg srcPath dstPath
  have cap : b.mem 73 ≤ 8388608 := by
    rw [head.frame 73 (by unfold LogStable; decide)]
    exact size
  obtain ⟨c, e, middle, same, packet⟩ := Reporting.size b mode cap
  obtain ⟨t, back, tail, last⟩ := Reporting.suffix c (same.trans (kind.trans kindReg))
  have pre := head.trans middle
  have all := pre.trans tail
  have saved (i : Nat) (ok : LogStable i) (ne : i ≠ 64) : c.mem i = file i :=
    (pre.frame i ok).trans ((success_status s compiler file).2 i ne)
  refine ⟨_, _, all.run, source, output, all.frame, all.logs, front, e, back, rfl, ?_, packet, ?_⟩
  · rw [pairs, srcReg, outReg]
  · rw [last, saved 1010 (by unfold LogStable; decide) (by decide),
      saved 2010 (by unfold LogStable; decide) (by decide),
      saved 1141 (by unfold LogStable; decide) (by decide),
      saved 2141 (by unfold LogStable; decide) (by decide)]

/-- End-to-end ordinary control. The compiler and file responses remain
explicit. The only selected replies are the eight unchanged log snapshots. -/
theorem normal_success_log (s : St) (h : Normal s) {compiler file : Mem}
    (ok : compiler 75 = 0) (pass : file 50005 = 1) {src dst : Bytes}
    (source : LogPath file (s.regs R.src) src) (output : LogPath file (s.regs R.out) dst)
    (size : file 73 ≤ 8388608) :
    ∃ t es, Run B.normal s B.halt t (events s compiler file ++ es) ∧
      LogReport s compiler file src dst t es := by
  have head := normal_run s h compiler file
  simp only [destination, finish, ok, pass, true_and, ite_true] at head
  obtain ⟨t, es, tail, report⟩ := success_log s compiler source output size
  exact ⟨t, es, head.trans tail, report⟩

end FormLang.Stage2.HostedDriver
