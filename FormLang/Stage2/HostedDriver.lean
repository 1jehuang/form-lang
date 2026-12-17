import FormLang.Stage2.HostedDriverPublish
import FormLang.Stage2.HostedDriverSource

/-! Normal slot 22 control through the publication status at line 266. The
only reply words used for branch decisions are `[75]` in the compiler reply and,
if publication was requested, `[50005]` in the file reply. Neither service,
the earlier argument scan nor the later reporting code is assumed to run
successfully. An observed zero in word 64 alone is not evidence of success. -/
namespace FormLang.Stage2.HostedDriver

def failed (s : St) (compiler file : Mem) := setReg (afterPublish s compiler file) R.err 63

def success (s : St) (compiler file : Mem) := store (failed s compiler file) 64 0

variable {compiler file : Mem}

theorem publish_failed (s : St) (compiler : Mem) (bad : file 50005 ≠ 1) :
    Run B.after_261 (afterPublish s compiler file) B.fail (failed s compiler file) [] :=
  Run.assign trivial (Run.yes (l := .fail) (decide_eq_true bad)
    ⟨trivial, show 50005 < 33554432 by decide⟩ trivial Run.refl)

theorem publish_success (s : St) (compiler : Mem) (pass : file 50005 = 1) :
    Run B.after_261 (afterPublish s compiler file) B.after_266 (success s compiler file) [] :=
  Run.assign trivial (Run.no (decide_eq_false (fun ne => ne pass))
    ⟨trivial, show 50005 < 33554432 by decide⟩ trivial (Run.slot Run.refl))

theorem normal_failed (s : St) (h : Normal s) (ok : compiler 75 = 0) (bad : file 50005 ≠ 1) :
    Run B.normal s B.fail (failed s compiler file)
      [compileEvent s compiler, publishEvent s compiler file] :=
  (normal_publish s h ok file).thenSilent (publish_failed s compiler bad)

theorem normal_success (s : St) (h : Normal s) (ok : compiler 75 = 0) (pass : file 50005 = 1) :
    Run B.normal s B.after_266 (success s compiler file)
      [compileEvent s compiler, publishEvent s compiler file] :=
  (normal_publish s h ok file).thenSilent (publish_success s compiler pass)

theorem success_status (s : St) (compiler file : Mem) :
    (success s compiler file).mem 64 = 0 ∧
    ∀ i, i ≠ 64 → (success s compiler file).mem i = file i :=
  ⟨rfl, fun _ off => ite_eq_right off⟩

/-- No second event is issued on compiler refusal. In that case the `file`
argument is unused and no bound or other property of it is needed. -/
def events (s : St) (compiler file : Mem) : List Event :=
  if compiler 75 = 0 then [compileEvent s compiler, publishEvent s compiler file]
  else [compileEvent s compiler]

def destination (compiler file : Mem) : Code :=
  if compiler 75 = 0 ∧ file 50005 = 1 then B.after_266 else B.fail

def finish (s : St) (compiler file : Mem) :=
  if compiler 75 = 0 then
    if file 50005 = 1 then success s compiler file else failed s compiler file
  else refused s compiler

/-- Total named path, stopping as soon as the refusal or the successful
`[64]` write is reached. Service correctness remains a separate obligation
on these exact events, including the post-store snapshots. -/
theorem normal_run (s : St) (h : Normal s) (compiler file : Mem) :
    Run B.normal s (destination compiler file) (finish s compiler file) (events s compiler file) := by
  by_cases ok : compiler 75 = 0
  · by_cases pass : file 50005 = 1
    · simpa only [destination, finish, events, ok, pass, true_and, ite_true] using
        normal_success s h ok pass
    · simpa only [destination, finish, events, ok, pass, true_and, ite_true, ite_false] using
        normal_failed s h ok pass
  · simpa only [destination, finish, events, ok, false_and, ite_false] using
      normal_refused s h ok

theorem replies (s : St) (compiled : HostPort.Bounded compiler)
    (published : compiler 75 = 0 → HostPort.Bounded file) :
    HostPort.Replies (events s compiler file) := by
  intro ev hit _
  unfold events at hit
  split at hit
  · rename_i ok
    rcases List.mem_cons.mp hit with rfl | tail
    · exact compiled
    · cases List.mem_singleton.mp tail
      exact published ok
  · cases List.mem_singleton.mp hit
    exact compiled

end FormLang.Stage2.HostedDriver
