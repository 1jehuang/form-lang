import FormLang.Stage2.HostedDriverRequest

/-! Driver lines 221–261. The first diagnostic comes only from the slot 23
response. With no reference, the next call, if any, is exactly a regular
publication of the three live result words to the saved output path. -/
namespace FormLang.Stage2.HostedDriver

/-- The `err` register records the actual diagnostic, including when zero. -/
def refused (s : St) (compiler : Mem) := setReg (afterCompile s compiler) R.err (compiler 75)

def publishing (s : St) (compiler : Mem) := setReg (refused s compiler) R.mode 3

def sending (s : St) (compiler : Mem) :=
  serve (publishing s compiler) (publishArgs compiler (s.regs R.out))

def afterPublish (s : St) (compiler file : Mem) := serve (publishing s compiler) file

variable {compiler file : Mem}

theorem compile_refused (s : St) (bad : compiler 75 ≠ 0) :
    Run B.after_220 (afterCompile s compiler) B.fail (refused s compiler) [] :=
  Run.assign ⟨trivial, show 75 < 33554432 by decide⟩
    (Run.yes (l := .fail) (decide_eq_true bad) trivial trivial Run.refl)

/-- Even the explicit kind 1 path bypasses the check-only (`kind = 4`)
shortcut. The zero reference avoids the file comparison at line 240. -/
theorem compile_publish (s : St) (ref : s.regs R.ref = 0) (ok : compiler 75 = 0) :
    Run B.after_220 (afterCompile s compiler) B.publish (publishing s compiler) [] := by
  refine Run.assign ⟨trivial, show 75 < 33554432 by decide⟩ ?_
  refine Run.no (decide_eq_false (fun ne => ne ok)) trivial trivial ?_
  refine Run.no rfl trivial trivial (Run.assign trivial (Run.jump (l := .result) ?_))
  exact Run.yes (l := .publish) (decide_eq_true ref) trivial trivial Run.refl

/-- Header stores read the compiler's RAM. The source and destination
addresses are disjoint. In particular no width or size is inferred. -/
theorem prepare_publish (s : St) (compiler : Mem) :
    Run B.publish (publishing s compiler) B.before_261 (sending s compiler) [] := by
  refine Run.slot (Run.slot ?_)
  refine Run.slot (safe := ⟨trivial, show 72 < 33554432 by decide⟩) ?_
  refine Run.slot (safe := ⟨trivial, show 73 < 33554432 by decide⟩) ?_
  exact Run.slot (safe := ⟨trivial, show 74 < 33554432 by decide⟩) Run.refl

theorem call_publish (s : St) (compiler file : Mem) :
    Run B.before_261 (sending s compiler) B.after_261 (afterPublish s compiler file)
      [publishEvent s compiler file] := Run.call file Run.refl

theorem publish (s : St) (compiler file : Mem) :
    Run B.publish (publishing s compiler) B.after_261 (afterPublish s compiler file)
      [publishEvent s compiler file] :=
  Run.silentThen (prepare_publish s compiler) (call_publish s compiler file)

/-- No publication request in the refusal trace. Even the previous value of
`[64]` is that of the reply, not assumed to be a nonzero exit status. -/
theorem normal_refused (s : St) (h : Normal s) (bad : compiler 75 ≠ 0) :
    Run B.normal s B.fail (refused s compiler) [compileEvent s compiler] :=
  (normal_compile s h compiler).thenSilent (compile_refused s bad)

theorem normal_publish (s : St) (h : Normal s) (ok : compiler 75 = 0) (file : Mem) :
    Run B.normal s B.after_261 (afterPublish s compiler file)
      [compileEvent s compiler, publishEvent s compiler file] :=
  Run.trans ((normal_compile s h compiler).thenSilent (compile_publish s h.ref ok))
    (publish s compiler file)

end FormLang.Stage2.HostedDriver
