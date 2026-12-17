import FormLang.Stage2.RegisterGuestSource
import FormLang.Stage2.RegisterGuestRun

/-! Slot 8 reachability at any named cut, with the cost of the very same
source path. No assertion about dynamic machine safety is made by lowering:
when supplied, `ReachableSafe` transports along the proved ISA prefix. -/
namespace FormLang.Stage2.RegisterGuest
open NamedControl Isa Backend.Rv64

variable {bs : Artifact.Bytes} {p q : Cursor} {u v : St} {s : MSt}

/-- A suffix and a state representation suffice to resume lowering. The
code identity, resource checks and distinct labels come from the seed. -/
theorem Run.segment (run : Run p u q v) (ok : LinuxSeed.verify bs = true)
    (here : Here B.entry p) (rep : NamedScalar.view 23 s = u) :
    Here B.entry q ∧ ∃ t c, Path B.entry p u q v c ∧
      Steps program.code (offset B.entry p) s (offset B.entry q) t c ∧
      NamedScalar.view 23 t = v := by
  obtain ⟨c,path⟩ := run
  have valid : Valid B.entry := (verified_code ok).1.valid
  obtain ⟨there,t,steps,result⟩ := path.simulate valid here rep
  exact ⟨there,t,c,path,steps,result⟩

/-- Reach any certified cut from the actual incoming ISA state. -/
theorem Run.reaches (run : Run B.entry (NamedScalar.view 23 s) q v)
    (ok : LinuxSeed.verify bs = true) :
    Here B.entry q ∧ ∃ t c, Steps program.code 0 s (offset B.entry q) t c ∧
      NamedScalar.view 23 t = v := by
  obtain ⟨there,t,c,_,steps,result⟩ := run.segment ok ⟨[],rfl⟩ (s := s) rfl
  exact ⟨there,t,c,steps.cast (by rw [offset,Nat.sub_self]; rfl) rfl rfl,result⟩

theorem Run.fetched (run : Run B.entry (NamedScalar.view 23 s) q v)
    (ok : LinuxSeed.verify bs = true) (mem : Nat → Nat) (base : Nat) :
    ∃ t c, StepsF (fetchW (loadImg mem base (assemble program.code)) base program.code.length)
      0 s (offset B.entry q) t c ∧ NamedScalar.view 23 t = v := by
  obtain ⟨_,t,c,steps,result⟩ := run.reaches ok
  exact ⟨t,c,StepsF.of_steps (fetchW_load _ _ _) steps,result⟩

theorem Run.safeAt (run : Run B.entry (NamedScalar.view 23 s) q v)
    (ok : LinuxSeed.verify bs = true) {words : Nat}
    (safe : ReachableSafe program.code words 0 s) :
    ∃ t c, Steps program.code 0 s (offset B.entry q) t c ∧ NamedScalar.view 23 t = v ∧
      ReachableSafe program.code words (offset B.entry q) t := by
  obtain ⟨_,t,c,steps,result⟩ := run.reaches ok
  exact ⟨t,c,steps,result,fun tail get => safe (steps.trans tail) get⟩

/-- The final source label really denotes the end of the extracted image. -/
theorem Run.complete (run : Run B.entry (NamedScalar.view 23 s) B.halt v)
    (ok : LinuxSeed.verify bs = true) :
    ∃ t c, Steps program.code 0 s program.code.length t c ∧ NamedScalar.view 23 t = v := by
  obtain ⟨c,path⟩ := run
  have lower : NamedControl.lower B.entry = some program.code := (verified_code ok).1.lowered
  obtain ⟨t,steps,result⟩ := lower_correct lower (s := s) path
  exact ⟨t,c,steps,result⟩

end FormLang.Stage2.RegisterGuest
