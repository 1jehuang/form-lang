import FormLang.Stage2.ModuleGuestUnique
import FormLang.Stage2.ModuleGuestRefusal
import FormLang.Stage2.ModuleGuestRejectUse
import FormLang.Stage2.ModuleGuestRejectDuplicate

/-! Selected refusal families covering all five guest diagnostics. This is
not a completeness claim for invalid files. All premises concern source
bytes, not a supplied checker verdict or an observed execution. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost
open LinuxExec (Entry State Window view)
open LinuxSeed (verify guestWords)

inductive Rejected : Cells → Cells → Nat → Nat → Prop where
  | span {imp root} : 0 ∉ imp → 0 ∉ root → spanOK true imp root ≠ true → Rejected imp root 5 0
  | missing {line} : spanOK true [] line = true → 10 ∉ line → declaration line = true →
      (line.dropWhile (!space ·)).all space = true → Rejected [] line 1 0
  | program {line} : spanOK true line [] = true → 10 ∉ line → line ≠ [] →
      ordinary line = true → Rejected line [] 2 0
  | duplicate {d e : Decl} : spanOK true (d.line ++ 10 :: e.line) [] = true →
      10 ∉ d.line → 10 ∉ e.line → read d.line = some d → read e.line = some e →
      importOK d = true → e.name = d.name → Rejected (d.line ++ 10 :: e.line) [] 3 1
  | use {d : Decl} {p : Logic} : spanOK true [] d.line = true → 10 ∉ d.line →
      read d.line = some d → d.rule = .logic p → p.uses ≠ [] → Rejected [] d.line 4 1

structure NativeDiagnostic (bs : Artifact.Bytes) (w : Window) (x y : State) (code n : Nat) : Prop where
  fetched : ∃ t, Invocation bs w x y t ∧ Diagnostic code n (named w x) t
  status : (view w y).mem 524286 = code
  size : (view w y).mem 524287 = 0
  count : (view w y).mem 524285 = n
  frame : ∀ a, a < guestWords → Untouched a → (view w y).mem a = (view w x).mem a

variable {s t : St} {imp root : Cells} {code n : Nat} {bs : Artifact.Bytes} {w : Window} {x : State}

theorem Rejected.run (bad : Rejected imp root code n) (input : Input imp root s) :
    ∃ t, Diagnostic code n s t := by
  cases bad with
  | span i r fail =>
    obtain ⟨t,out⟩ := Span.reject input i r fail
    exact ⟨t,out.run,out.status,out.count,out.size,fun a off =>
      out.frame a off.2.1 (by unfold Untouched at off; omega)⟩
  | missing span nl decl empty => exact Reject.missing_name input span nl decl empty
  | program span nl ne ordinary => exact Reject.imported_program input span nl ne ordinary
  | duplicate span nl nl' a b term same => exact Reject.duplicate input span nl nl' a b term same
  | use span nl decl rule dep => exact Reject.bad_use input span nl decl rule dep

theorem Rejected.nonzero (bad : Rejected imp root code n) : code ≠ 0 := by
  cases bad <;> decide

/-- An independently successful plan would force the same named path to
return zero status, contradicting the diagnostic. -/
theorem Rejected.no_plan (bad : Rejected imp root code n) : build true imp root = none := by
  cases found : build true imp root with
  | none => rfl
  | some p =>
    let ram := ProofDriver.write (fun _ => 524288) 8500000 (imp ++ 0 :: (root ++ [0]))
    let s : St := ⟨fun _ => 0,ram⟩
    have input : Input imp root s :=
      ⟨ProofDriver.write_out (.inl (by decide : 524284 < 8500000)),ProofDriver.write_at⟩
    obtain ⟨t,diag⟩ := bad.run input
    have result := diag.run.result (build_iff.mp found) input
    exact False.elim (bad.nonzero (diag.error.symm.trans result.status))

theorem Rejected.verified_of_safe (bad : Rejected imp root code n) (ok : verify bs = true)
    (entry : Entry w x) (safe : Safe w x) (input : Input imp root (named w x)) :
    ∃ y, NativeDiagnostic bs w x y code n := by
  obtain ⟨t,diag⟩ := bad.run input
  obtain ⟨y,call⟩ := verified_run ok entry safe diag.run
  exact ⟨y,⟨t,call,diag⟩,(call.ram _ (by decide)).trans diag.error,
    (call.ram _ (by decide)).trans diag.size,(call.ram _ (by decide)).trans diag.n,
    fun a bound off => (call.ram a bound).trans (diag.frame a off)⟩

end FormLang.Stage2.ModuleGuest
