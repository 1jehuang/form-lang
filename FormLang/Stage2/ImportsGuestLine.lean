import FormLang.Stage2.ImportsGuestRun
import FormLang.Stage2.ProofImports
import FormLang.Stage2.ImportsGuestCuts
import FormLang.Stage2.ImportsGuestLineMalformed

/-! Parser-to-machine cuts for the resolved `bootstrap/imports.form` line
loops. `reference` also handles references before a later error. `malformed`
stops at the error branch or at the name checker with invalid bytes.
These are named control paths, not claims about the Linux transfer. -/
namespace FormLang.Stage2.ImportsGuest.Line

theorem cuts : Cuts := ⟨reference, locals⟩

end FormLang.Stage2.ImportsGuest.Line
