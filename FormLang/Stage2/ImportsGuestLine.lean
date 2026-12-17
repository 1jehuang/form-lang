import FormLang.Stage2.ImportsGuestCuts
import FormLang.Stage2.ImportsGuestLineReference
import FormLang.Stage2.ImportsGuestLineFinish

/-! Parser-to-machine cuts for the resolved `bootstrap/imports.form` line
loops. These are named control paths, not claims about the Linux transfer. -/
namespace FormLang.Stage2.ImportsGuest.Line

theorem cuts : Cuts := ⟨reference, locals⟩

end FormLang.Stage2.ImportsGuest.Line
