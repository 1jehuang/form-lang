import FormLang.Stage2.RegisterGuestSafeBodyLoop
import FormLang.Stage2.RegisterGuestSafeExpr

/-! Statement safety for arbitrary bounded tapes, including malformed
statements, duplicate labels and resource-limit exits. The remaining
continuation is exactly the guest's finishing pass. -/
namespace FormLang.Stage2.RegisterGuest.Safety

theorem body (last : FinishCut) : BodyCut := by
  intro heap stop s h
  refine Body.loop last ?_ h
  intro base next mode result
  exact Body.expression next result

end FormLang.Stage2.RegisterGuest.Safety
