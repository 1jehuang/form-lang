import FormLang.Architecture.ServicePlatformFinalGate
import FormLang.Architecture.ServicePlatformFinalText
import FormLang.Architecture.ServicePlatformSettleOutside
import FormLang.Architecture.ServicePlatformSettleToken
import FormLang.Architecture.ServicePlatformSettleWipe

namespace FormLang.Architecture.ServicePlatformPaidFinal
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformInitBytes (byte)
open ServicePlatformExitReset (output)
open ServicePlatformSettleDispatch (Sent)

variable {ram zr a u s m gf e lsr t j y v z r f g}

theorem text {initial} (h : ServicePlatform.Handoff initial ram)
    (d : ServicePlatformFinalGate.Gate ram zr a u s m gf e)
    (two : Sent lsr e.ram (ServicePlatformFinalGate.handler s e) t j true y v z r f g) :
    ServicePlatformFinalText.Linked (byte (output z)) := by
  apply ServicePlatformFinalText.linked h
  intro k hk
  refine Eq.trans ?_ (d.kept k hk)
  unfold ServicePlatformExitBytes.Key at hk
  apply ServicePlatformSettleOutside.byteB two <;> omega

variable (d : ServicePlatformFinalGate.Gate ram zr a u s m gf e)
    (two : Sent lsr e.ram (ServicePlatformFinalGate.handler s e) t j true y v z r f g)
include d two

theorem both : (∀ tenant j, Sys.KBootPages.privateByte tenant j → byte (output z) j = 0) ∧
    (output z).m.mem 0x109000 = 0 ∧ (output z).m.mem 0x113000 = 0 := by
  refine ⟨?_, ?_, two.dead⟩
  · intro tenant k hk
    cases tenant
    · exact (ServicePlatformSettleWipe.table two k hk).trans (d.safe.wiped k hk)
    · exact ServicePlatformSettleWipe.clean two k hk
  · obtain ⟨_, _, _, p, _⟩ := two.settled.calls
    exact (ServicePlatformSettleDispatchLedger.peer two.frame).trans
      (ServicePlatformSettleToken.token two.settled.trace p d.safe.dead)

theorem tables :
    ServicePlatformUserTables.Tables (byte (output z)) := by
  intro tenant l hl i hi
  have same : word (byte (output z)) ((Sys.KBootPages.root tenant + l)*4096 + 8*i) =
      word e.ram ((Sys.KBootPages.root tenant + l)*4096 + 8*i) := by
    apply ServicePlatformYieldState.agree
    intro j lo high
    have range : Sys.KBootPages.root tenant = 259 ∨ Sys.KBootPages.root tenant = 269 := by
      cases tenant <;> decide
    apply ServicePlatformSettleOutside.byteB two <;> omega
  rw [same]
  exact d.normal.tables tenant l hl i hi

#print axioms both
#print axioms text
#print axioms tables
end FormLang.Architecture.ServicePlatformPaidFinal
