import FormLang.Architecture.ServiceResidentDmaRun
import FormLang.Architecture.ServiceResidentScrubText

/-! Stable bytes in the sequential resident event projection only. -/
namespace FormLang.Architecture.ServiceResidentBus
open ServiceResidentWipe

def Safe (p : Nat) : Prop :=
  ServiceResidentDma.reserved p ∧ ∀ t, ¬ ServicePilotDenied.TableByte t p

theorem safe_write {p} (wp : Written p) : Safe p := by
  unfold Written Scanned at wp
  constructor
  · unfold ServiceResidentDma.reserved; omega
  · intro t
    cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega

theorem safe_read {p} (sc : Scanned p) : Safe p :=
  safe_write (.inr (.inr sc))

theorem text {m n : BootByteWalk.Bytes} (t : Scrub.Text m)
    (eq : ∀ p, Safe p → n p = m p) : Scrub.Text n := by
  have frame (a k : Nat) (ok : ∀ i : Fin k, Safe (a + i.val)) :
      ServiceLoader.block n a k = ServiceLoader.block m a k := by
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext i
    exact eq _ (ok i)
  refine ⟨(frame _ _ ?_).trans t.route, (frame _ _ ?_).trans t.entry,
    (frame _ _ ?_).trans t.wipe⟩
  all_goals
    intro i
    constructor
    · unfold ServiceResidentDma.reserved; omega
    · intro u
      cases u <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega

theorem invariant {m b} (ready : ServiceResidentPages.Ready b m)
    (s : List ServiceResidentDma.Event) (a : Nat) (ok : Safe a) :
    (ServiceResidentDma.run b s m).1 a = m a :=
  (ServiceResidentDma.history ready s).2 a ok.1 ok.2

end FormLang.Architecture.ServiceResidentBus
