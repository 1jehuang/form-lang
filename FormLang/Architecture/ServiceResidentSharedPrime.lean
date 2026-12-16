import FormLang.Architecture.ServiceResidentSharedDefs
import FormLang.Architecture.ServiceResidentPrime

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open BootByteWalk (Bytes)

private theorem fill_text (m : Bytes) {p : Prime.Mem} (h : Prime.Text (Prime.image p)) :
    Prime.Text (Prime.image (fill m p)) := by
  have block (a n : Nat) (ok : ∀ i : Fin n, ServiceResidentBus.Safe (a+i.val-(a+i.val)%8)) :
      ServiceLoader.block (Prime.image (fill m p)) a n = ServiceLoader.block (Prime.image p) a n := by
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext i
    unfold Prime.image
    rw [fill_safe _ _ _ (ok i)]
  refine ⟨(block _ _ ?_).trans h.call, (block _ _ ?_).trans h.entry⟩
  all_goals
    intro i
    constructor
    · unfold ServiceResidentDma.reserved; omega
    · intro t
      cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega

private theorem allowed_safe {a} (h : Prime.Allowed a) : ServiceResidentBus.Safe a := by
  apply ServiceResidentBus.safe_read
  unfold Prime.Allowed Scheduler.GP at h
  unfold ServiceResidentWipe.Scanned
  omega

private theorem setup_act (m : Bytes) {s op} (h : Prime.Safe s op) (k : Nat) :
    Prime.act op k (setup m s) = setup m (Prime.act op k s) := by
  cases op with
  | call => simp only [Prime.act, setup, fill_upd _ _ (allowed_safe (.inl h))]
  | first | second | cursor | store => simp only [Prime.act, setup, fill_upd _ _ (allowed_safe h)]
  | _ => rfl

private theorem path_step {s t k n p} (path : Prime.Path s t k) (last : t.pc = 0x11e1e2)
    (text : Prime.Text (Prime.image s.mem)) (run : Prime.run n s = some p) (m : Bytes) :
    Prime.step (setup m p) = (Prime.step p).map (setup m) := by
  induction path generalizing n with
  | refl s =>
    cases n with
    | zero =>
      cases Option.some.inj run
      simp only [Prime.step, setup, last, ite_true, Option.map_none]
    | succ => simp [Prime.run, Prime.step, last] at run
  | @fire s t op len k ne fetch ok _ ih =>
    cases n with
    | zero =>
      cases Option.some.inj run
      simp only [Prime.step, setup, ite_eq_right ne, fetch text, fetch (fill_text m text)]
      exact congrArg some (setup_act m ok len)
    | succ =>
      rw [Prime.run, Prime.step, ite_eq_right ne, fetch text] at run
      exact ih last ((ok.keeps len).text text) run

theorem prime_step {ram cpu plan x n p} (boot : Startup.Run ram cpu plan x)
    (run : Prime.run n (Prime.start x) = some p) (m : BootByteWalk.Bytes) :
    Prime.step (setup m p) = (Prime.step p).map (setup m) :=
  path_step (Prime.path (Prime.start x) rfl boot.armed.stack) rfl (Prime.armed boot) run m

#print axioms prime_step
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
