import FormLang.Machine.BareCPU

namespace FormLang.Machine.FixedTick
open Proc GateOrigins Spine Supervisor Session

theorem special {i : Inputs} {f : File} {k : Kernel.Image} {p : Native} {r : Route}
    (h : Kernel.Admitted i f k) (good : GateOrigins.Valid k r) (fixed : ∀ d, r ≠ .site d)
    (pc : p.1 = r.pc k.raw) (text : PhysicalFetch.intact f p.2.f.mem)
    (s : TrapReturn.Saved) (e : Sample) (b : Ports.Bank) :
    BareCPU.call f s e b p.1 p.2 = some (targetAt f k s e b p r) := by
  obtain ⟨lo,hi⟩ := NativeLayout.bounds h
  have clean := EntryIntegrity.kept text (Nat.le_of_lt hi)
  simp only [BareCPU.call, NativeLayout.layout h, pc, clean, ite_true]
  cases r with
  | site d => exact (fixed d rfl).elim
  | startReturn =>
    simp only [Route.pc, ite_eq_right (show ¬ k.raw.base ≤ 0x10020b by omega), ite_true, targetAt]
  | trapReturn =>
    simp only [Route.pc, ite_eq_right (Nat.not_le.mpr lo), ite_eq_right (show 0x1004bd ≠ 0x10020b by decide), ite_true, targetAt]
    split <;> rfl
  | port o =>
    obtain ⟨a,c,d⟩ := NativeLayout.found (r := k.raw) (o := o) good
    simp only [Route.pc, ite_eq_right (Nat.not_le.mpr c), ite_eq_right (show o.pc k.raw ≠ 0x10020b by omega),
      ite_eq_right (Ne.symm (Nat.ne_of_lt a)), d, Bind.bind, Option.bind, targetAt]
    generalize Ports.eval b e.device p.2 o = x
    unfold BareCPU.effect primitive
    cases x.action <;> rfl

theorem outside {i : Inputs} {f : File} {k : Kernel.Image} {t : State Native}
    {a : Supervisor.End} {m : RAM} {e : Input} (h : Kernel.Admitted i f k)
    (endp : t.out.next = .outside a m) (text : PhysicalFetch.intact f m)
    (safe : ∀ u, a = .user u → ∀ r, e.user u m t.out.bank = some r → Apart f r.writes) :
    BareCPU.step f e t = perform f k e t := by
  unfold BareCPU.step perform
  rw [endp]
  cases a <;> simp only
  case user u =>
    cases resp : e.user u m t.out.bank with
    | none => rfl
    | some r =>
      have post : PhysicalFetch.intact f (pending r m) := (Reenter.bytes h (safe u rfl r resp) text).2
      simp only [NativeLayout.layout h, EntryIntegrity.kept post (Nat.le_of_lt (NativeLayout.bounds h).2), ite_true]

end FormLang.Machine.FixedTick
