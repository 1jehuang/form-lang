import FormLang.Stage2.HostPortRealized

/-!
# Transport an observed call without changing any machine state

The service predicates may depend on a bound used to check an execution.
Only their proofs are changed here. Body replacement requires the very
same input and output CPUs at every occurrence. A separate projection
recovers the exact pushed CALL state used by a resumable prefix.
-/
namespace FormLang.Stage2.HostPort
open Artifact (Bytes)
open LinuxExec (State)
open LinuxSeed (imageBase)

variable {seed : Bytes} {w : Window} {history es : List Event} {ev : Event}
  {pc ip exit dst : Nat} {x y caller post : State}
  {src next : Service} {body replace : Implementation}

theorem Action.pushed (act : Action seed w src history ev ip caller x exit y post) (stack : Stack w) :
    x = push w ip caller := by
  obtain ⟨d,_,called⟩ := act.called
  have sp := act.request.sp
  have small := act.request.site.small
  unfold call at called
  change ((FormLang.Hardware.MemoryAccess.store w.env caller.mem (caller.reg .rsp - 8).toNat 8
    (UInt64.ofNat (imageBase + (ip+36))).toNat).toOption.bind _) = _ at called
  obtain ⟨m,wrote,jump⟩ := Option.bind_eq_some_iff.mp called
  simp only [LinuxExec.jump,Option.ite_none_right_eq_some,Option.some.injEq,Prod.mk.injEq] at jump
  obtain ⟨_,_,rfl⟩ := jump
  change (caller.reg .rsp - 8).toNat = w.sp-8 at sp
  rw [sp,UInt64.toNat_ofNat',Nat.mod_eq_of_lt small,FormLang.Hardware.MemoryAccess.store,stack.write] at wrote
  cases Option.some.inj wrote
  rfl

theorem Action.allow (act : Action seed w src history ev ip caller x exit y post)
    (h : next history ev) : Action seed w next history ev ip caller x exit y post :=
  ⟨act.called,act.request,act.command,h,act.landing,act.effect,act.pop,act.pad⟩

theorem Realized.transport (path : Realized seed w src body history pc x dst y es)
    (change : ∀ ⦃hist e site u last v⦄, e ∈ es → src hist e → body hist e site u last v →
      next hist e ∧ replace hist e site u last v) :
    Realized seed w next replace history pc x dst y es := by
  induction path with
  | silent steps => exact .silent steps
  | cons steps act run _ ih =>
    obtain ⟨yes,impl⟩ := change (.head _) act.allowed run
    exact .cons steps (act.allow yes) impl (ih (fun _ _ _ _ _ _ hit => change (.tail _ hit)))

end FormLang.Stage2.HostPort
