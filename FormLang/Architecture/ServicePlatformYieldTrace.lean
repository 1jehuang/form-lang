import FormLang.Architecture.ServicePlatformYieldState

namespace FormLang.Architecture.ServicePlatformYieldTrace
open Backend.X64 ServicePlatformYieldState ServicePlatformYieldRun
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open BootByteWalk (Bytes word)
open ServicePlatformFirstWrites (put readback)
open ServicePlatformYieldSave (save)

variable {m : Bytes} {o : Output} {e : Event}

/-- Carry the stale trace return address across its RET, not across the
subsequent dispatch CALL, which will replace it. -/
def stack (e : Event) (pc : Nat) := put (save e.ram e.trap.gpr) 0x10cf48 pc

theorem off (e : Event) (pc a : Nat) (sep : a < 0x10cf48 ∨ 0x10cfc8 ≤ a) :
    stack e pc a = e.ram a := by
  exact (ServicePlatformFirstWrites.off _ _ _ _ (by omega)).trans
    (ServicePlatformYieldSave.off _ _ _ (by omega))

theorem stable (h : Live e.ram) (pc : Nat) : Live (stack e pc) :=
  h.stack fun a ha => off e pc a (by omega)

theorem outside (e : Event) (pc a : Nat) (sep : a+8 ≤ 0x10cf48 ∨ 0x10cfc8 ≤ a) :
    word (stack e pc) a = word e.ram a :=
  agree fun j lo hi => off e pc j (by omega)

theorem registers (h : ServicePlatformYieldView.Input o e) (pc k : Nat)
    (hk : k < BootInterrupt.regs.length) :
    word (stack e pc) (0x10cfc8-8*(k+1)) = (e.kernel o.cpu).r BootInterrupt.regs[k] := by
  have len : BootInterrupt.regs.length = 15 := rfl
  have eq : word (stack e pc) (0x10cfc8-8*(k+1)) =
      word (save e.ram e.trap.gpr) (0x10cfc8-8*(k+1)) :=
    agree fun j lo hi => ServicePlatformFirstWrites.off _ _ _ _ (by omega)
  have mem := List.getElem_mem hk
  have ne : BootInterrupt.regs[k] ≠ RSP := fun bad =>
    (show RSP ∉ BootInterrupt.regs by decide) (bad ▸ mem)
  rw [eq, ServicePlatformYieldSave.pushed _ _ k hk, Nat.mod_eq_of_lt (h.fits _ mem)]
  change _ = X86.upd e.trap.gpr RSP (8*e.trap.rsp) BootInterrupt.regs[k]
  rw [X86.upd, ite_eq_right ne]

private theorem returned (h : State o e) :
    ServicePlatformYieldRun.trace (save e.ram e.trap.gpr) = some (stack e 0x100295) := by
  have l := stable h.live 0x100295
  have cmp := l.ready.pull 0x100383 14 traceHead (by decide) l.text.trace
  have ret := l.ready.pull 0x10040c 1 ⟨#[0xc3]⟩ (by decide) l.text.ret
  have v := h.input.vec
  rw [show BootInterrupt.frame false + 120 = 0x10cf48+128 by decide] at v
  have vec := (outside e 0x100295 (0x10cf48+128) (by decide)).trans v
  have ra : word (stack e 0x100295) 0x10cf48 = 0x100295 := readback _ _ _
  have defn : put (save e.ram e.trap.gpr) 0x10cf48 0x100295 = stack e 0x100295 := rfl
  simp only [ServicePlatformYieldRun.trace, ServicePlatformYieldRead.exact_read,
    defn, cmp, ret, vec, ra, Option.bind_eq_bind,
    Option.bind_some, beq_self_eq_true, guard, ↓reduceIte, pure]

private theorem kept (e : Event) (a : Nat) (sep : a+8 ≤ 0x10cf50 ∨ 0x10cfc8 ≤ a) :
    word (save e.ram e.trap.gpr) a = word e.ram a :=
  agree fun j lo hi => ServicePlatformYieldSave.off _ _ _ (by omega)

theorem stage (h : State o e) : ServicePlatformYieldRun.stage o e = some (stack e 0x100295) := by
  have body := h.live.ready.pull 0x100223 237 _ (by decide) h.live.text.interrupt
  have job := (kept e BootInterrupt.current (by decide)).trans h.input.current
  have root := (kept e (0x109000+8) (by decide)).trans h.root
  have v := h.input
  have vec := v.vec
  have cs := v.cs
  rw [show BootInterrupt.frame false + 120 = 0x10cfc8 by decide] at vec
  rw [show BootInterrupt.frame false + 144 = 0x10cfe0 by decide] at cs
  have int := (kept e 0x10cfc8 (by decide)).trans vec
  have rootA : o.cpu.m.cr3 = 0x103000 := v.root
  have sp : 8 * e.trap.rsp = 0x10cfc8 := v.sp
  rw [show BootPair.token false = 0x109000 by decide] at job
  simp only [ServicePlatformYieldRun.stage, ServicePlatformYieldRead.exact_read,
    v.pc, v.cpl, rootA, sp, body, cs,
    job, root, int, beq_self_eq_true, Option.bind_eq_bind, Option.bind_some, guard, ↓reduceIte,
    pure, Bool.and_true, show (128 != 32) = true by decide,
    show 0x109000 + 0x3f50 = 0x10cf50 by decide]
  exact returned h

end FormLang.Architecture.ServicePlatformYieldTrace
