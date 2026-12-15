import FormLang.Architecture.ServicePlatformYieldState

namespace FormLang.Architecture.ServicePlatformYieldTrace
open Backend.X64 ServicePlatformYieldState ServicePlatformYieldRun
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open BootByteWalk (Bytes word)
open ServicePlatformFirstWrites (put readback)
open ServicePlatformYieldSave (saveAt)
open BootInterrupt (frame)
open BootPair (token)

variable {i : Bool} {o : Output} {e : Event}

/-- Carry the stale trace return address across its RET, not across the
subsequent dispatch CALL, which will replace it. -/
def stackAt (i : Bool) (e : Event) (pc : Nat) :=
  put (saveAt i e.ram e.trap.gpr) (BootWrapped.stack i) pc

theorem off_at (i : Bool) (e : Event) (pc a : Nat)
    (sep : a < BootWrapped.stack i ∨ frame i + 120 ≤ a) : stackAt i e pc a = e.ram a := by
  have base : frame i = BootWrapped.stack i + 8 := rfl
  exact (ServicePlatformFirstWrites.off _ _ _ _ (by omega)).trans
    (ServicePlatformYieldSave.off_at i _ _ _ (by omega))

theorem stable_at (h : Live e.ram i) (pc : Nat) : Live (stackAt i e pc) i :=
  h.stack_at (off_at i e pc)

theorem outside_at (i : Bool) (e : Event) (pc a : Nat)
    (sep : a+8 ≤ BootWrapped.stack i ∨ frame i + 120 ≤ a) :
    word (stackAt i e pc) a = word e.ram a :=
  agree fun j lo hi => off_at i e pc j (by omega)

theorem registers_at (h : ServicePlatformYieldView.Input o e i) (pc k : Nat)
    (hk : k < BootInterrupt.regs.length) :
    word (stackAt i e pc) (frame i + 120 - 8*(k+1)) = (e.kernel o.cpu).r BootInterrupt.regs[k] := by
  have len : BootInterrupt.regs.length = 15 := rfl
  have base : frame i = BootWrapped.stack i + 8 := rfl
  have eq : word (stackAt i e pc) (frame i + 120 - 8*(k+1)) =
      word (saveAt i e.ram e.trap.gpr) (frame i + 120 - 8*(k+1)) :=
    agree fun j lo hi => ServicePlatformFirstWrites.off _ _ _ _ (by omega)
  have mem := List.getElem_mem hk
  have ne : BootInterrupt.regs[k] ≠ RSP := fun bad =>
    (show RSP ∉ BootInterrupt.regs by decide) (bad ▸ mem)
  rw [eq, ServicePlatformYieldSave.pushed_at i _ _ k hk, Nat.mod_eq_of_lt (h.fits _ mem)]
  change _ = X86.upd e.trap.gpr RSP (8*e.trap.rsp) BootInterrupt.regs[k]
  rw [X86.upd, ite_eq_right ne]

private theorem trace_read {m n : Bytes} (l : Live n i)
    (defn : put m (BootWrapped.stack i) 0x100295 = n)
    (vec : word n (frame i + 120) = 128) (ra : word n (BootWrapped.stack i) = 0x100295) :
    traceAt i m = some n := by
  have cmp := l.ready.pull 0x100383 14 traceHead (by decide) l.text.trace
  have ret := l.ready.pull 0x10040c 1 ⟨#[0xc3]⟩ (by decide) l.text.ret
  have addr : BootWrapped.stack i + 128 = frame i + 120 := rfl
  simp only [traceAt, ServicePlatformYieldRead.exact_block,defn, cmp, ret, addr, vec, ra,
    Option.bind_eq_bind, Option.bind_some, beq_self_eq_true, guard, ↓reduceIte, pure]

private theorem returned (h : State o e i) :
    traceAt i (saveAt i e.ram e.trap.gpr) = some (stackAt i e 0x100295) := by
  have vec := (outside_at i e 0x100295 (frame i + 120) (.inr (by omega))).trans h.input.vec
  exact trace_read (stable_at h.live 0x100295) rfl vec
    (readback (saveAt i e.ram e.trap.gpr) (BootWrapped.stack i) 0x100295)

private theorem kept (i : Bool) (e : Event) (a : Nat)
    (sep : a+8 ≤ frame i ∨ frame i + 120 ≤ a) :
    word (saveAt i e.ram e.trap.gpr) a = word e.ram a :=
  agree fun j lo hi => ServicePlatformYieldSave.off_at i _ _ _ (by omega)

theorem stage_at (h : State o e i) : stageAt i o e = some (stackAt i e 0x100295) := by
  have body := h.live.ready.pull 0x100223 237 _ (by decide) h.live.text.interrupt
  have job := (kept i e 0x101128 (by cases i <;> decide)).trans h.input.current
  have root := (kept i e (token i+8) (by cases i <;> decide)).trans h.root
  have int := (kept i e (frame i+120) (.inr (by omega))).trans h.input.vec
  have v := h.input
  have addr : token i + 0x3f50 = frame i := by cases i <;> decide
  simp only [stageAt, ServicePlatformYieldRead.exact_block, BootInterrupt.current,
    v.pc, v.cpl, v.root, v.sp, body, v.cs, job, root, int, addr, beq_self_eq_true,
    Option.bind_eq_bind, Option.bind_some, guard, ↓reduceIte, pure, Bool.and_true,
    show (128 != 32) = true by decide]
  exact returned h

def stack := stackAt false

theorem off (e : Event) (pc a : Nat) (sep : a < 0x10cf48 ∨ 0x10cfc8 ≤ a) :
    stack e pc a = e.ram a := off_at false e pc a sep

theorem stable (h : Live e.ram) (pc : Nat) : Live (stack e pc) := stable_at h pc

theorem outside (e : Event) (pc a : Nat) (sep : a+8 ≤ 0x10cf48 ∨ 0x10cfc8 ≤ a) :
    word (stack e pc) a = word e.ram a := outside_at false e pc a sep

theorem registers (h : ServicePlatformYieldView.Input o e) (pc k : Nat)
    (hk : k < BootInterrupt.regs.length) :
    word (stack e pc) (0x10cfc8-8*(k+1)) = (e.kernel o.cpu).r BootInterrupt.regs[k] :=
  registers_at h pc k hk

theorem stage (h : State o e) : ServicePlatformYieldRun.stage o e = some (stack e 0x100295) :=
  stage_at h

#print axioms stage_at
#print axioms registers_at
end FormLang.Architecture.ServicePlatformYieldTrace
