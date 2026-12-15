import FormLang.Architecture.ServicePlatformYieldTrace
import FormLang.Architecture.ServicePlatformYieldStore

namespace FormLang.Architecture.ServicePlatformYieldCall
open Backend.X64 BootCallSite ServicePlatformYieldState ServicePlatformYieldTrace
open BootByteWalk (Bytes word)
open ServicePlatformFirstWrites (put)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformYieldRun (Issued)

variable {m : Bytes} {o : Output} {e : Event}

private theorem site : decode PairedImage.callBytes = some service := by decide +kernel

private theorem overwrite (e : Event) :
    put (stack e 0x100295) 0x10cf48 service.returnPC = stack e 0x100326 := by
  funext a
  unfold stack put
  split <;> rfl

private theorem dispatch (l : Live m) :
    ServicePlatformFirstResume.pull .a service.callee 73 m ⟨Dispatch.expected.toArray⟩ =
      some (⟨Dispatch.expected.toArray⟩,m) := by
  apply l.ready.pull _ _ _ (by decide)
  rw [List.toList_toArray]
  exact l.text.dispatch

def args (o : Output) (e : Event) :=
  ServicePlatformYieldCache.project
    (ServicePlatformYieldRun.arguments o e (stack e 0x100295) 0x109000 0x113000)

private theorem invoke (h : State o e) :
    ServicePlatformYieldRun.call o e (stack e 0x100295) =
      some ⟨args o e,stack e 0x100326⟩ := by
  have job := (outside e 0x100295 BootInterrupt.current (by decide)).trans h.input.current
  rw [show BootPair.token false = 0x109000 by decide] at job
  have peer := (outside e 0x100295 (0x109000+16) (by decide)).trans h.other
  have vec := h.input.vec
  rw [show BootInterrupt.frame false + 120 = 0x10cfc8 by decide, ← outside e 0x100295 0x10cfc8 (by decide)] at vec
  have ss := h.input.ss
  rw [show BootInterrupt.frame false + 168 = 0x10cff8 by decide, ← outside e 0x100295 0x10cff8 (by decide)] at ss
  have rsp := h.input.rsp
  rw [show BootInterrupt.frame false + 160 = 0x10cff0 by decide, ← outside e 0x100295 0x10cff0 (by decide)] at rsp
  have ip := h.input.ip
  rw [show BootInterrupt.frame false + 136 = 0x10cfd8 by decide, ← outside e 0x100295 0x10cfd8 (by decide)] at ip
  have test : BootInterrupt.valid 0x1b 0x205000 0x200002 = true := by decide
  have prior := stable h.live 0x100295
  have before := prior.ready.pull 0x100310 39 _ (by decide) prior.text.call
  have after := dispatch (stable h.live 0x100326)
  simp only [ServicePlatformYieldRun.call, ServicePlatformYieldRead.exact_read,
    job, peer, vec, ss, rsp, ip, test,
    beq_self_eq_true, show (0x109000 != 0) = true by decide, Bool.and_true,
    guard, ↓reduceIte, pure, Option.bind_eq_bind, Option.bind_some, before, site, overwrite, after]
  rfl

/-- At CALL the byte and word projections agree at all aligned addresses,
including both return PCs in sequence. The dispatcher translates the word
view in the explicit warmed supervisor context. -/
structure Called (o : Output) (e : Event) (c : Issued) : Prop where
  run : ServicePlatformYieldRun.run o e = some c
  projected : c.args = args o e
  ready : BootCallSite.Ready c.args false true
  peer : c.args.m.mem 0x113000 = 0x113000
  saved : c.args.m.mem = word (stack e 0x100295)
  trace : c.args.m.mem 0x10cf48 = 0x100295
  bytes : c.ram = stack e 0x100326
  ra : word c.ram 0x10cf48 = 0x100326
  aligned : ∀ a, a%8 = 0 → (issue service c.args).m.mem a = word c.ram a

private theorem assemble {c : Issued} (h : State o e)
    (projected : c.args = args o e)
    (r : BootCallSite.Ready c.args false true)
    (run : ServicePlatformYieldRun.run o e = some c)
    (mem : c.args.m.mem = word (stack e 0x100295))
    (bytes : c.ram = stack e 0x100326) : Called o e c := by
  refine ⟨run,projected,r,?_,mem,?_,bytes,?_,?_⟩
  · rw [mem]
    exact (outside e 0x100295 0x113000 (by decide)).trans h.peer
  · rw [mem]
    exact ServicePlatformFirstWrites.readback _ _ _
  · rw [bytes]
    exact ServicePlatformFirstWrites.readback _ _ _
  · intro a al
    rw [bytes, ← overwrite]
    exact ServicePlatformYieldStore.issued r mem a al

theorem enter (h : State o e) : ∃ c, Called o e c := by
  refine ⟨⟨args o e, stack e 0x100326⟩, assemble h rfl ?_ ?_ rfl rfl⟩
  · exact ServicePlatformYieldCache.ready _ rfl rfl rfl rfl rfl
  · simp only [ServicePlatformYieldRun.run, stage h, Option.bind_eq_bind, Option.bind_some, invoke h]

end FormLang.Architecture.ServicePlatformYieldCall
