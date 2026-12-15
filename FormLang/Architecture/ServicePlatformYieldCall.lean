import FormLang.Architecture.ServicePlatformYieldTrace
import FormLang.Architecture.ServicePlatformYieldStore

namespace FormLang.Architecture.ServicePlatformYieldCall
open Backend.X64 BootCallSite ServicePlatformYieldState ServicePlatformYieldTrace
open BootByteWalk (Bytes word)
open ServicePlatformFirstWrites (put)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformYieldRun (Issued runAt callAt argumentsAt)
open BootPair (token)
open BootInterrupt (frame)
open ServiceHandoff (jobId)

variable {i : Bool} {m n : Bytes} {o : Output} {e : Event}

private theorem site : decode PairedImage.callBytes = some service := by decide +kernel

private theorem overwrite (i : Bool) (e : Event) :
    put (stackAt i e 0x100295) (BootWrapped.stack i) service.returnPC = stackAt i e 0x100326 := by
  funext a
  unfold stackAt put
  split <;> rfl

private theorem dispatch (l : Live m i) :
    ServicePlatformFirstResume.pull (jobId i) service.callee 73 m ⟨Dispatch.expected.toArray⟩ =
      some (⟨Dispatch.expected.toArray⟩,m) := by
  apply l.ready.pull _ _ _ (by decide)
  rw [List.toList_toArray]
  exact l.text.dispatch

def argsAt (i : Bool) (o : Output) (e : Event) :=
  ServicePlatformYieldCache.projectAt i
    (argumentsAt i o e (stackAt i e 0x100295) (token i) (token (!i)))

def args := argsAt false

/-- The two reads see different memories: the dispatch fetch is after the
second CALL has overwritten trace's return address. -/
private theorem invoke (o : Output) (e : Event) (prior : Live m i) (next : Live n i)
    (push : put m (BootWrapped.stack i) service.returnPC = n)
    (job : word m BootInterrupt.current = token i) (peer : word m (token i+16) = token (!i))
    (vec : word m (frame i + 120) = 128) (ss : word m (frame i + 168) = 0x1b)
    (rsp : word m (frame i + 160) = 0x205000) (ip : word m (frame i + 136) = 0x200002) :
    callAt i o e m = some ⟨ServicePlatformYieldCache.projectAt i
      (argumentsAt i o e m (token i) (token (!i))),n⟩ := by
  have test : BootInterrupt.valid 0x1b 0x205000 0x200002 = true := by decide
  have before := prior.ready.pull 0x100310 39 _ (by decide) prior.text.call
  have after := dispatch next
  have nz : (token i != 0) = true := by cases i <;> decide
  have guardOk : (word m (frame i + 120) == 128 && BootInterrupt.valid (word m (frame i + 168))
      (word m (frame i + 160)) (word m (frame i + 136)) && token i != 0) = true := by
    rw [vec,ss,rsp,ip,test,nz]
    rfl
  unfold callAt
  dsimp only
  rw [job, guardOk]
  simp only [ServicePlatformYieldRead.exact_block, peer, guard, ↓reduceIte, pure,
    Option.bind_eq_bind, Option.bind_some, before, site, push, after]

private theorem called (h : State o e i) :
    callAt i o e (stackAt i e 0x100295) = some ⟨argsAt i o e,stackAt i e 0x100326⟩ := by
  have same := outside_at i e 0x100295
  exact invoke o e (stable_at h.live _) (stable_at h.live _) (overwrite i e)
    ((same _ (by cases i <;> decide)).trans h.input.current)
    ((same _ (by cases i <;> decide)).trans h.other)
    ((same _ (.inr (by omega))).trans h.input.vec)
    ((same _ (.inr (by omega))).trans h.input.ss)
    ((same _ (.inr (by omega))).trans h.input.rsp)
    ((same _ (.inr (by omega))).trans h.input.ip)

/-- At CALL the byte and word projections agree at all aligned addresses,
including both return PCs in sequence. The dispatcher translates the word
view in the explicit warmed supervisor context. -/
structure Called (o : Output) (e : Event) (c : Issued) (i : Bool := false) : Prop where
  run : runAt i o e = some c
  projected : c.args = argsAt i o e
  ready : BootCallSite.Ready c.args i true
  peer : c.args.m.mem (token (!i)) = token (!i)
  saved : c.args.m.mem = word (stackAt i e 0x100295)
  trace : c.args.m.mem (BootWrapped.stack i) = 0x100295
  bytes : c.ram = stackAt i e 0x100326
  ra : word c.ram (BootWrapped.stack i) = 0x100326
  aligned : ∀ a, a%8 = 0 → (issue service c.args).m.mem a = word c.ram a

private theorem assemble {c : Issued} (h : State o e i)
    (projected : c.args = argsAt i o e)
    (r : BootCallSite.Ready c.args i true)
    (run : runAt i o e = some c)
    (mem : c.args.m.mem = word (stackAt i e 0x100295))
    (bytes : c.ram = stackAt i e 0x100326) : Called o e c i := by
  refine ⟨run,projected,r,?_,mem,?_,bytes,?_,?_⟩
  · rw [mem]
    exact (outside_at i e 0x100295 (token (!i)) (by cases i <;> decide)).trans h.peer
  · rw [mem]
    exact ServicePlatformFirstWrites.readback _ _ _
  · rw [bytes]
    exact ServicePlatformFirstWrites.readback _ _ _
  · intro a al
    rw [bytes, ← overwrite]
    exact ServicePlatformYieldStore.issued_at i r mem a al

private theorem prepared (i : Bool) (o : Output) (e : Event) (m n : Bytes) :
    let a := ServicePlatformYieldCache.projectAt i (argumentsAt i o e m (token i) (token (!i)))
    let c := Issued.mk a n
    c.args = a ∧ BootCallSite.Ready c.args i true ∧ c.args.m.mem = word m ∧ c.ram = n :=
  ⟨rfl,ServicePlatformYieldCache.ready_at i
    (argumentsAt i o e m (token i) (token (!i))) rfl rfl rfl rfl rfl,rfl,rfl⟩

theorem enter_at (h : State o e i) : ∃ c, Called o e c i := by
  have ready := prepared i o e (stackAt i e 0x100295) (stackAt i e 0x100326)
  refine ⟨⟨argsAt i o e, stackAt i e 0x100326⟩, assemble h ready.1 ready.2.1 ?_
    ready.2.2.1 ready.2.2.2⟩
  rw [runAt, stage_at h, Option.bind_eq_bind, Option.bind_some]
  exact called h

theorem enter (h : State o e) : ∃ c, Called o e c := enter_at h

#print axioms enter_at
end FormLang.Architecture.ServicePlatformYieldCall
