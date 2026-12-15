import FormLang.Architecture.ServicePilotStreamReplay
import FormLang.Architecture.ServicePilotParsedReplace
import FormLang.Architecture.ServicePilotRejectionBytes
import FormLang.Architecture.ServicePilotRejectionSharp

/-! Short finite buffers denote partial observations, not an implicit
ready, silent, or zero-padded environment. The six-frame protocol makes
1626 RX bytes sufficient for every stream, and this bound is sharp. -/
namespace FormLang.Architecture.ServicePilotProbeStream
open Backend.X64 (XSt)
open ServicePilotProbeBoot (Startup Plan)
open ServicePilotHistory (Schedule)
open ServicePilotTickHistory (Plans)
open ServicePilotWireWindow (Bytes)
open ServicePilotWirePoll (Status)
open ServicePilotPollRejected (NeedsByte)
open ServicePilotFinalScan (Output)

variable {ram : BootByteWalk.Bytes} {x b mid y : XSt} {p : Plan} {f : Schedule} {plans : Plans}
  {s : Status} {bs : Bytes} {r : ServicePilotWirePoll.Result} {n d : Nat} {o : Output}

theorem Result.supplied (h : Result ram x p b f plans s bs r mid y n d o) : ¬ NeedsByte s bs := by
  cases h with
  | rejected a _ => exact a.supplied
  | parsed a =>
    rintro ⟨_,_,_,_,_,ref,_⟩
    have cut := ServicePilotStopConverse.recover ref (Nat.le_refl _) (Nat.le_refl _) (by decide)
    have none := (ServicePilotWireStop.sound cut (Nat.le_refl _) (Nat.le_refl _) (by decide)).1
    cases a.wire.2.1.symm.trans none

theorem finite_iff (h : Startup ram x p b) (f : Schedule) (plans : Plans) (s : Status) (bs : Bytes) :
    (∃ r mid y n d o, Result ram x p b f plans s bs r mid y n d o) ↔ ¬ NeedsByte s bs := by
  refine ⟨?_,run h f plans s⟩
  rintro ⟨_,_,_,_,_,_,out⟩
  exact out.supplied

theorem Result.append (h : Result ram x p b f plans s bs r mid y n d o)
    (enough : 1626 ≤ bs.length) (tail : Bytes) :
    Result ram x p b f plans s (bs ++ tail) r mid y n d o := by
  cases h with
  | parsed a =>
    have extended := Result.parsed (a.append tail)
    exact extended
  | rejected a bad => exact .rejected (a.append enough tail) bad

/-- The same 1625 bytes can need another RX or actually close in failure.
The witness includes both probe returns and the modeled failure diagnostic. -/
theorem sharp (h : Startup ram x p b) (f : Schedule) (plans : Plans) :
    ∃ bs : Bytes, bs.length = 1625 ∧
      (¬ ∃ r mid y n d o, Result ram x p b f plans (fun _ => 0x21) bs r mid y n d o) ∧
      ∃ s r mid y n d o, Result ram x p b f plans s bs r mid y n d o ∧
        r.success = false ∧ o.status = 17 ∧ r.next + o.reads ≤ 1664000000 := by
  obtain ⟨bs,size,need,s,_,_,_,_,reached,_,_⟩ := ServicePilotRejectionSharp.sharp
  refine ⟨bs,size,fun existsRun => ((finite_iff h f plans _ _).mp existsRun) need,?_⟩
  obtain ⟨r,mid,y,n,d,o,result⟩ := run h f plans s reached.supplied
  cases result with
  | parsed a => cases a.wire.2.1.symm.trans reached.rejected
  | rejected a bad => exact ⟨s,_,mid,y,n,d,o,.rejected a bad,rfl,bad.status,bad.bounded⟩

/-- Replacing arbitrary data after the RX cap preserves the complete wire
observation, raw charged state and work, final bytes and all GPRs. -/
theorem Result.padding {r' mid' y' n' d' o'} (left right : Bytes)
    (enough : 1626 ≤ bs.length)
    (h : Result ram x p b f plans s (bs ++ left) r mid y n d o)
    (k : Result ram x p b f plans s (bs ++ right) r' mid' y' n' d' o') :
    r = r' ∧ mid = mid' ∧ y = y' ∧ n = n' ∧ d = d' ∧
    ServicePilotLiveDecode.bytes o.out = ServicePilotLiveDecode.bytes o'.out ∧
    (o.reads,o.status) = (o'.reads,o'.status) ∧ ∀ q, q < 16 → o.out.r q = o'.out.r q := by
  obtain ⟨_,a⟩ := h.charged
  obtain ⟨_,_,_,_,_,_,base⟩ := run a.startup f plans s (ServicePilotPollRejected.enough s enough)
  obtain ⟨rfl,rfl,rfl,rfl,rfl,bytes,obs,regs⟩ := h.unique (base.append enough left)
  obtain ⟨rfl,rfl,rfl,rfl,rfl,bytes',obs',regs'⟩ := (base.append enough right).unique k
  exact ⟨rfl,rfl,rfl,rfl,rfl,bytes.trans bytes',obs.trans obs',
    fun q hq => (regs q hq).trans (regs' q hq)⟩

#print axioms Result.supplied
#print axioms finite_iff
#print axioms Result.append
#print axioms sharp
#print axioms Result.padding
end FormLang.Architecture.ServicePilotProbeStream
