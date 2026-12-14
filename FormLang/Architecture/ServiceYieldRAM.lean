import FormLang.Architecture.ServiceResume
import FormLang.Architecture.ServiceEntry

/-! Physical RAM at the return to A. Neither supervisor projection supplies
fresh payload or job-record words. B's dispatch publishes its live token. -/
namespace FormLang.Architecture.ServiceYieldRAM
open Backend.X64 Guest BootInterrupt BootPair BootCallSite ServiceHandoff ServiceStart
open BootWrapped (stack)
open BootRestore (Retained)

private def Away (i : Bool) (p : Nat) :=
  8*result < p ∧ p ≠ 8*slot i ∧ p ≠ token i + 40 ∧ (p < stack i - 48 ∨ frame i + 168 < p)

private theorem data (i j : Bool) (k : Nat) (hk : k < 259) :
    Away i (Placement.dataPA (jobId j) + 8*k) := by
  let a := Placement.dataPA (jobId j)
  have bounds : 8*result < a ∧ (a + 2064 < token i ∨ token i + 40 < a) ∧
      (a + 2064 < stack i - 48 ∨ frame i + 168 < a) := by
    unfold a; cases i <;> cases j <;> decide
  change Away i (a + 8*k)
  have job : 8*slot i = token i := by cases i <;> decide
  unfold Away; omega

private theorem record (i j : Bool) (d : Nat) (hd : d ∈ [8,16,24,32]) :
    Away i (token j + d) := by
  have bounds : 8*result < token j ∧ (token j + 32 < token i ∨ token i ≤ token j) ∧
      (token j + 32 < token i + 40 ∨ token i + 40 < token j) ∧
      (token j + 32 < stack i - 48 ∨ frame i + 168 < token j) := by
    cases i <;> cases j <;> decide
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  have job : 8*slot i = token i := by cases i <;> decide
  unfold Away; omega

private theorem save_outside {i x} (inc : Incoming x i) (p : Nat)
    (away : p < frame i ∨ frame i + 168 < p) : (save x).m.mem p = x.m.mem p := by
  have sp : (cld x).r RSP = frame i + 120 := inc.sp
  have hits (k) (hk : k < regs.length) :
      Dispatch.Low.Hit (cld x).m ((cld x).r RSP - 8*(k+1)) true := by
    rw [sp]; change k < 15 at hk
    rw [show frame i + 120 - 8*(k+1) = frame i + (120-8*(k+1)) by omega]
    exact (operand_hits inc).2.2 true _ (by omega)
  obtain ⟨_,_,rest,_⟩ := Dispatch.Low.pushes regs (cld x) (by decide)
    (by rw [sp]; change 120 ≤ _; omega) hits
  apply rest
  rw [sp,show 8*regs.length = 120 by rfl]; omega

open BootGate Sys.X86Trap in
private theorem projected (s : XSt) (i : Bool) (u : St) (pc vec next : Nat) (gf : Nat → Nat)
    (top : 8*u.rsp0 = token i + 16384) (p : Nat) (ne : p ≠ current)
    (sep : p < frame i ∨ frame i + 168 < p) :
    let hw := deliver pc gf (prior s i u)
    (project s {push vec (push 0 hw) with rip := next}).m.mem p = s.m.mem p := by
  have size : frame i + 176 = token i + 16384 := by cases i <;> decide
  simp only [project,push,deliver,prior,Sys.X86Trap.upd,frameMem]
  have pos : 8*u.rsp0 = frame i + 176 := top.trans size.symm
  clear top size
  generalize frame i = f at pos sep
  generalize u.rsp0 = t at pos ⊢
  by_cases ha : p % 8 = 0
  · rw [ite_eq_left ha,show 8*(p/8) = p by omega]
    have low : 7 ≤ t := by omega
    have off (j : Nat) (hj : t - 7 ≤ j) (up : j < t) : p / 8 ≠ j := by omega
    rw [ite_eq_right (show p ≠ 8*(t-5-1-1+5) by omega),
      ite_eq_right (off _ (by omega) (by omega)),ite_eq_right (off _ (by omega) (by omega)),
      ite_eq_right (off _ (by omega) (by omega)),ite_eq_right (off _ (by omega) (by omega)),
      ite_eq_right (off _ (by omega) (by omega)),ite_eq_right (off _ (by omega) (by omega)),
      ite_eq_right (off _ (by omega) (by omega)),ite_eq_right ne]
  · rw [ite_eq_right ha]

private theorem gate_outside {b s i u gf x}
    (gate : BootIDT.invoke b 128 true s i
      (BootTSS.setStack (BootTSS.planned b i) u) gf = some x)
    (p : Nat) (ne : p ≠ current) (sep : p < frame i ∨ frame i + 168 < p) :
    x.m.mem p = s.m.mem p := by
  have top : 8*(BootTSS.setStack (BootTSS.planned b i) u).rsp0 = token i + 16384 := by
    change 8*((token i+16384)/8) = token i+16384
    cases i <;> decide
  unfold BootIDT.invoke at gate
  simp only [bind,Option.bind_eq_some_iff] at gate
  obtain ⟨pc,_,⟨vec,next⟩,_,_,_,gate⟩ := gate
  cases gate
  exact projected s i _ pc vec next gf top p ne sep

private theorem charge_outside {i x y} (inc : Incoming x i)
    (bypass : y = classify ((save x).set 3 ((save x).m.mem current)))
    (p : Nat) (ne : p ≠ token i + 40) : y.m.mem p = (save x).m.mem p := by
  have act := (save_correct inc).active
  rw [bypass,act]
  generalize save x = a
  have job : (a.set 3 (token i)).r 3 = token i := rfl
  have mem : (a.set 3 (token i)).m.mem = a.m.mem := rfl
  generalize a.set 3 (token i) = v at job mem ⊢
  simp only [classify,set_mem,charge,job]
  split
  · simp only [XSt.setM,X86.upd,ite_eq_right ne,mem]
  · rw [mem]

private theorem step {b i u gf s x y z retire}
    (gate : BootIDT.invoke b 128 true s i
      (BootTSS.setStack (BootTSS.planned b i) u) gf = some x)
    (inc : Incoming x i) (live : decision x i = true)
    (handled : handler ServiceResume.silent retire x = some y)
    (bypass : y = classify ((save x).set 3 ((save x).m.mem current)))
    (path : XSteps Dispatch.program 0 (issue service y) 24 z 22) :
    (∀ p, Away i p → (reload service z).m.mem p = s.m.mem p) ∧
    (reload service z).m.mem (8*slot i) = token i ∧ Retained i (save x) (reload service z) := by
  obtain ⟨w,hw,ready,_⟩ := to_call inc ServiceResume.silent retire
  rw [handled] at hw; cases hw
  rw [live] at ready
  obtain ⟨published,rest⟩ := ServiceResume.published ready path
  refine ⟨?_,published,?_⟩
  · rintro p ⟨high,job,budget,far⟩
    have cur : current < 8*result := by decide
    have base : frame i = stack i + 8 := rfl
    have sep : p < frame i ∨ frame i + 168 < p := by omega
    rw [rest _ (by omega) job (by omega),charge_outside inc bypass p budget,save_outside inc p sep]
    exact gate_outside gate p (by omega) sep
  · intro k hk
    have low : token i + 40 < frame i := by cases i <;> decide
    rw [BootRestore.dispatch_retains ready path i k hk,charge_outside inc bypass _ (by omega)]

/-- The second reload still carries both inputs and both immutable records,
plus B's live token and saved return frame. The proof uses only the observed
roundtrip, even allowing the classifier's budget write. -/
theorem preserved {b scratch gf retire u x y z v x' y' z' w}
    (h : ServiceResume.Roundtrip b scratch gf retire u x y z v x' y' z' w) :
    ServiceEntry.Ready b (reload service z').m.mem ∧ Retained true (save x') (reload service z') := by
  obtain ⟨first,_,_⟩ := step h.invokeA h.entryA h.liveA h.handlerA h.bypassA h.pathA
  obtain ⟨last,live,hold⟩ := step h.invokeB h.entryB h.liveB h.handlerB h.bypassB h.pathB
  have both (p : Nat) (away : ∀ i, Away i p) :
      (reload service z').m.mem p = BootCacheWalk.byteImageMem b p :=
    (last p (away true)).trans (first p (away false))
  exact ⟨⟨fun j k hk => both _ (fun i => data i j k hk),
    fun j d hd => both _ (fun i => record i j d hd),live⟩,hold⟩

end FormLang.Architecture.ServiceYieldRAM
