import FormLang.Architecture.ServicePilotHistory
import FormLang.Architecture.ServicePilotActiveOnly
import FormLang.Architecture.ServicePilotWarmSupervisor

/-! Link the actual translation context and private memory left by a previous
pilot call to the decoded restore on its successor. The supervisor is still
a projection. Placement, saves and frame stores are successful physical word
operations, with no intervening TLB/PSC activity. Before MOV CR3, only CR3,
TLB, PSC and PKRU are imported from the previous machine, not the data cache,
predictor, or unmodeled controls. The very first entry need not have a prior
call. Nothing here grants the same result after an arbitrary context switch. -/
namespace FormLang.Architecture.ServicePilotReentry
open Backend.X64 Sys.KService
open Sys.X86Trap (St)
open Sys.KBootPages (Tenant)
open BootByteWalk (Bytes)
open ServicePilotNormal (Execution guest Started)
open ServicePilotCallerFrame (before)
open ServicePilotFrame (build)
open ServicePilotEnter (request)
open ServicePilotRecurring (Live input stage Cleared Layout)
open ServicePilotHistory (Setup Schedule Round History)
open ServicePilotLoadedRequest (placed)
open ServicePilotRetirement (pilot_checks)
open ServicePilotWitnessElf (pilot)
open ServicePilotWarmSupervisor (warm)
open ServicePilotIretReady (view view_off)
open ServicePilotGprRestore (restorePath)

structure Local (x : XSt) : Prop where
  tlb : ∀ p, p ≠ 0 → ∀ v, x.m.tlb p v = none
  psc : ∀ p, p ≠ 0 → ∀ k v, x.m.psc p k v = none
  pkru : x.m.pkru = 0
  pcid : X86.pcid x.m = 0
  cpl : x.m.cpl = 0

def Zero (x : XSt) := ∀ a, 0x107000 ≤ a → a < 0x109000 → Scrub.Low.byte x a = 0

variable {ram : Bytes} {s : Setup} {l : Layout} {x y z : XSt} {q : Request} {n i : Nat}
  {u scratch : St} {f : Schedule} {qs : List Request} {rs : List Response}

theorem returned (r : Round ram s x q y n) : Local y := by
  obtain ⟨u,v,out,k,e,rfl,rfl⟩ := r
  have ret := ServicePilotRecurring.retained pilot_checks e
  have endState : Local out := ⟨ServicePilotActiveOnly.tlb pilot_checks e,ServicePilotActiveOnly.psc e,
    ServicePilotActiveOnly.pkru pilot_checks e,ServicePilotActiveOnly.pcid_zero pilot_checks e,
    ret.cpl.trans e.exit.terminal.cpl⟩
  exact ⟨endState.tlb,endState.psc,endState.pkru,endState.pcid,endState.cpl⟩

theorem prior (h : History ram f i x qs rs y n) (more : qs ≠ []) : Live y ∧ Local y ∧ Cleared y := by
  induction h with
  | nil => contradiction
  | @cons _ _ _ _ _ qs _ _ _ step tail ih =>
    by_cases a : qs = []
    · subst qs; cases tail; exact ⟨step.returned.live,returned step,step.returned.clean⟩
    · exact ih a

abbrev frameMem (c : XSt) := (build (before c) (request c)).m.mem

/-- The warm supervisor reads the CR3 word from this call's actual frame
memory. The POP and IRET result is the machine at the very same CALL. -/
def Resumed (prev c : XSt) (u : St) : Prop :=
  ∃ v, restorePath pilot (frameMem c) (warm (frameMem c) prev.m) =
      some (v,⟨u.rip,u.cs,u.rflags,8*u.rsp,u.ss⟩) ∧
    BootCacheWalk.Ready pilot .a v ∧ v.cr3 = Sys.KBootPages.jobCR3 pilot .a ∧
    (guest pilot c u).m = {v with reg := X86.upd v.reg RSP (8*u.rsp)}

private theorem small (h : ServicePilotNormal.Input pilot q x) : (request x).count ≤ 256 := by
  change x.r 2 ≤ 256; rw [h.len]; exact h.small

theorem resume (a : Local y) (h : ServicePilotNormal.Input pilot q x)
    (start : Started pilot q x scratch u) : Resumed y x u := by
  have src := h.saved_source start.saved
  have same := ServicePilotWarmSupervisor.path pilot_checks.image src (small h) start.initial
    a.tlb a.psc a.pkru
  obtain ⟨v,path,ready,cr3,user⟩ := ServicePilotFrameMachine.path_live pilot_checks.image src
    (small h) start.initial
  exact ⟨v,same.trans path,ready,cr3,user⟩

private theorem slot (m : Nat → Nat) (t : Tenant) (j k : Nat) (hj : j < 4) (hk : k < 512) :
    view m ((Sys.KBootPages.root t+j)*4096+k) = m ((Sys.KBootPages.root t+j)*4096+8*k) := by
  have mask : ServicePilotKeptMasked.Masked ((Sys.KBootPages.root t+j)*4096+k) := by
    cases t <;> simp only [ServicePilotKeptMasked.Masked,Sys.KBootPages.root] <;> omega
  rw [view,ite_eq_left mask,BootCacheWalk.tableWordView_interprets m t j hj k hk]

/-- All normalized slots are obtained from *exactly* the preceding aligned
words, not just an A/D-equivalent table. -/
theorem slots (h : ServicePilotNormal.Input pilot q (input x q l))
    (start : Started pilot q (input x q l) scratch u)
    (t : Tenant) (j k : Nat) (hj : j < 4) (hk : k < 512) :
    (guest pilot (input x q l) u).m.mem ((Sys.KBootPages.root t+j)*4096+k) =
      x.m.mem ((Sys.KBootPages.root t+j)*4096+8*k) := by
  have keep := placed x q _ _ l.ret l.dev h.small l.hi
  have lo := l.lo
  have rng := ServicePilotTableRun.cell_range (ServicePilotTableRun.cell_of (t := t) hj hk)
  have first := slot (frameMem (input x q l)) t j k hj hk
  exact first.trans ((ServicePilotRecordLink.build_frame _ _ (small h) _ (by omega)).trans
    ((start.saved.below _ (by omega) (by omega) (by omega)).trans (keep.below _ (by omega))))

/-- At the successor CALL, all bytes after the current payload are zero,
including the entire stack page, even when the new payload is shorter. -/
theorem suffix (clean : Zero x) (h : ServicePilotNormal.Input pilot q (input x q l))
    (start : Started pilot q (input x q l) scratch u)
    (a : Nat) (lo : 0x107000 + 8*q.code.length ≤ a) (hi : a < 0x109000) :
    Scrub.Low.byte (guest pilot (input x q l) u) a = 0 := by
  have keep := placed x q _ _ l.ret l.dev h.small l.hi
  have low := l.lo
  have len : (request (input x q l)).count = q.code.length := h.len
  have base : 0x107000 + 8*(request (input x q l)).count ≤ cell a := by unfold cell; omega
  have end' : cell a < 0x109000 := by unfold cell; omega
  have unchanged := (ServicePilotFrame.staged (before (input x q l)) _ (small h) h.source
    (cell a) (by omega) end').2 base
  have mem : (guest pilot (input x q l) u).m.mem (cell a) = x.m.mem (cell a) :=
    (view_off (M := frameMem (input x q l)) (by unfold ServicePilotKeptMasked.Masked; omega)).trans
      (unchanged.trans ((start.saved.below _ (by omega) (by omega) (by omega)).trans
        (keep.below _ (by omega))))
  rw [Scrub.Low.byte,mem]; exact clean a (by omega) hi

/-- Specialized to a nonempty prefix and the next witnessed entry. No
extra cache, live table, clearance or cold-restart premise. -/
theorem successor (past : History ram f i x qs rs y n) (more : qs ≠ [])
    (start : Started pilot q (input y q l) scratch u) :
    Resumed y (input y q l) u ∧
    (∀ t j k, j < 4 → k < 512 →
      (guest pilot (input y q l) u).m.mem ((Sys.KBootPages.root t+j)*4096+k) =
        y.m.mem ((Sys.KBootPages.root t+j)*4096+8*k)) ∧
    ∀ a, 0x107000+8*q.code.length ≤ a → a < 0x109000 →
      Scrub.Low.byte (guest pilot (input y q l) u) a = 0 := by
  obtain ⟨live,cache,clean⟩ := prior past more
  have h := (stage live l start.entry.small).1
  exact ⟨resume cache h start,slots h start,suffix clean.arena h start⟩

#print axioms returned
#print axioms prior
#print axioms resume
#print axioms slots
#print axioms suffix
#print axioms successor

end FormLang.Architecture.ServicePilotReentry
