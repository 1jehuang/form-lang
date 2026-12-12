import FormLang.Sys.TsoPrefix

namespace FormLang.Sys.Tso.Prefix.Test
open Isa Backend.X64 Backend.X64.TsoRefine

def sr (a : Nat) := if a = 2 then 1 else 0
def xr (q : Nat) := if q = 2 then 1 else 0
def program : List TOp := [.basic (.st 0 2),.basic (.ld 1 0)]
def c : Cfg := ⟨[⟨program,sr,[]⟩],fun _ => 0⟩
def code : List XInstr := [.leaS T GP 7,.st T 2,.leaS T GP 7,.ld 6 T]
def r1 := upd xr T 0
def r3 := upd r1 T 0
def m0 : Nat → Nat := fun _ => 0
def m1 := upd m0 0 1

def x0 : Machine := ⟨[⟨code,xr,[]⟩],m0⟩
def x1 : Machine := ⟨[⟨code.drop 1,r1,[]⟩],m0⟩
def x2 : Machine := ⟨[⟨code.drop 2,r1,[(0,1)]⟩],m0⟩
def x3 : Machine := ⟨[⟨code.drop 3,r3,[(0,1)]⟩],m0⟩
def x4 : Machine := ⟨[⟨code.drop 3,r3,[]⟩],m1⟩
def x5 : Machine := ⟨[⟨[],upd r3 6 1,[]⟩],m1⟩

theorem entry : Entry 0 c x0 := by
  refine ⟨⟨rfl,rfl,?_⟩,rfl,by decide,?_⟩
  · intro i hi hx
    have : i = 0 := by simpa [c] using hi
    subst i
    refine ⟨rfl,⟨rfl,?_⟩,rfl,.start rfl⟩
    intro a q h
    unfold homeO at h
    split at h <;> cases h <;> rfl
  · intro i hi hx
    have : i = 0 := by simpa [c] using hi
    subst i
    rfl

theorem safe : Safe 0 c := safe_of_check (by decide +kernel)

private theorem single {u v m n} (act : Local u m v n) :
    NativeStep ⟨[u],m⟩ ⟨[v],n⟩ := ⟨0,by simp,v,n,act,rfl⟩

/-- The trace explicitly stops at every instruction boundary, including an
undrained prefix and a flush between a load's LEA and MOV. -/
theorem interleaved : Trace NativeStep x0 [x0,x1,x2,x3,x4,x5] := by
  refine .next (single (.issue .addr)) (.next (single (.issue .store))
    (.next (single (.issue .addr)) (.next (single .flush)
      (.next (single (.issue .load)) (.stop _)))))

/-- Prefixes are genuinely admitted without draining or completing a MOV. -/
theorem mid_load : Trace NativeStep x0 [x0,x1,x2,x3] ∧ ¬ Done x3 := by
  refine ⟨.next (single (.issue .addr)) (.next (single (.issue .store))
    (.next (single (.issue .addr)) (.stop _))),?_⟩
  intro h
  have bad := h (x3.cpus[0]) (by simp [x3])
  contradiction

/-- The store is invisible at issue and LEA, visible at flush. The register
changes only at MOV, not when its effective address is computed. -/
theorem samples :
    ([x0,x1,x2,x3,x4,x5].map fun x => (nativeObs 0 x).mem 0) = [0,0,0,0,1,1] ∧
    ([x0,x1,x2,x3,x4,x5].map fun x => ((nativeObs 0 x).regs[0]! 1)) =
      [some 0,some 0,some 0,some 0,some 0,some 1] := by
  exact ⟨rfl,rfl⟩

/-- Exercise the general theorem on the real lowered body, not an assumed
source schedule. Its witness has the same six observations. -/
theorem matched : ∃ cs, Trace SampleStep c cs ∧
    Aligned (Related 0) cs [x0,x1,x2,x3,x4,x5] ∧
    cs.map sourceObs = [x0,x1,x2,x3,x4,x5].map (nativeObs 0) :=
  observable_trace interleaved entry.toRelated safe

/-- The existing two-CPU SB execution is also representable without losing
any of its intermediate retirements or the flush between LEA and MOV. -/
theorem concurrent_samples : ∃ y pre,
    Trace NativeStep (SB.pair true true) (pre ++ [y]) ∧ Done y ∧
    SB.result y 0 = 1 ∧ SB.result y 1 = 1 := by
  obtain ⟨y,run,done,a,b⟩ := SB.witness
  obtain ⟨pre,tr⟩ := run_samples run
  exact ⟨y,pre,tr,done,a,b⟩

#print axioms run_samples
#print axioms Aligned.right_mem
#print axioms sample_reach
#print axioms step_sim
#print axioms trace_sim
#print axioms observations
#print axioms observable_trace
#print axioms history_transfer
#print axioms trace_reachable
#print axioms invariant_transfer
#print axioms entry
#print axioms safe
#print axioms interleaved
#print axioms mid_load
#print axioms samples
#print axioms matched
#print axioms concurrent_samples
end FormLang.Sys.Tso.Prefix.Test
