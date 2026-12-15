import FormLang.Architecture.ServicePlatformExitReport

namespace FormLang.Architecture.ServicePlatformResetArgs
open Backend.X64 Backend.X64.Dispatch

/-- Register and flag effects only. The operand load also touches both caches. -/
def args (x : XSt) : XSt :=
  let p := x.m.mem (x.r 3+24) % 2^64
  let v := ((x.set RSP (x.r RSP-8)).set 7 (p/8)).set 6 1024
  {v with cf := decide (p/4%2=1), zf := decide (p/8=0)}

private theorem restore (r : Nat → Nat) (a p q : Nat) :
    X86.upd (X86.upd (X86.upd (X86.upd r 14 a) 7 p) 14 (r 14)) 7 q = X86.upd r 7 q := by
  funext i
  by_cases h : i = 14
  · subst i; rfl
  · by_cases k : i = 7 <;> simp [X86.upd,h,k]

theorem eq {x : XSt} (hit : Low.Hit x.m (x.r 3+24) false)
    (small : x.m.mem (x.r 3+24) < 2^64) :
    Low.touch (args x) (x.r 3+24) = BootExitToReset.arguments x := by
  let t := x.set RSP (x.r RSP-8)
  have hit' : Low.Hit t.m (t.r 3+24) false := hit
  unfold args BootExitToReset.arguments
  dsimp only
  rw [Nat.mod_eq_of_lt small, Low.load t 7 _ hit']
  have reg := restore t.m.reg (t.r 3+24) (t.m.mem (t.r 3+24)) (t.m.mem (t.r 3+24) / 8)
  let p := t.m.mem (t.r 3+24)
  exact congrArg (fun r => { (Low.touch t (t.r 3+24)) with
    m := { (Low.touch t (t.r 3+24)).m with reg := X86.upd r 6 1024 }
    cf := decide (p/4%2=1), zf := decide (p/8=0) }) reg.symm

-- A TLB hit need not be a data-cache hit. Omitting `touch` breaks equality.
private def cold : XSt :=
  { m := { reg := fun _ => 0, mem := fun _ => 0, cr3 := 0, tlb := fun _ _ => some 0,
           btb := fun _ => none, specCtrl := 0 } }

example : Low.Hit cold.m (cold.r 3+24) false ∧ cold.m.mem (cold.r 3+24) < 2^64 ∧
    args cold ≠ BootExitToReset.arguments cold := by
  have hit : Low.Hit cold.m (cold.r 3+24) false := ⟨by decide, 0,rfl,rfl,rfl,rfl⟩
  refine ⟨hit,by decide,fun h => ?_⟩
  rw [← eq hit (by decide)] at h
  have bad : (none : Option Nat) = some (X86.ctag 24) :=
    congrArg (fun x : XSt => x.m.dc (X86.cset 24)) h
  contradiction

end FormLang.Architecture.ServicePlatformResetArgs
