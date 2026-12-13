import FormLang.Sys.TsoControlProjection

namespace FormLang.Sys.Tso.Control.Fence.Test

private def ld : Instr := .effect (.basic (.ld 2 1))
private def st : Instr := .effect (.basic (.st 0 3))

-- The initial load is hazardous only via the back edge.
private def loop : List Instr := [ld,st,.branchZero 2 0]
example : site loop 0 = true := by decide
example : (place loop)[0]? = some (.effect .mfence) := by
  rw [guard _ 0 (by decide),show site loop 0 = true by decide]; rfl
example : (place loop)[5]? = some (.branchZero 2 0) := by
  exact payload loop 2 (by decide)

-- One arm skips the store. Both incoming edges must enter the guard.
private def join : List Instr := [.branchZero 4 3,st,.jump 3,ld]
example : site join 3 = true := by decide
example : (place join)[1]? = some (.branchZero 4 6) := by exact payload join 0 (by decide)
example : (place join)[5]? = some (.jump 6) := by exact payload join 2 (by decide)
example : (place join)[6]? = some (.effect .mfence) := by
  rw [guard _ 3 (by decide),show site join 3 = true by decide]; rfl

-- Dirty input to a branch must reach both successors, not just fallthrough.
example : site [st,.branchZero 4 3,.effect .mfence,ld] 3 = true := by decide
example : site [st,.branchZero 4 3,ld,.effect .mfence] 2 = true := by decide

-- No extra fences on clean paths, including cycles and a draining RMW.
example : site [ld,st,.effect .mfence,.jump 0] 0 = false := by decide
example : site [st,.effect (.basic .fence),ld] 2 = false := by decide
example : site [st,.effect (.xchg 1 2 3),ld] 2 = false := by decide
example : (place [ld])[0]? = some (.jump 1) := by
  rw [guard _ 0 (by decide),show site [ld] 0 = false by decide]; rfl

-- A real control step returns to the guard with a pending store. Flush and
-- MFENCE are separately scheduled before the load becomes current.
private def cpu (pc : Nat) (b : List (Nat × Nat)) : Cpu :=
  { image := place loop, pc := pc, buf := b }

example (m : Nat → Nat) : Local (cpu 5 [(0,0)]) m (cpu 0 [(0,0)]) m := by
  exact .branch (payload loop 2 (by decide))

example (m : Nat → Nat) : Local (cpu 0 [(0,0)]) m (cpu 0 []) (Isa.upd m 0 0) := .flush

example (m : Nat → Nat) : Local (cpu 0 []) m (cpu 1 []) m := by
  have h := guard loop 0 (by decide)
  rw [show site loop 0 = true by decide] at h
  exact .effect h rfl

-- The guarded loop's PC 5 is the original back-edge PC 2. A scheduled
-- flush at the guard is not erased, but the empty-buffer MFENCE is.
private def before (m : Nat → Nat) : Machine := ⟨[cpu 5 [(0,0)]],m⟩
private def after (m : Nat → Nat) : Machine := ⟨[cpu 1 []],Isa.upd m 0 0⟩

example (m : Nat → Nat) : Run (before m) (after m) := by
  have b : Local (cpu 5 [(0,0)]) m (cpu 0 [(0,0)]) m :=
    .branch (payload loop 2 (by decide))
  have f : Local (cpu 0 [(0,0)]) m (cpu 0 []) (Isa.upd m 0 0) := .flush
  have a : Local (cpu 0 []) (Isa.upd m 0 0) (cpu 1 []) (Isa.upd m 0 0) := by
    have g := guard loop 0 (by decide)
    rw [show site loop 0 = true by decide] at g
    exact .effect g rfl
  exact .step (y := ⟨[cpu 0 [(0,0)]],m⟩) ⟨0,by change 0 < 1; decide,_,_,b,rfl⟩
    (.step (y := ⟨[cpu 0 []],Isa.upd m 0 0⟩) ⟨0,by change 0 < 1; decide,_,_,f,rfl⟩
      (.step ⟨0,by change 0 < 1; decide,_,_,a,rfl⟩ (.refl _)))

#print axioms pending_guard
#print axioms place_safe
end FormLang.Sys.Tso.Control.Fence.Test
