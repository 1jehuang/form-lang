import FormLang.Architecture.ServiceResidentReclaimClock

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
open Scrub (reset)
private theorem late {k : Nat} {x y : XSt} (hk : 2832 ≤ k) (mem : y.m.mem = x.m.mem) :
    Change k x y := quiet mem (by intros; omega)

private def Tail (k : Nat) (p : Int) (n : Nat) := ∀ x : XSt,
  (∀ j, j < n → Hit x.m (x.r RSP + 8*j) false) → ∃ y, Slice k p x 28 y n

private theorem popStep {k n : Nat} {p : Int} (r : Nat) (hr : r ≠ RSP)
    (site : fetchX reset p = some (.pop r)) (hk : 2832 ≤ k)
    (rest : Tail (k+1) (p+1) n) : Tail k p (n+1) := by
  intro x hits
  let t := exec1 (.pop r) x
  obtain ⟨sp,_,_,mem,st⟩ := Dispatch.Low.pops [r] x (by simpa using hr) (by simp)
    (fun j hj => hits j (by simp at hj; omega))
  change t.r RSP = x.r RSP + 8 at sp
  obtain ⟨y,run⟩ := rest t (by
    intro j hj
    rw [sp, show x.r RSP + 8 + 8*j = x.r RSP + 8*(j+1) by omega]
    exact st.hit (hits (j+1) (by omega)))
  exact ⟨y,.cons site rfl (late hk mem) run⟩

private theorem epilogue : Tail 2834 22 6 := by
  refine popStep 15 (by decide) rfl (by decide) ?_
  refine popStep 14 (by decide) rfl (by decide) ?_
  refine popStep 13 (by decide) rfl (by decide) ?_
  refine popStep 12 (by decide) rfl (by decide) ?_
  refine popStep 5 (by decide) rfl (by decide) ?_
  refine popStep 3 (by decide) rfl (by decide) ?_
  exact fun x _ => ⟨x,.nil⟩

theorem unwind {x : XSt} (h : Cursor x 256) : ∃ y, Slice (16+11*256) 11 x 28 y 8 := by
  let t := exec1 (.test 11) x
  have go : next (.jz 10) 12 t = some 22 := by
    have z : x.r 11 = 0 := h.left
    simp [next,t,exec1,z]
  obtain ⟨y,run⟩ := epilogue t h.pop
  exact ⟨y,.cons (i := .test 11) (r := 12) rfl rfl (late (by decide) rfl)
    (.cons (i := .jz 10) rfl go (late (by decide) rfl) run)⟩

#print axioms unwind
end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
