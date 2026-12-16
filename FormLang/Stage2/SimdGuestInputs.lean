import FormLang.Stage2.SimdGuestWindow
import FormLang.Stage2.LinuxExecStage
import FormLang.Stage2.ProofDriverMemory

/-! Non-vacuity of the host-side SIMD invocation. Install the counted
words on physical RAM using ordinary translated qword updates. This is a
state construction, not execution of the caller's `stage_*` loops. -/
namespace FormLang.Stage2.SimdGuest.Host
open Hardware Hardware.MemoryAccess LinuxSeed
open LinuxExec (State bank arena Owned)

variable {w : Window} {x original : State} {s : Isa.MSt} {a : Nat} {ws : List Nat}

def install (w : Window) (x : State) : Nat → List Nat → State
  | _, [] => x
  | k, v :: vs => install w {x with mem := w.put x.mem (lower k) v} (k+1) vs

theorem Rel.install (h : Rel w original s x) (room : a + ws.length ≤ guestWords)
    (fits : ∀ v ∈ ws, v < 2^64) :
    Rel w original {s with mem := ProofDriver.write s.mem a ws} (Host.install w x a ws) := by
  induction ws generalizing a s x with
  | nil => exact h
  | cons v vs ih =>
    rw [List.length_cons] at room
    rw [List.forall_mem_cons] at fits
    have put := h.put (a := a) (by omega) (UInt64.ofNat v)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits.1] at put
    exact ih (a := a+1) put (by omega) fits.2

namespace Witness
open LinuxExec.Staging (phys ps env stack)

private theorem addr (a : Nat) (ha : a < guestWords) :
    lower a + 8 ≤ guestBase ∧ lower a % 8 = 0 := by
  unfold lower hostBase guestBase
  unfold guestWords at ha; omega

private theorem low (a : Nat) (ha : a < guestWords) (k : Access) :
    resolve env k (lower a) 8 = .ok (ps (lower a)) := by
  apply (resolve_ok_iff ..).mpr
  refine ⟨List.length_range',?_⟩
  intro i hi
  unfold ps at hi ⊢
  rw [List.getElem_range']
  rw [List.length_range'] at hi
  have bound := (addr a ha).1
  unfold guestBase at bound
  have va : ¬lower a+i ≥ 2^47 := by omega
  have pa : ¬phys (lower a+i) ≥ 2^48 := by unfold phys; omega
  have eq : phys (lower a+i) = phys (lower a) + 2*i := by unfold phys; omega
  rw [← eq]
  cases k <;> simp [check,env,va,pa] <;> rfl

/-- One translation of both halves, including a straddling stack bank. -/
def window : Window where
  toWindow := LinuxExec.Staging.window
  lowRead := fun a h => low a h .read
  lowWrite := fun a h => low a h .write
  lowDistinct := fun _ _ => List.nodup_range' 2
  lowApart := by
    intro a b _ _ diff p inB inA
    change p ∈ ps (lower b) at inB
    change p ∈ ps (lower a) at inA
    obtain ⟨i,hi,left⟩ := List.mem_range'.mp inB
    obtain ⟨j,hj,right⟩ := List.mem_range'.mp inA
    unfold phys lower at left right; omega
  separate := by
    intro a b ha hb p inB inA
    have up : guestBase ≤ b := by
      change Owned stack b ∨ b = stack at hb
      rcases hb with own | rfl
      · cases own <;> simp only [bank,arena,stack,guestBase] <;> omega
      · decide
    change p ∈ ps b at inB
    change p ∈ ps (lower a) at inA
    obtain ⟨i,hi,left⟩ := List.mem_range'.mp inB
    obtain ⟨j,hj,right⟩ := List.mem_range'.mp inA
    have := (addr a ha).1
    unfold phys at left right; omega

def initial (ram : Ram) := ((LinuxExec.Staging.initial ram).set .r14 hostWords.toUInt64).set
  .r15 hostBase.toUInt64

theorem entry (ram : Ram) : Entry window (initial ram) :=
  ⟨rfl,rfl,rfl,rfl,rfl,(LinuxExec.Staging.entry ram).ret⟩

theorem input (ram : Ram) (room : a + ws.length ≤ guestWords) (fits : ∀ v ∈ ws, v < 2^64) :
    Entry window (install window (initial ram) a ws) ∧
    SelfHost.At (view window (install window (initial ram) a ws)).mem a ws := by
  have placed := (entry ram).rel.install room fits
  exact ⟨placed.toEntry,fun k hk => (placed.ram (a+k) (by omega)).trans (ProofDriver.write_at k hk)⟩

end Witness
end FormLang.Stage2.SimdGuest.Host
