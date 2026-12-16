import FormLang.Architecture.ServiceResidentState
import FormLang.Architecture.ServiceResidentWipe

/-! Terminal projection from a live controller state. This does not establish
control flow to the terminal entry, OUT delivery, or physical erasure. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Controller
open Backend.X64 BootByteWalk Sys.KBootPages
open ServicePilotLiveDecode (bytes)
open ServiceResidentWipe (wipe route observe memory finish)

theorem resident_wipe : ServiceResidentWipe.check resident := by
  simp only [ServiceResidentWipe.check, Bool.and_eq_true, checked_slice]
  decide +kernel

theorem packed (x : XSt) (a : Nat) (aligned : a % 8 = 0) :
    word (bytes x) a = x.m.mem a % 256^8 := by
  have chunk (k j : Nat) (le : j+k ≤ 8) :
      readLE (bytes x) (a+j) k = x.m.mem a / 256^j % 256^k := by
    induction k generalizing j with
    | zero => simp [readLE, Nat.mod_one]
    | succ k ih =>
      have digit : (bytes x (a+j)).toNat = x.m.mem a / 256^j % 256 := by
        simp only [bytes, Scrub.Low.byte, Isa.getB, show cell (a+j) = a by unfold cell; omega,
          show (a+j)%8 = j by omega, Nat.pow_one, UInt8.toNat_ofNat', Nat.mod_mod]
      rw [readLE,digit,Nat.add_assoc,ih (j+1) (by omega),Nat.pow_succ 256 j,
        ← Nat.div_div_eq_div_mul,show 256^(k+1) = 256 * 256^k from Nat.pow_succ']
      exact Nat.mod_mul.symm
  simpa [word] using chunk 8 0 (by decide)

theorem fits (b : ByteArray) (a n : Nat) : Sys.KBootPages.le b a n < 256^n := by
  induction n generalizing a with
  | zero => simp [Sys.KBootPages.le]
  | succ n ih =>
    rw [Sys.KBootPages.le,Nat.pow_succ]
    have := (b[a]?.getD 0).toNat_lt
    specialize ih (a+1)
    omega

/-- A/D differences preserve the high bits, so packing cannot truncate a live entry. -/
theorem table_ready {x : XSt} (h : ServicePilotTableBridge.ByteTables resident x.m.mem) :
    ServiceResidentPages.Ready resident (bytes x) := by
  refine ⟨resident_pages, ?_⟩
  intro t l hl i hi
  rw [BootCacheWalk.tableWordView_interprets _ t l hl i hi, packed _ _ (by omega)]
  have eq := h t l hl i hi
  rw [Nat.mod_eq_of_lt]
  · exact eq
  · have high := eq.1
    have bound : entry resident (root t + l) i < 256^8 := fits _ _ _
    omega

theorem source_ready {x : XSt} (h : ServicePilotFrameMachine.Source resident x) :
    ServiceResidentPages.Ready resident (bytes x) :=
  table_ready h.entries

structure Terminal (x : XSt) : Prop where
  post : ∀ clean, ServiceResidentWipe.Post resident clean (bytes x)
  ready : ServiceResidentPages.Ready resident (bytes x)
  after : ServiceResidentPages.Ready resident (wipe resident (bytes x))
  controller : let eax := UInt32.ofNat (x.r 0)
    let clean := route resident eax
    (observe resident clean (memory (wipe resident (bytes x))) = some 0x10 ↔ eax = 1) ∧
    ∀ q, q < 16 → finish resident x.r (if clean then 0x10 else 0x11) q =
      if q = 0 then (if clean then 0x10 else 0x11) else if q = 4 then 0x11b020 else 0

theorem Live.terminal {ram nonce n s fs x} (l : Live ram nonce n s fs x) : Terminal x := by
  have ready := source_ready l.ready.source
  have post := fun clean => ServiceResidentWipe.terminal resident_wipe clean (bytes x)
  exact ⟨post, ready, ServiceResidentWipe.ready resident_wipe ready,
    ServiceResidentWipe.controller resident_wipe _ _, (post _).gpr x.r⟩

theorem Terminal.private_zero {x : XSt} (h : Terminal x) (t : Tenant) (a : Nat)
    (inside : privateByte t a) : wipe resident (bytes x) a = 0 := by
  have zero := (h.post true).erased.arenas t (a - ServiceResidentPages.arena t)
    (by unfold privateByte at inside; unfold ServiceResidentPages.arena; omega)
  rwa [ServiceResidentPages.arena, Nat.add_sub_of_le inside.1] at zero

#print axioms packed
#print axioms fits
#print axioms table_ready
#print axioms source_ready
#print axioms Live.terminal
#print axioms Terminal.private_zero
end FormLang.Architecture.ServiceResidentWitnessElf.Controller
