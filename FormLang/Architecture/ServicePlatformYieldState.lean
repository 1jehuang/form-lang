import FormLang.Architecture.ServicePlatformYieldRun
import FormLang.Architecture.ServicePlatformYieldView
import FormLang.Architecture.ServicePlatformYieldText
import FormLang.Architecture.ServicePlatformYieldWalk
import FormLang.Architecture.ServicePlatformYieldRecord
import FormLang.Architecture.ServicePlatformYieldBytes

namespace FormLang.Architecture.ServicePlatformYieldState
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformYieldText (Text)
open ServicePlatformYieldWalk (Ready)
open ServicePlatformSnapshot (physical)

/-- The exact five live code windows and root-A walks survive stack stores.
Only the first file-backed text interval is needed, not its trailing gap. -/
structure Live (m : Bytes) : Prop where
  text : Text m
  ready : Ready m

structure State (o : Output) (e : Event) : Prop where
  input : ServicePlatformYieldView.Input o e
  live : Live e.ram
  root : word e.ram 0x109008 = 0x103000
  other : word e.ram 0x109010 = 0x113000
  peer : word e.ram 0x113000 = 0x113000

variable {m n : Bytes} {o : Output} {e : Event}

theorem Live.stack (h : Live m) (same : ∀ a, a < 0x10cf08 ∨ 0x10d000 ≤ a → n a = m a) :
    Live n :=
  ⟨fun a lo hi => (same a (by omega)).trans (h.text a lo hi), h.ready.stack same⟩

/-- Read any unchanged eight-byte word, also when unaligned. -/
theorem agree {a : Nat} (same : ∀ j, a ≤ j → j < a+8 → n j = m j) : word n a = word m a := by
  have read (p k : Nat) (lo : a ≤ p) (hi : p+k ≤ a+8) : readLE n p k = readLE m p k := by
    induction k generalizing p with
    | zero => rfl
    | succ k ih => rw [readLE, readLE.eq_2 m p k, same p lo (by omega), ih _ (by omega) (by omega)]
  exact read a 8 (Nat.le_refl _) (Nat.le_refl _)

theorem state {initial ram b : Bytes} {x : XSt} {ts : List Sys.KBootPages.Tenant}
    {t : Sys.KBootPages.Tenant} {scratch : Sys.X86Trap.St} {gf retire B lsr}
    {p : ServiceRun.Pair staged B lsr}
    (h : ServicePlatform.Handoff initial ram)
    (f : ServicePlatformInitABI.Frame (ServicePlatformInitInput.input ram) x)
    (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (same : ∀ a, ServicePlatform.reserved a → b a = ServicePlatformUserSeed.backing ram
      (ServicePlatformStepMarks.marks ts (ServicePlatformInitBytes.byte x)) a)
    (d : ServicePlatformInt.Delivered ram x scratch gf retire p o e) : State o e := by
  have kept := ServicePlatformYieldBytes.kept h f ret same d
  obtain ⟨root,other,peer⟩ := ServicePlatformYieldRecord.record (m := e.ram) h
    (fun a ha => kept a (.inr ha))
  refine ⟨ServicePlatformYieldView.input ret d, ⟨?_,ServicePlatformYieldWalk.initial ret d⟩,
    root,other,peer⟩
  intro a lo hi
  have placed : physical (a-0xff000) = a := by
    rw [physical, ite_eq_left (by omega)]
    omega
  have read := ServicePlatformSnapshot.loaded h (a-0xff000) (.inl (by omega))
  rw [placed] at read
  exact (kept a (.inl (by omega))).trans read

end FormLang.Architecture.ServicePlatformYieldState
