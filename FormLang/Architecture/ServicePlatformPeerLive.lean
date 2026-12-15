import FormLang.Architecture.ServicePlatformPeerData

namespace FormLang.Architecture.ServicePlatformPeerLive
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.X86Trap (St)
open Sys.KBootPages (Tenant)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)

open ServicePlatformStepMemory ServicePlatformStepRead ServiceSupervisor
open ServicePlatformSnapshot

structure Live (ram m : Bytes) : Prop where
  tables : ServicePlatformUserTables.Tables m
  code : ServicePlatformFirstCode.Text m
  kept : ServicePlatformPeerData.Kept m ram

theorem start {initial ram b : Bytes} {x : XSt} {ts : List Tenant} {t : Tenant} {scratch : St}
    {gf retire B lsr} {p : ServiceRun.Pair staged B lsr} {o : Output} {e : Event} {w : XSt}
    (h : ServicePlatform.Handoff initial ram)
    (f : ServicePlatformInitABI.Frame (ServicePlatformInitInput.input ram) x)
    (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (same : ∀ a, ServicePlatform.reserved a → b a = ServicePlatformUserSeed.backing ram
      (ServicePlatformStepMarks.marks ts (ServicePlatformInitBytes.byte x)) a)
    (s : ServicePlatformYield.Selected ram x scratch gf retire p o e w) :
    Live ram (ServicePlatformInitBytes.byte w) := by
  refine ⟨?_, ?_, ServicePlatformPeerData.kept h f ret same s⟩
  · exact ((ServicePlatformYieldWalk.initial ret s.delivered).frame (n := ServicePlatformInitBytes.byte w)
      fun a ha => s.live.outside a (by unfold ServicePlatformYieldPaid.Outside; omega)).tables
  have window (a n : Nat) (lo : 0x1000 ≤ a) (hi : a+n ≤ 0x1db4) :
      ServiceLoader.block (ServicePlatformInitBytes.byte w) (0xff000+a) n =
        ((image ram ram).extract a (a+n)).data.toList := by
    apply ServiceLoader.block_eq
    · rw [size]; omega
    intro j hj
    rw [Nat.add_assoc, read ram ram (a+j) (by unfold Window; omega), physical,
      ite_eq_left (show a+j < 0x19000 by omega)]
    exact (s.live.outside _ (by unfold ServicePlatformYieldPaid.Outside; omega)).trans
      (ServicePlatformYieldBytes.kept h f ret same s.delivered _ (.inl (by omega)))
  have cert := (admitted h ram).1
  obtain ⟨_, _, _, gate, resume⟩ := PairedImage.task_sites cert
  exact ⟨(window 0x111b 10 (by decide) (by decide)).trans
      (congrArg (fun b : ByteArray => b.data.toList) gate),
    (window 0x1337 37 (by decide) (by decide)).trans
      (congrArg (fun b : ByteArray => b.data.toList) resume),
    (window 0x135c 39 (by decide) (by decide)).trans
      (congrArg (fun b : ByteArray => b.data.toList) (PairedImage.restore_site cert))⟩

variable {ram m : Bytes}

private theorem away {n : Bytes} (l : Live ram m) (v : ServicePlatformUserTables.Tables n)
    (same : ∀ a, Outside a → (a < 0x1010c4 ∨ 0x101130 ≤ a) → n a = m a) : Live ram n := by
  refine ⟨v, l.code.transfer ?_, ?_⟩
  · intro a lo
    apply same a _ (by omega)
    intro t j _
    cases t <;> simp only [Sys.KBootPages.root] <;> omega
  · intro a key
    refine (same a ?_ (by omega)).trans (l.kept a key)
    intro t j hj
    cases t <;> simp only [Sys.KBootPages.root] <;> omega

theorem Live.write (l : Live ram m) (a v : Nat) (lo : 0x1010c4 ≤ a) (hi : a + 8 ≤ 0x101130) :
    Live ram (ServicePlatformFirstWrites.put m a v) := by
  refine away l (l.tables.write a v (by omega)) ?_
  intro j _ sep
  exact ServicePlatformFirstWrites.off m a v j (by omega)

theorem Live.pull (l : Live ram m) (t : Tenant) {pc n : Nat} {b : ByteArray}
    (pos : 0 < n) (lo : pc+n ≤ 0x103000)
    (text : ServiceLoader.block m pc n = b.data.toList) :
    ServicePlatformFirstResume.pull t pc n m b = some (b,postRam m t) ∧
      Live ram (postRam m t) := by
  cases n with
  | zero => contradiction
  | succ n =>
    obtain ⟨fetch,_,frame⟩ := windowExact l.tables.valid t pc (n+1) (.inl lo)
    rw [ServicePlatformStepMarks.repeated] at fetch frame
    refine ⟨?_, away l (l.tables.post t) (fun a o _ => frame a o)⟩
    simp [ServicePlatformFirstResume.pull,fetch,text,guard]

#print axioms start
#print axioms Live.pull
#print axioms Live.write
end FormLang.Architecture.ServicePlatformPeerLive
