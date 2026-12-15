import FormLang.Architecture.ServicePlatformRejoin

/-! Warm projection of A's saved continuation with live words, not physical fetches. -/
namespace FormLang.Architecture.ServicePlatformShimWarm
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Backend.X64ShippedPaired (staged_paired)
open Sys.KBootPages (entry root)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)

def user (out : Output) (m : Bytes) :=
  Guest.Shim.resume (ServiceRun.firstUser staged (word m)) out.user

variable {ram : Bytes} {x : XSt} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
  {retire : BootInterrupt.Hook} {B : Nat} {lsr : Nat → Nat} {o : Output} {e : Event}
  {w : XSt} {q : Output} {d : Event} {v : XSt} {out : Output}
  {p : ServiceRun.Pair staged B lsr} {m : Bytes}
  (r : ServicePlatformRejoin.Resumed ram x scratch gf retire p o e w q d v out)
  (data : ∀ j, j < 259 → word m (Placement.dataPA .a + 8*j) = entry staged (root .a+4) j)

include r data

theorem start : Guest.Call.Start staged .a (user out m) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,resume⟩ := r.joined ram
  rw [user,resume]
  exact BootSecondEntry.rebase p.a.guest.start fun j hj =>
    (data j hj).trans (p.a.guest.start.ready.data j hj).symm

theorem stage : ∃ y, Guest.Shim.Run (ServiceLoader.block out.ram 0x200000 80)
    0x200002 (user out m) 0x200050 y 12 ∧
    Guest.Shim.Post staged .a (ServiceCertificate.job staged .a) (user out m) y := by
  have s := start r data
  have cert := Backend.X64StagedPolicy.staged_certificate staged_paired staged_receipt
  have bytes := Backend.X64StagedPolicy.staged_shim
  rw [r.returned.shim,← eq_of_beq bytes]
  exact Guest.Shim.stage (ServiceCertificate.inputs cert .a) bytes s.ready s.ptr s.rsp

#print axioms start
#print axioms stage
end FormLang.Architecture.ServicePlatformShimWarm
