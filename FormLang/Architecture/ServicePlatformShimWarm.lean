import FormLang.Architecture.ServicePlatformRejoin

/-! Warm projection of the saved tenant continuation with live words, not physical fetches. -/
namespace FormLang.Architecture.ServicePlatformShimWarm
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Backend.X64ShippedPaired (staged_paired)
open Sys.KBootPages (Tenant entry root)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)

def user (out : Output) (m : Bytes) :=
  Guest.Shim.resume (ServiceRun.firstUser staged (word m)) out.user

def userAt (t : Tenant) (out : Output) (m : Bytes) : XSt :=
  match t with
  | .a => user out m
  | .b => Guest.Shim.resume (BootSecondEntry.user staged (word m)) out.user

theorem stage_at (t : Tenant) {out : Output} {m : Bytes}
    (s : Guest.Call.Start staged t (userAt t out m))
    (shim : ServiceLoader.block out.ram 0x200000 80 = Guest.Shim.expected) :
    ∃ y, Guest.Shim.Run (ServiceLoader.block out.ram 0x200000 80)
      0x200002 (userAt t out m) 0x200050 y 12 ∧
      Guest.Shim.Post staged t (ServiceCertificate.job staged t) (userAt t out m) y := by
  have cert := Backend.X64StagedPolicy.staged_certificate staged_paired staged_receipt
  have bytes := Backend.X64StagedPolicy.staged_shim
  rw [shim,← eq_of_beq bytes]
  exact Guest.Shim.stage (ServiceCertificate.inputs cert t) bytes s.ready s.ptr s.rsp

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
  exact stage_at .a (out := out) (m := m) (start r data) r.returned.shim

#print axioms stage_at
#print axioms start
#print axioms stage
end FormLang.Architecture.ServicePlatformShimWarm
