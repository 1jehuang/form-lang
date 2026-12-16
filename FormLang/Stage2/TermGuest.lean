import FormLang.Stage2.TermGuestLinux
import FormLang.Stage2.LinuxExecCheckers

/-!
# The production term checker, from the verified Linux call to heap soundness

The verified image and private call boundary determine the guest program,
register bank and input. `Safe` retains the existing Form-side reachable
address and addition bounds. Neither termination, an assumed answer, a
staged derivation nor a second heap trace is needed. This proves soundness,
not completeness: address comparison and exhausted physical resources can
reject an abstractly valid frame. Staging, the launcher, hardware and the
provenance of the source snapshot remain separate obligations.
-/
namespace FormLang.Stage2.TermGuest
open LinuxSeed LinuxExec

variable {bs : Artifact.Bytes} {w : Window} {x y : State} {start n : Nat}

/-- One entire no-port call (including RET) from the entry in the verified
seed. Rejection publishes zero and an exact prefix-based declaration index.
Success constructs `TermHeap.Accept` on the original and returned memories. -/
theorem verified_run (ok : verify bs = true) (entry : Entry w x) (safe : Safe w x) :
    ∃ start n y t, address bs 11 = some (imageBase+start) ∧
      Steps bs w.env start x returnIP y (n+1) ∧ Returned w x t y start ∧
      Verdict (view w x).mem t.mem := by
  obtain ⟨out,⟨c,path⟩,result⟩ := (execute (NamedScalar.view 21 (view w x))).resolve_left
    (no_overflow ok entry safe)
  obtain ⟨a,k,z,t,addr,steps,post,eq,_⟩ := verified_named ok listed rfl (by decide)
    (verified_code ok).1 entry path safe
  have mem : t.mem = out.mem := congrArg NamedScalar.State.mem eq
  exact ⟨a,k,z,t,addr,steps,post,by rw [mem]; exact result⟩

/-- Any actual return from that address observes the proved verdict. -/
theorem verified_return (ok : verify bs = true) (entry : Entry w x) (safe : Safe w x)
    (addr : address bs 11 = some (imageBase+start)) (steps : Steps bs w.env start x returnIP y n) :
    ∃ t, Returned w x t y start ∧ Verdict (view w x).mem t.mem := by
  obtain ⟨a,k,z,t,addr',run,post,result⟩ := verified_run ok entry safe
  have same : a = start := Nat.add_left_cancel (Option.some.inj (addr'.symm.trans addr))
  subst a
  obtain ⟨_,_,file⟩ := verify_iff.mp ok
  obtain ⟨_,rfl,_⟩ := run.boundary_unique file (.inl rfl) steps (.inl rfl)
  exact ⟨t,post,result⟩

/-- Transfer the *observed* acceptance to the word trace. The whole RAM
window agrees, including relocated pointers, continuation words and memo
cells, not merely the two published output words. -/
theorem accept_of_return (ok : verify bs = true) (entry : Entry w x) (safe : Safe w x)
    (addr : address bs 11 = some (imageBase+start)) (steps : Steps bs w.env start x returnIP y n)
    (flag : (view w y).mem 524287 = 1) :
    ∃ u left, TermHeap.Accept (view w x).mem u left ∧ (view w y).mem 524286 = u.mem 524286 ∧
      ∀ a, a < guestWords → (view w y).mem a = u.mem a := by
  obtain ⟨t,post,result⟩ := verified_return ok entry safe addr steps
  rcases result with ⟨bad,_⟩ | ⟨u,left,accepted,mem⟩
  · have zero : (view w y).mem 524287 = 0 := (post.ram 524287 (by decide)).trans bad
    exact (Nat.zero_ne_one (zero.symm.trans flag)).elim
  · have same (a) (ha : a < guestWords) : (view w y).mem a = u.mem a :=
      (post.ram a ha).trans (congrFun mem a)
    exact ⟨u,left,accepted,same _ (by decide),same⟩

theorem accept_of_report (ok : verify bs = true) (entry : Entry w x) (safe : Safe w x)
    (report : Reports bs 11 w x 1) : ∃ u left, TermHeap.Accept (view w x).mem u left := by
  obtain ⟨_,_,_,addr,steps,flag⟩ := report
  obtain ⟨u,left,accept,_⟩ := accept_of_return ok entry safe addr steps flag
  exact ⟨u,left,accept⟩

/-- The executable and declarative checker conclusions use the *observed*
number of declarations and the original counted input. -/
theorem checked_return (ok : verify bs = true) (entry : Entry w x) (safe : Safe w x)
    (addr : address bs 11 = some (imageBase+start)) (steps : Steps bs w.env start x returnIP y n)
    (flag : (view w y).mem 524287 = 1) :
    TermKernel.check (TermHeap.words (view w x).mem) ((view w y).mem 524286) = true ∧
    ∃ u left ds, TermHeap.Verified (view w x).mem u left ds ∧
      (view w y).mem 524286 = ds.length ∧
      (∀ a, a < guestWords → (view w y).mem a = u.mem a) := by
  obtain ⟨u,left,accept,count,same⟩ := accept_of_return ok entry safe addr steps flag
  obtain ⟨ds,verified⟩ := accept.sound
  exact ⟨by rw [count]; exact accept.check,u,left,ds,verified,count.trans verified.count,same⟩

end FormLang.Stage2.TermGuest
