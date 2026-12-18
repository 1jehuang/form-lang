import FormLang.Architecture.BootDispatch
import FormLang.Architecture.BootCarve
import FormLang.Sys.KAdmission
import FormLang.Sys.KGuest
import FormLang.Sys.KReady
import FormLang.Sys.KScrub

/-!
Contracts for the checked Form leaves, independently of the source tree's
association and of the host ABI. No generator, native backend or Sys.Core.
Leaf.check in KernelArtifact transports these to the words of the freshly compiled image.
The statement is a proof witness, not the executable input to the build.
-/
namespace FormLang.Architecture.KernelLeaf
open Isa Sys

structure Leaf where
  witness : Stmt
  pre : MSt → Prop
  post : MSt → MSt → Cost Res → Prop
  total : ∀ s, pre s → ∃ t c, Eval witness s t c ∧ post s t c

open KScrub in
def reset : Leaf where
  witness := scrub
  pre _ := True
  post s t c := Cleared s t (s.regs 1) ∧ Preserved s t ∧ c = scrubCost (s.regs 1)
  total s _ := by
    obtain ⟨t, ev, erased, frame⟩ := scrub_spec s
    exact ⟨t, _, ev, erased, frame, rfl⟩

def invoke : Leaf where
  witness := KGuest.guest
  pre s := s.regs 0 < 256
  post := KGuest.Contract
  total := KGuest.guest_correct

open BootDispatch in
def dispatch : Leaf where
  witness := BootDispatch.dispatch
  pre := separated
  post s t c := footprint s t ∧ c = price selected (decide (s.mem (s.regs 1) = 0)) ∧
    separated t ∧ t.regs = upd s.regs 16 (s.mem (s.regs 1))
  total s h := by
    obtain ⟨t, ev, mem, sep, regs⟩ := selected_eval s h
    exact ⟨t, _, ev, mem, rfl, sep, regs⟩

open KAdmission in
def account (owner : Tenant) (slot : Bool) (op : Op) : Leaf where
  witness := transition owner slot op
  pre _ := True
  post s u _ := Result owner slot op s u ∧
    (Valid s.mem → Valid u.mem ∧ Frame owner slot s.mem u.mem)
  total s _ := by
    obtain ⟨u, c, ev, post⟩ := transition_spec owner slot op s
    exact ⟨u, c, ev, post, fun h => (machine_safe (t := owner) (b := slot) (op := op)
      h (compile_run ev)).2⟩

open KReady Kernel in
def ready (N i : Nat) : Leaf where
  witness := schedule
  pre s := s.regs 0 = N ∧ Ring N s.mem ∧ i < N ∧ s.mem CUR = rec i
  post s u c :=
    ((∃ k, k < N ∧ First s.mem (s.regs 1) N i k ∧
      c = hitCost k ∧ Selected s u (candidate N i k)) ∨
      ((∀ j, j < N → flag s.mem (s.regs 1) j = 0) ∧ c = missCost N ∧ Idle s u)) ∧
    (∀ a, a ≠ CUR → u.mem a = s.mem a) ∧ Ring N u.mem ∧
    (∀ D j, flag u.mem D j = flag s.mem D j) ∧
    (∀ r, r < 16 ∨ 24 < r → u.regs r = s.regs r)
  total s h := by
    obtain ⟨hn, hr, hi, hc⟩ := h
    rcases schedule_spec s hn hr hi hc with ⟨k,u,lt,first,run,out⟩ | ⟨all,u,run,out⟩
    · obtain ⟨frame,ring,flags⟩ := isolated hr (.inl ⟨_,out⟩)
      exact ⟨u, _, run.1, .inl ⟨k,lt,first,rfl,out⟩, frame, ring, flags, register_frame run⟩
    · obtain ⟨frame,ring,flags⟩ := isolated hr (.inr out)
      exact ⟨u, _, run.1, .inr ⟨all,rfl,out⟩, frame, ring, flags, register_frame run⟩

open KCarve in
def carve : Leaf where
  witness := BootCarve.allocator
  pre := Separate
  post s t c := Preserved s t ∧
    if s.regs 2 ≤ remaining s then Success s t ∧ c = hitCost else Failure s t ∧ c = missCost
  total s h := by
    by_cases fit : s.regs 2 ≤ remaining s
    · obtain ⟨t, ev, frame, post⟩ := carve_fit s h fit
      exact ⟨t, _, ev, frame, by rw [ite_eq_left fit]; exact ⟨post, rfl⟩⟩
    · obtain ⟨t, ev, frame, post⟩ := carve_miss s (Nat.lt_of_not_ge fit)
      exact ⟨t, _, ev, frame, by rw [ite_eq_right fit]; exact ⟨post, rfl⟩⟩

end FormLang.Architecture.KernelLeaf
