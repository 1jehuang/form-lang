import Lean
import FormLang.Backend.X64GuardBytes

namespace FormLang.Backend.X64.TsoCfg.GuardTrace.Regression
open Isa Sys.Tso Control.Fence

private def zero : Nat → Nat := fun _ => 0
private def one := upd zero 0 1
private def loop : List Control.Instr :=
  [.effect (.basic (.ld 0 1)), .effect (.basic (.st 1 0)), .branchZero 0 0]
private def source : Control.Machine := ⟨[⟨loop,2,zero,[(0,1)]⟩],zero⟩

private theorem inv : Control.Inv source := by
  refine ⟨fun _ => Nat.zero_le _,?_⟩
  intro u hu
  simp [source] at hu
  subst u
  refine ⟨?_,fun _ => Nat.zero_le _,?_⟩
  · intro o ho
    simp [loop] at ho
    rcases ho with rfl | rfl <;> trivial
  · intro w hw
    simp at hw
    subst w
    exact Nat.le_refl _

private def image : List XInstr :=
  [.mfence, .ld 0 1, .jmp 1, .st 1 0, .jmp 1, .test 0, .jz (-6)]
example : lower (place loop) = image := rfl

private def pending (pc : Int) (z : Bool) : Machine :=
  ⟨[⟨image,pc,zero,[(0,1)],z⟩],zero⟩
private def drained (pc : Int) (r : Nat → Nat) : Machine :=
  ⟨[⟨image,pc,r,[],true⟩],one⟩
private def samples := [pending 4 false, pending 5 false, pending 6 true,
  drained 6 zero, drained 0 zero, drained 1 zero, drained 2 one]

private theorem single {u v m n} (act : Local u m v n) :
    Step ⟨[u],m⟩ ⟨[v],n⟩ := ⟨0,by simp,v,n,act,rfl⟩

/-- Skip guard, TEST, flush, taken JZ to the loop's MFENCE guard, load. -/
theorem execution : Prefix.Trace Step (compileMachine (transform source)) samples := by
  change Prefix.Trace Step (pending 4 false) samples
  apply Prefix.Trace.next (single (.issue (.jump (o := 1) rfl rfl)))
  apply Prefix.Trace.next (single (.issue (.test (r := 0) rfl)))
  apply Prefix.Trace.next (single .flush)
  apply Prefix.Trace.next (single (.issue (.branch (o := -6) rfl rfl)))
  apply Prefix.Trace.next (single (.issue (.data (i := .mfence) rfl .fence)))
  apply Prefix.Trace.next (single (.issue (.data (i := .ld 0 1) rfl .load)))
  exact .stop _

theorem replay : ∃ ss, Prefix.Trace Sample source ss ∧ Prefix.Aligned Observes ss samples :=
  GuardTrace.compile_trace execution inv

private def pinned : List UInt8 := [
  0x0f,0xae,0xf0, 0x48,0x8b,0x01, 0xe9,0,0,0,0, 0x48,0x89,0x01,
  0xe9,0,0,0,0, 0x48,0x85,0xc0, 0x0f,0x84,0xe4,0xff,0xff,0xff]

theorem admitted : GuardTrace.admit loop pinned = true := by decide +kernel
example : GuardTrace.admit loop (pinned.drop 3) = false := by decide +kernel
example : GuardTrace.admit loop (pinned.set 24 0xe5) = false := by decide +kernel
example : GuardTrace.emit [.effect (.basic (.ld 16 1))] = none := by decide +kernel
example : GuardTrace.emit [.effect (.basic (.sub 1 2 3))] = none := by decide +kernel

-- Include a real nonempty source run starting at the first guard with
-- empty queues. The reached MOV is decoded at byte offset three.
private def clean : Control.Machine := ⟨[⟨loop,0,zero,[]⟩],zero⟩
private def atLoad : Machine := ⟨[⟨image,1,zero,[],false⟩],zero⟩

theorem decoded_load : (atLoad.cpus[0]).buf = [] ∧
    dec ((pinned.map UInt8.toNat).drop 3) = some (.ld 0 1,3) := by
  have ok : Control.Inv clean := by
    refine ⟨inv.1,?_⟩
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨(inv.2 _ (.head _)).1,fun _ => Nat.zero_le _,by simp [Control.QueueBounded]⟩
  have run : Prefix.Trace Step (compileMachine (transform clean))
      [compileMachine (transform clean),atLoad] :=
    .next (single (.issue (.data (i := .mfence) rfl .fence))) (.stop _)
  exact load_bytes run ok (by simp [clean]) (x := atLoad) (by simp) 0
    (by decide) (by decide) (bytes := pinned) admitted (rd := 0) (ra := 1) rfl

open Lean in
run_meta do
  for n in #[``transform_inv, ``observations, ``GuardTrace.compile_trace, ``GuardTrace.load_drained, ``GuardTrace.decoded,
             ``GuardTrace.load_bytes, ``decoded_load, ``replay] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"{n}: {axs}"

end FormLang.Backend.X64.TsoCfg.GuardTrace.Regression
