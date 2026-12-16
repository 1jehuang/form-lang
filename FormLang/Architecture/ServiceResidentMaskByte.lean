import FormLang.Architecture.ServiceResidentMaskShape

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

variable {st d : Status} {c : Core} {i cx : Nat}

theorem Text.got {v : UInt8} (t : Text c.base.m.mem)
    (bp : c.bp = 0x11afce ∨ c.bp = 0x11afcf) : Text (got c v).base.m.mem := by
  have keep (a k : Nat) (lo : 0x11e428 ≤ a) :
      ServiceLoader.block (Prime.image (Mask.got c v).base.m.mem) a k =
      ServiceLoader.block (Prime.image c.base.m.mem) a k := by
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext j
    unfold Prime.image Mask.got
    rw [ServiceResidentPacked.store_frame _ _ _ _ (by unfold cell; omega)]
  exact ⟨(keep _ _ (by decide)).trans t.poll, (keep _ _ (by decide)).trans t.exit,
    (keep _ _ (by decide)).trans t.read, (keep _ _ (by decide)).trans t.guard⟩

theorem byte (t : Text c.base.m.mem) (sp : c.sp = 0x11af90)
    (bp : c.bp = 0x11afce ∨ c.bp = 0x11afcf) (r : c.r12 = 0x3f8) :
    At st d 8 c 0x11e48f i cx (got c (d c.rx))
      (if c.bp = 0x11afce then 0x11e428 else 0x11e4a6) i 0 := by
  intro ax dx z f
  have u := t.got (v := d c.rx) bp
  refine ⟨0x11afd0, 0x3f8, c.bp+1 == 0x11afd0, f, ?_⟩
  refine logStep (at_11e48f t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e493 t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e496 t) rfl (by decide) (by simp only [port,act,point,r]; decide) trivial ?_
  have inc : (c.bp+1)%2^64 = c.bp+1 := Nat.mod_eq_of_lt (by omega)
  have prev : Enroll.prev (c.bp+1) = c.bp := by rcases bp with h|h <;> rw [h] <;> rfl
  simp only [act,point,inc,show c.r12 % 2^32 = 0x3f8 by rw [r],
    show (0x3f8 % 65536 == 0x3fd) = false by decide,
    Bool.false_eq_true, ite_false]
  refine logStep (at_11e497 t) rfl (by decide) rfl (by simpa only [Permit,prev] using bp) ?_
  simp only [act,prev,Hello.low]
  change Trail st d 4 (point (got c (d c.rx)) 0x11e49a i (Hello.sampled ax (d c.rx)) cx
    0x3f8 (c.bp+1 == 0) f) _
  refine logStep (at_11e49a u) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e49f u) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e4a1 u) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e4a4 u) rfl (by decide) rfl trivial ?_
  simp only [Trail,act,point,got,sp]
  rcases bp with h|h <;> rw [h] <;> rfl

#print axioms Text.got
#print axioms byte
end FormLang.Architecture.ServiceResidentWitnessElf.Mask
