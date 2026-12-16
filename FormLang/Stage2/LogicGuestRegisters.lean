import FormLang.Stage2.LogicGuestCode
import FormLang.Stage2.LogicGuestWrites

/-! Register interfaces between concrete Sys blocks. `Exec` uses wrapping
addition. The comparison idiom cannot wrap even when one operand is the
largest RV64 word: at least one of the differences is zero. -/
namespace FormLang.Stage2.LogicGuest
open Isa SelfHost SelfHost.Stage1 AffineGuest LogicCheck

theorem small {a b : Nat} (h : a + b < 2^64) : plus a b = a + b := Nat.mod_eq_of_lt h

theorem compare_zero {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) :
    plus (a-b) (b-a) = 0 ↔ a = b := by
  rw [small (by omega)]; omega

theorem exec_nop (s : MSt) : Exec nop s s := .basic trivial

def Control (pc n p u : Nat) (v : Bool) (s : MSt) : Prop :=
  s.regs 1 = 1 ∧ s.regs 2 = 2 ∧ s.regs 3 = v.toNat ∧ s.regs 4 = pc ∧ s.regs 5 = n ∧
  s.regs 6 = p ∧ s.regs 7 = 6000 ∧ s.regs 8 = 24000 ∧ s.regs 25 = u

namespace Job
variable (j : Job)

def Entry (s : MSt) : Prop :=
  Control j.pc (j.left+1) j.addr j.used true s ∧ s.mem = j.m

def Out (v : Bool) (p u : Nat) (m : Mem) (s : MSt) : Prop :=
  Control (j.pc+3) j.left p u v s ∧ s.mem = m

def Active (v : Bool) (s : MSt) : Prop :=
  j.Out v j.addr j.used j.m s ∧ s.regs 9 = j.g.target ∧ s.regs 10 = j.g.ctx.length ∧
    s.regs 11 = j.addr+1 ∧ s.regs 26 = 50000+j.addr

def Loaded (v : Bool) (p tag a b k : Nat) (s : MSt) : Prop :=
  j.Active v s ∧ s.regs 14 = p ∧ s.regs 15 = tag ∧ s.regs 17 = a ∧ s.regs 18 = b ∧ s.regs 23 = k

def hypPtr (i : Nat) := (hyp j.g.ctx i).getD j.d.root

def hypPass (v : Bool) (i : Nat) := v && (hyp j.g.ctx i).isSome

def selected (op h : Nat) := if op ≤ 1 ∨ op = 6 then j.g.target else j.hypPtr h

def pass (op h : Nat) := if op ≤ 1 ∨ op = 6 then j.live else j.hypPass j.live h

theorem ptr_bound {p : Nat} (ok : j.d.ptr p) : p < 2^64 := by
  obtain ⟨_,_,_,node⟩ := j.d.arena.node ok
  have span := (read_triple j.d j.ram.input node).1
  unfold window at span; omega

theorem hyp_valid (i : Nat) : j.d.ptr (j.hypPtr i) := by
  unfold hypPtr
  cases hit : hyp j.g.ctx i with
  | none => exact j.d.valid
  | some x => exact (j.head.1.ctx.read hit).2.2.2

theorem selected_valid (op h : Nat) : j.d.ptr (j.selected op h) := by
  unfold selected
  split
  · exact j.head.1.valid
  · exact j.hyp_valid h

theorem pass_live {op h} (ok : j.pass op h = true) : j.live = true := by
  unfold pass hypPass at ok
  split at ok
  · exact ok
  · exact (Bool.and_eq_true_iff.mp ok).1

theorem sentinel : j.addr - 6000 = 0 ↔ j.live = false := by
  unfold addr sp live
  cases j.goals <;> simp <;> omega

/-- The postcondition before `stopOnError`. On error the guest may have
modified scratch, but will never dereference the resulting stack. -/
def Result (r : Option (Nat × List Goal)) (s : MSt) : Prop :=
  match r with
  | none => s.regs 3 = 0 ∧ At s.mem base j.d.frame
  | some (u,gs) => Control (j.pc+3) j.left (sp gs) u true s ∧ Ram j.d s.mem j.left u gs

def next (t : Tactic) : Option (Nat × List Goal) :=
  if j.live then step j.d.frame j.used j.g j.rest t else none

variable {j} {m : Mem} {v : Bool} {p u : Nat} {s : MSt} {gs : List Goal}

theorem out_result (out : j.Out v p u m s) (saved : j.Local m)
    (good : v = true → p = sp gs ∧ Ram j.d m j.left u gs) :
    j.Result (if v then some (u,gs) else none) s := by
  obtain ⟨ctl,mem⟩ := out
  cases v with
  | false => exact ⟨ctl.2.2.1, mem.symm ▸ j.kept_input saved⟩
  | true =>
    obtain ⟨rfl,ram⟩ := good rfl
    exact ⟨ctl, mem.symm ▸ ram⟩

/-- All single-goal replacements reuse the slot at the current top. -/
theorem out_replace {g' : Goal} (out : j.Out v j.addr u m s) (saved : j.Local m)
    (good : v = true → j.live = true ∧ Ram j.d m j.left u (g' :: j.rest)) :
    j.Result (if v then some (u,g' :: j.rest) else none) s := by
  apply out_result out saved
  intro ok
  obtain ⟨live,ram⟩ := good ok
  exact ⟨by rw [sp_cons, j.here live],ram⟩

end Job
end FormLang.Stage2.LogicGuest
