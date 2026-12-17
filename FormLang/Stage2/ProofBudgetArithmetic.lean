import FormLang.Stage2.ProofBudgetGuestGap

/-!
# When a returning proof guest fails the arithmetic monitor

Characterize this case on the actual CPU, not on a freshly predicted
status. In slot 10 the intentionally wrapping shifts are exempt. A
monitored carry is independent of the budget at this *same* request.
It is not a conclusion about what the unmonitored executable will do.
-/
namespace FormLang.Stage2.ProofGate.Port
open Artifact (Bytes)
open LinuxExec (State Steps returnIP fetch tick)
open HostPort (Window Deep Request push Stack Mapped)
open HostPort.Invoke (Start invocation same_env)
open HostedProof (Event Guest GuestCommand)
open ProofDriver (Invocation RAM Same)
open ProofDriver.Budget (Problem)

variable {seed : Bytes} {w : Window} {d : Deep w 248} {e : Event} {m : RAM}
  {site target fuel n : Nat} {u entered z : State} {r : Invocation}

/-- A specific fetched ADD in the run, with its exact inputs, reduced
output and the remaining steps after it. -/
def CarryAt (seed : Bytes) (w : Window) (target : Nat) (entered : State) (n : Nat) (z : State) : Prop :=
  ∃ pc y before after, before+1+after = n ∧ Steps seed w.env target entered pc y before ∧
    fetch seed pc = some .addAD ∧ tick w.env pc y .addAD = some (pc+3,y.add) ∧
    y.add.cf = true ∧ 2^64 ≤ (y.reg .rax).toNat + (y.reg .rdx).toNat ∧
    (y.add.reg .rax).toNat + 2^64 = (y.reg .rax).toNat + (y.reg .rdx).toNat ∧
    Steps seed w.env (pc+3) y.add returnIP z after

private theorem field_sum (y : State) (overflow : y.add.cf = true) :
    2^64 ≤ (y.reg .rax).toNat + (y.reg .rdx).toNat ∧
    (y.add.reg .rax).toNat + 2^64 = (y.reg .rax).toNat + (y.reg .rdx).toNat := by
  have le : 2^64 ≤ (y.reg .rax).toNat + (y.reg .rdx).toNat := of_decide_eq_true overflow
  refine ⟨le,?_⟩
  change (y.reg .rax + y.reg .rdx).toNat + 2^64 = _
  rw [UInt64.toNat_add]
  have := (y.reg .rax).toNat_lt
  have := (y.reg .rdx).toNat_lt
  omega

/-- Exclude a clean guest measurement at any limit, for the same sparse
input. A smaller budget need not contain the offending instruction. -/
theorem permanently_unclear (req : Request seed w e site u) (start : Start seed d u target entered)
    (staged : Guest e.before m) (path : Steps seed w.env target entered returnIP z n)
    (bad : HostedProof.clear seed e.command (invocation d target entered n z) = false)
    (limit : Nat) : Problem seed limit e.command m := by
  apply (guest_problem_iff req start staged).mpr
  by_cases small : n ≤ limit
  · exact .inr ⟨n,z,small,path,bad⟩
  left
  rintro ⟨k,y,bound,run⟩
  obtain ⟨_,_,file⟩ := LinuxSeed.verify_iff.mp start.verified
  exact small ((path.boundary_unique file (.inl rfl) run (.inl rfl)).2.2.symm ▸ bound)

theorem guest_arithmetic (req : Request seed w e site u) (start : Start seed d u target entered)
    (path : Steps seed w.env target entered returnIP z n)
    (bad : HostedProof.clear seed e.command (invocation d target entered n z) = false) :
    CarryAt seed w target entered n z ∧
    ((e.command = 10 ∧ TermParserGuest.UnexpectedCarry seed d.window entered target n z) ∨
      e.command = 11 ∨ e.command = 12 ∨ e.command = 14) := by
  rw [←same_env d] at path
  suffices result : TermGuest.Wrapped seed d.window.env target entered n z ∧
      ((e.command = 10 ∧ TermParserGuest.UnexpectedCarry seed d.window entered target n z) ∨
        e.command = 11 ∨ e.command = 12 ∨ e.command = 14) by
    obtain ⟨⟨pc,y,pre,post,count,head,add,carry,tail⟩,kind⟩ := result
    rw [same_env] at head tail
    exact ⟨⟨pc,y,pre,post,count,head,add,rfl,carry,(field_sum _ carry).1,(field_sum _ carry).2,tail⟩,kind⟩
  rw [HostedProof.clear] at bad
  split at bad
  · rename_i term
    have addr := start.slot req
    rw [term] at addr
    have carry := (TermParserGuest.checkAdds_failure start.verified start.toEntry addr path).mp bad
    exact ⟨carry.wrapped,.inl ⟨term,carry⟩⟩
  split at bad
  · exact ⟨TermGuest.wrap_of_check path bad,.inr (by assumption)⟩
  contradiction

end FormLang.Stage2.ProofGate.Port
