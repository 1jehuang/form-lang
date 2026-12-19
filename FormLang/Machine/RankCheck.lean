import FormLang.Machine.LocalRank
import FormLang.Machine.CallMiss

/-! Check the current source operation only. Do not walk the call chain
    or unroll large memory regions. A reported conflict concerns a requested
    extent, not necessarily the bytes a short hardware operation would write. -/
namespace FormLang.Machine.RankCheck
open Proc GateOrigins DepthGraph DepthData Supervisor Session LocalRank

private instance (k m bp a b) : Decidable (Values k m bp a b) := by
  unfold Values; infer_instance

def site (k : Kernel.Image) (g : Frame) (d : Site) : Bool :=
  match d.stmt with
  | .call q _ => decide (Values k g.mem g.bp (kind d.owner) (classify k q))
  | _ => true

def ready (k : Kernel.Image) (g : Frame) : Option Route → Bool
  | some (.site d) => site k g d
  | _ => true

def offset (f : File) (x : Out) (top : Nat) (r : Option Route) : Option Nat :=
  (Access.span x top r).bind (CallMiss.first f)

inductive Obstacle where
  | rank (pc : Nat)
  | write (pc index : Nat)
  deriving BEq, Repr

def check (f : File) (k : Kernel.Image) (s : State Out) : Option Obstacle :=
  match s.out.next with
  | .outside .. => none
  | .inside x =>
    let r := locate k x.pc
    if ready k x.frame r then (offset f x s.top r).map (.write x.pc) else some (.rank x.pc)

variable {f : File} {k : Kernel.Image} {s : State Out} {pc j : Nat}

theorem site_iff {g d} : site k g d = true ↔ Call k g d := by
  cases e : d.stmt <;> simp [site, Call, e]

theorem ready_iff {g r} : ready k g r = true ↔ ∀ d, r = some (.site d) → Call k g d := by
  cases r with
  | none => simp [ready]
  | some t => cases t <;> simp [ready,site_iff]

theorem offset_iff {x top r} : offset f x top r = none ↔
    Access.safe f (Access.span x top r) = true := by
  unfold offset
  cases Access.span x top r with
  | none => exact iff_of_true rfl rfl
  | some p => exact CallMiss.absent

theorem check_iff : check f k s = none ↔ Now k s ∧ PagedUser.Internal f k s := by
  cases e : s.out.next with
  | outside => simp [check,Now,PagedUser.Internal,e]
  | inside x =>
    simp only [check,Now,PagedUser.Internal,e,Node.inside.injEq,forall_eq']
    rw [← ready_iff,← offset_iff]
    split <;> simp_all

theorem rank (out : check f k s = some (.rank pc)) :
    ∃ x d q vs, s.out.next = .inside x ∧ x.pc = pc ∧ locate k pc = some (.site d) ∧
      d.stmt = .call q vs ∧ ¬Values k x.frame.mem x.frame.bp (kind d.owner) (classify k q) := by
  cases e : s.out.next with
  | outside => simp [check,e] at out
  | inside x =>
    simp only [check,e] at out
    split at out
    · simp at out
    · rename_i no
      cases out
      rw [ready_iff] at no
      simp only [Call, Classical.not_forall] at no
      obtain ⟨d,loc,q,vs,call,fail⟩ := no
      exact ⟨x,d,q,vs,rfl,rfl,loc,call,fail⟩

theorem write (out : check f k s = some (.write pc j)) :
    ∃ x p, s.out.next = .inside x ∧ x.pc = pc ∧ Access.span x s.top (locate k pc) = some p ∧
      j < p.count ∧ Window.area f p.lo p.hi (p.base + UInt64.ofNat j) ∧
      ∀ a < j, ¬Window.area f p.lo p.hi (p.base + UInt64.ofNat a) := by
  cases e : s.out.next with
  | outside => simp [check,e] at out
  | inside x =>
    simp only [check,e] at out
    split at out
    · simp only [offset,Option.map_eq_some_iff,Option.bind_eq_some_iff,Obstacle.write.injEq] at out
      obtain ⟨_,⟨p,eq,hit⟩,rfl,rfl⟩ := out
      exact ⟨x,p,rfl,rfl,eq,CallMiss.earliest hit⟩
    · cases out

end FormLang.Machine.RankCheck
