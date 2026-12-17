import FormLang.Stage2.TermGuestNativeCheck

/-!
# Localizing the ADD monitor within a fetched record

`Before` is about strict prefixes, so it composes across a transfer even
when the target starts with another arithmetic instruction. `linear` checks
only that the opcodes before the last fall through and none is ADD. The
last opcode can branch. The data accesses are still primitive LinuxExec
steps and can fail in a non-admissible environment.
-/
namespace FormLang.Stage2.HostPort.Replay
open Artifact (Bytes)
open Hardware.MemoryAccess (Env)
open LinuxExec (State Steps Op Block fetch tick)
open TermGuest (NoCarry)

variable {bs : Bytes} {e : Env} {pc j k n m : Nat} {x y z : State} {op : Op} {ops : List Op}

def Before (bs : Bytes) (e : Env) (pc : Nat) (x : State) (n : Nat) : Prop :=
  ∀ ⦃ip u k⦄, Steps bs e pc x ip u k → k < n → fetch bs ip = some .addAD → u.add.cf = false

private theorem cancel (pre : Steps bs e pc x j y n) (path : Steps bs e pc x k z m) (le : n ≤ m) :
    Steps bs e j y k z (m-n) := by
  induction pre generalizing m with
  | refl => exact path
  | step f t _ ih =>
    cases path with
    | refl => omega
    | step f' t' tail =>
      cases Option.some.inj (f.symm.trans f')
      cases Option.some.inj (t.symm.trans t')
      rw [Nat.succ_sub_succ_eq_sub]; exact ih tail (by omega)

theorem Before.trans (h : Before bs e pc x n) (pre : Steps bs e pc x j y n)
    (last : Before bs e j y m) : Before bs e pc x (n+m) := by
  intro ip u i path lt hit
  by_cases early : i < n
  · exact h path early hit
  exact last (cancel pre path (by omega)) (by omega) hit

theorem Before.finish (h : Before bs e pc x n) (pre : Steps bs e pc x j y n)
    (last : NoCarry bs e j y) : NoCarry bs e pc x := by
  intro ip u i path hit
  by_cases early : i < n
  · exact h path early hit
  exact last (cancel pre path (by omega)) hit

theorem Before.one (read : fetch bs pc = some op) (ok : op ≠ .addAD ∨ x.add.cf = false) :
    Before bs e pc x 1 := by
  intro ip u i path lt hit
  cases path with
  | refl => exact ok.resolve_left (fun no => no (Option.some.inj (read.symm.trans hit)))
  | step => omega

private def plain : Op → Bool
  | .nop | .mfence | .movabs _ | .loadA _ | .loadD _ | .saveA _ | .subAD | .sbbDD | .notD |
    .andAD | .cmpALimit | .testA | .loadAt | .storeAt => true
  | _ => false

private theorem map_pc {α : Type} {v : Option α} {f : α → State}
    (t : v.map (fun a => (k,f a)) = some (j,y)) : j = k := by
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp t
  exact (congrArg Prod.fst eq).symm

private theorem fall (straight : plain op = true) (t : tick e pc x op = some (j,y)) :
    j = pc+op.len := by
  cases op <;> first | contradiction | (cases t; rfl) | skip
  all_goals rw [tick] at t; exact map_pc t

def linear : List Op → Nat → Bool
  | _, 0 => true
  | [], _+1 => false
  | op :: tail, m+1 => decide (op ≠ .addAD) && (m == 0 || plain op) && linear tail m

theorem straight (block : Block bs pc ops) (h : linear ops n = true) : Before bs e pc x n := by
  induction n generalizing pc ops x with
  | zero => exact fun _ _ i _ lt => (Nat.not_lt_zero i lt).elim
  | succ n ih =>
    cases ops with
    | nil => contradiction
    | cons op tail =>
      simp only [linear,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at h
      intro ip u i path lt hit
      cases path with
      | refl => exact (h.1.1 (Option.some.inj (block.head.symm.trans hit))).elim
      | @step _ _ _ next v _ _ k read step rest =>
        cases Option.some.inj (read.symm.trans block.head)
        have nextPC := fall (h.1.2.resolve_left (by omega)) step
        subst next
        exact ih block.tail h.2 rest (by omega) hit

end FormLang.Stage2.HostPort.Replay
