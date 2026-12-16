import FormLang.Stage2.TermHeapFrame

/-!
# A complete physical frame, not a test of syntax alone

Define `Prop : Type` by the three wire pairs `(0,1) (0,0) (7,0)`.
The three allocated sorts all collide. The final type lookup has to skip
both newer rows before reusing the target pointer. All unrelated initial
memory, including memo words and the profile selector, is arbitrary.
-/
namespace FormLang.Stage2.TermHeap.Regression
open TermMemo TermKernel

def image (m : Mem) (op a : Nat) :=
  if a = 524288 then 3 else if a = 524289 then 0 else if a = 524290 then 1 else
  if a = 524291 then 0 else if a = 524292 then 0 else if a = 524293 then op else
  if a = 524294 then 0 else m a

private def seed (m : Mem) : World := ⟨0,fun a => if a = 9900 then 0 else image m 7 a⟩

private theorem seed_eq (src : Mem) (s : World) (len : s.len = 0) (zero : s.mem 9900 = 0)
    (same : ∀ a, 524288 ≤ a → a < 1600000 → s.mem a = image src 7 a) :
    s = seed s.mem := by
  obtain ⟨_,dst⟩ := s
  cases len
  unfold seed; congr 1
  funext a
  split
  · subst a; exact zero
  by_cases inside : 524288 ≤ a ∧ a ≤ 524294
  · have loaded := same a inside.1 (by omega)
    unfold image at loaded ⊢; grind
  · unfold image; grind

/-- Expose only the actual read footprint, without reducing 16,384
iterations of `clear` to check a single concrete load. -/
private theorem seeded (m) : boot (image m 7) = seed (boot (image m 7)).mem := by
  have zero : (boot (image m 7)).mem 9900 = 0 := by
    unfold boot; dsimp only; rw [cold_frame _ (by decide)]; rfl
  exact seed_eq m (boot (image m 7)) rfl zero (boot_input (image m 7))

/-- Specialize the known cursor before reducing concrete word addresses. -/
private def fresh (s : World) (n tag level : Nat) : World :=
  let m := Isa.upd s.mem 1600000 tag
  let t := put3 m (addr n) ⟨0,level,0⟩
  ⟨n+1,Isa.upd (TermCompact.install t n 9900 (min n 25000)).1 (addr n+5) 0⟩

private theorem fresh_call {s : World} {n tag level k : Nat} (len : s.len = n)
    (room : addr n < 16600000)
    (path : Search (put s 1600000 tag).mem ⟨0,level,0⟩ (s.mem 9900) 0 k) :
    Call 1600001 (put s 1600000 tag) (.intern ⟨0,level,0⟩) (fresh s n tag level) (addr n) (k+1) := by
  subst n; exact .allocate (lift := 0) rfl path room

private def afterOne (m) := fresh (seed m) 0 1 1
private def afterTwo (m) := fresh (put (afterOne m) 100000 (addr 0)) 1 0 2
private def target (m) := put (afterTwo m) 100001 (addr 1)
private def afterZero (m) := fresh (target m) 2 1 0
private def reused (m) := found (put (put (afterZero m) 100002 (addr 2)) 1600000 0) ⟨0,1,0⟩ (addr 0)
private def stack (m) := put (reused m) 100003 (addr 0)
private def committed (m) := commitWords (stack m) 0
private def final (m) := put2 (committed m) 524286 1 1

private theorem target_push (m) : Push (seed m) 100000 (sortCont 2) (.intern ⟨0,1,0⟩) (target m) 3 := by
  refine .both (t := afterOne m) (u := afterTwo m) (a := addr 0) (b := addr 1)
    (i := .intern ⟨0,2,0⟩) (l := 1) (h := 2) ?_ rfl ?_
  · exact fresh_call rfl (by decide) .endOfList
  · exact fresh_call rfl (by decide)
      (.next (p := addr 0) (by decide : addr 0 ≠ 0) (fun eq => (by decide : 1 ≠ 2) (congrArg Triple.a eq))
        .endOfList)

private theorem witness_push (m) : Push (target m) 100002 (sortCont 1) (.intern ⟨0,0,0⟩) (stack m) 6 := by
  refine .both (t := afterZero m) (u := reused m) (a := addr 2) (b := addr 0)
    (i := .intern ⟨0,1,0⟩) (l := 3) (h := 3) ?_ rfl ?_
  · exact fresh_call rfl (by decide)
      (.next (p := addr 1) (by decide : addr 1 ≠ 0) (fun eq => (by decide : 2 ≠ 0) (congrArg Triple.a eq))
        (.next (p := addr 0) (by decide : addr 0 ≠ 0) (fun eq => (by decide : 1 ≠ 0) (congrArg Triple.a eq))
          .endOfList))
  · exact .found (lift := 0) rfl
      (.next (p := addr 2) (by decide : addr 2 ≠ 0) (fun eq => (by decide : 0 ≠ 1) (congrArg Triple.a eq))
        (.next (p := addr 1) (by decide : addr 1 ≠ 0) (fun eq => (by decide : 2 ≠ 1) (congrArg Triple.a eq))
          (.matchRow (p := addr 0) (by decide : addr 0 ≠ 0) rfl))) (by decide)

private theorem wire (m : Mem) (fuel : Nat) (enough : 9 ≤ fuel) :
    Trace 524295 524289 (seed m) ⟨0,50000,100000,100000⟩ fuel
      (committed m) ⟨1,50000,100000,100000⟩ (fuel-9) := by
  have first : Action (seed m) ⟨0,50000,100000,100000⟩ 0 1 (target m)
      ⟨0,50000,100000,100002⟩ 3 := .sort (by decide) (target_push m)
  have second : Action (target m) ⟨0,50000,100000,100002⟩ 0 0 (stack m)
      ⟨0,50000,100000,100004⟩ 6 := .sort (by decide) (witness_push m)
  have third : Action (stack m) ⟨0,50000,100000,100004⟩ 7 0 (committed m)
      ⟨1,50000,100000,100000⟩ 0 :=
    .commit (kind := .defn) rfl rfl (by decide) rfl (fun h => by cases h) rfl
  refine .pair (by decide) (by decide) first (by omega) (.skip (.inl (by decide : 0 < 7))) ?_
  refine .pair (by decide) (by decide) second (by omega) (.skip (.inl (by decide : 0 < 7))) ?_
  refine .pair (by decide) (by decide) third (Nat.zero_le _) (.skip (.inr (.inr rfl))) ?_
  rw [show fuel-3-6-0 = fuel-9 by omega]
  exact .done

/-- A witness to physical acceptance, not just a conditional proof.
Only nine fuel units are consumed, including five failed chain tests. -/
theorem accepts (m : Mem) :
    Accept (image m 7) (final (boot (image m 7)).mem) ((profile (image m 7)).depth-9) := by
  let mode := profile (image m 7)
  have small : 3 ≤ mode.limit := by cases mode <;> decide
  have room : 9 ≤ mode.depth := by cases mode <;> decide
  refine .success (r := ⟨1,50000,100000,100000⟩) (u := committed (boot (image m 7)).mem)
    small ?_ (by decide) rfl rfl
  rw [show endPC (image m 7) = 524295 by simp [endPC,image]]
  have path := wire (boot (image m 7)).mem mode.depth room
  rw [← seeded m] at path
  exact path

/-- In the returned heap the target is the oldest row and the witness is
row two. Sort 2 at row one is no longer rooted. -/
theorem physical_row (m : Mem) :
    ∃ u, Accept (image m 7) u ((profile (image m 7)).depth-9) ∧ u.len = 3 ∧
      u.mem 10000 = addr 2 ∧ u.mem 10001 = addr 0 ∧
      u.mem 524286 = 1 ∧ u.mem 524287 = 1 ∧
      Cells u 10000 ⟨.sort 0,.sort 1⟩ := by
  obtain ⟨ds,h⟩ := (accepts m).sound
  have expected : verify (words (image m 7)) = .ok [⟨.defn,2,.sort 1,.sort 0⟩] := rfl
  have eq := h.hosted
  rw [expected] at eq
  cases eq
  exact ⟨_,accepts m,rfl,rfl,rfl,rfl,rfl,h.layout.globals (i := 0) rfl⟩

/-- The very same target and witness cannot be committed as a theorem. -/
theorem reject_as_theorem (m : Mem) (u left) : ¬Accept (image m 8) u left := by
  intro hit
  obtain ⟨ds,h⟩ := hit.sound
  have bad : verify (words (image m 8)) = .error 1 := rfl
  rw [h.hosted] at bad; contradiction

end FormLang.Stage2.TermHeap.Regression
