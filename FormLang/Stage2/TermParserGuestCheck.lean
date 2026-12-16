import FormLang.Stage2.TermParserGuestCarry

/-!
# A finite arithmetic check for the returning parser

The monitor uses the verified record translation and native entry view.
It never inspects the result flag. For an ordinary command it checks each
reached ADD in that command, then continues with the *wrapping* record
effect. The word shifts are exempt. The observed number of native steps is
sufficient fuel, not a timing estimate or an assumed parser iteration bound.
-/
namespace FormLang.Stage2.TermParserGuest
open NamedControl Isa
open LinuxExec (next effect)

namespace Monitor

def fits (s : MSt) : Instr → Bool
  | .basic (.add _ a b) => decide (s.regs a + s.regs b < 2^64)
  | _ => true

def clear (code : List Instr) : Nat → Int → MSt → Bool
  | 0, _, _ => true
  | n+1, pc, s =>
    match fetch code pc with
    | none => true
    | some op => fits s op && clear code n (next pc s op) (effect s op)

variable {code : List Instr} {pc : Int} {s t : MSt} {n k : Nat}

private theorem vacant (stop : fetch code pc = none) : Clean code pc s n := by
  intro j t h d a b path _ op
  cases path with
  | refl => cases stop.symm.trans op
  | step read _ => cases stop.symm.trans read

private theorem clear_iff : clear code n pc s = true ↔ Clean code pc s n := by
  induction n generalizing pc s with
  | zero => exact iff_of_true rfl (fun _ _ h _ _ _ _ lt => (Nat.not_lt_zero h lt).elim)
  | succ n ih =>
    rw [clear]
    cases f : fetch code pc with
    | none => exact iff_of_true rfl (vacant f)
    | some op =>
      simp only [Bool.and_eq_true,ih]
      constructor
      · rintro ⟨first,later⟩ j u h d a b path lt add
        cases path with
        | refl => cases Option.some.inj (f.symm.trans add); exact of_decide_eq_true first
        | step read tail =>
          cases Option.some.inj (f.symm.trans read)
          exact later tail (Nat.lt_of_succ_lt_succ lt) add
      · intro safe
        refine ⟨?_,fun _ _ _ _ _ _ path lt => safe (.step f path) (Nat.succ_lt_succ lt)⟩
        cases op with
        | basic b =>
          cases b with
          | add => exact decide_eq_true (safe .refl (Nat.zero_lt_succ _) f)
          | _ => rfl
        | _ => rfl

/-- Check every source cursor at this record address. The zero-width
labels have no additions to check and may share a PC with a shift. -/
def visit (code : List Instr) (pc : Int) (s : MSt) : Nat → Cursor → Bool
  | _, [] => true
  | k, cmd :: tail =>
    (if (k : Int) = pc ∧ shift (cmd :: tail) = false then
      clear code (rows (NamedScalar.view 23 s) (cmd :: tail)) pc s else true) &&
    visit code pc s (k+cmd.width) tail

private theorem visit_iff {p : Cursor} : visit code pc s k p = true ↔
    ∀ pre q, p = pre ++ q → (↑(k+size pre) : Int) = pc → shift q = false →
      Clean code pc s (rows (NamedScalar.view 23 s) q) := by
  induction p generalizing k with
  | nil =>
    refine iff_of_true rfl ?_
    intro pre q eq _ _
    obtain ⟨_,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
    intro _ _ h _ _ _ _ lt
    exact (Nat.not_lt_zero h lt).elim
  | cons cmd tail ih =>
    rw [visit,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨head,rest⟩ pre q eq addr regular
      cases pre with
      | nil =>
        cases eq
        rw [size,Nat.add_zero] at addr
        rw [ite_eq_left ⟨addr,regular⟩] at head
        exact clear_iff.mp head
      | cons l pre =>
        obtain ⟨rfl,more⟩ := List.cons.inj eq
        rw [size,← Nat.add_assoc] at addr
        exact rest pre q more addr regular
    · intro all
      constructor
      · split
        · rename_i cond
          exact clear_iff.mpr (all [] _ rfl cond.1 cond.2)
        · rfl
      · intro pre q eq addr regular
        exact all (cmd :: pre) q (by rw [List.cons_append,eq])
          (by rw [size,← Nat.add_assoc]; exact addr) regular

private def Every (pc : Int) (s : MSt) :=
  ∀ ⦃j t k⦄, Records program.code pc s j t k → visit program.code j t 0 B.entry = true

private theorem every_iff : Every 0 s ↔ Safe s := by
  constructor
  · intro all q t k here regular path
    obtain ⟨pre,eq⟩ := here
    exact visit_iff.mp (all path) pre q eq (by rw [Nat.zero_add,offset_at eq]) regular
  · intro safe j t k path
    apply visit_iff.mpr
    intro pre q eq addr regular
    rw [Nat.zero_add,← offset_at eq] at addr
    subst j
    exact safe ⟨pre,eq⟩ regular path

private theorem every_end (s : MSt) : Every program.code.length s := by
  intro j t k path
  cases path with
  | refl => exact visit_iff.mpr fun _ _ _ _ _ => vacant (fetch_end _)
  | step read _ => rw [fetch_end] at read; contradiction

private theorem every_step {op : Instr} (f : fetch program.code pc = some op) :
    Every pc s ↔ visit program.code pc s 0 B.entry = true ∧ Every (next pc s op) (effect s op) := by
  constructor
  · intro all
    exact ⟨all .refl,fun _ _ _ tail => all (.step f tail)⟩
  · rintro ⟨head,rest⟩ j t k path
    cases path with
    | refl => exact head
    | step read tail => cases Option.some.inj (f.symm.trans read); exact rest tail

def replay : Nat → Int → MSt → Bool
  | 0, pc, _ => (fetch program.code pc).isNone
  | fuel+1, pc, s =>
    match fetch program.code pc with
    | none => true
    | some op => visit program.code pc s 0 B.entry && replay fuel (next pc s op) (effect s op)

private theorem replay_iff (path : Records program.code pc s program.code.length t k) :
    replay n pc s = true ↔ k ≤ n ∧ Every pc s := by
  induction k generalizing n pc s with
  | zero =>
    cases path
    refine iff_of_true ?_ ⟨Nat.zero_le _,every_end _⟩
    cases n <;> rw [replay,fetch_end] <;> rfl
  | succ k ih =>
    cases path with
    | step f tail =>
      cases n with
      | zero =>
        rw [replay,f]
        exact iff_of_false Bool.false_ne_true (fun h => Nat.not_succ_le_zero k h.1)
      | succ n =>
        rw [replay,f,every_step f]
        simp only [Bool.and_eq_true,ih tail,Nat.succ_le_succ_iff]
        exact ⟨fun ⟨h,b,e⟩ => ⟨b,h,e⟩,fun ⟨b,h,e⟩ => ⟨h,b,e⟩⟩

end Monitor

open LinuxSeed
open LinuxExec (Entry State Guest Rel place returnIP)

variable {bs : Artifact.Bytes} {w : LinuxExec.Window} {x y initial : State} {start n : Nat}

private theorem count_le {pc dst : Int} {s t : MSt} {k : Nat}
    (g : Guest bs 10 start program.code) (rel : Rel w initial s x)
    (run : LinuxExec.Steps bs w.env (place start pc) x returnIP y n)
    (path : Records program.code pc s dst t k) : k ≤ n := by
  obtain ⟨_,_,file,_⟩ := g.embedded
  induction path generalizing x n with
  | refl => exact Nat.zero_le _
  | @step _ a op _ _ _ f _ ih =>
    have one := g.record f rel
    split at one
    · obtain ⟨z,first,related⟩ := one
      obtain ⟨m,tail,eq⟩ := after_native file first run
      have := ih related tail
      have := (LinuxExec.ticks_bounds (g.fetched f).1 a).1
      omega
    · obtain ⟨_,exit,_⟩ := g.failure one
      have bad := (run.boundary_unique file (.inl rfl) exit (.inr rfl)).1
      exact (show returnIP ≠ 0x177 by decide).elim bad

/-- Check only the arithmetic of the staged program. Fuel is the observed
number of primitive instructions, even though the monitor iterates by row. -/
def checkAdds (n : Nat) (s : MSt) : Bool := Monitor.replay n 0 s

theorem checkAdds_iff (ok : verify bs = true) (entry : Entry w x)
    (addr : address bs 10 = some (imageBase+start)) (run : LinuxExec.Steps bs w.env start x returnIP y n) :
    checkAdds n (LinuxExec.view w x) = true ↔ Safe (LinuxExec.view w x) := by
  obtain ⟨_,ip,g⟩ := verified_guest ok
  have same : ip = start := Nat.add_left_cancel (Option.some.inj (g.address.symm.trans addr))
  subst ip
  obtain ⟨_,_,path,_⟩ := verified_records ok entry addr run
  have bound := count_le (pc := 0) g entry.rel run path
  rw [checkAdds,Monitor.replay_iff path,and_iff_right bound,Monitor.every_iff]

theorem checkAdds_failure (ok : verify bs = true) (entry : Entry w x)
    (addr : address bs 10 = some (imageBase+start)) (run : LinuxExec.Steps bs w.env start x returnIP y n) :
    checkAdds n (LinuxExec.view w x) = false ↔ UnexpectedCarry bs w x start n y := by
  rw [Bool.eq_false_iff,ne_eq,checkAdds_iff ok entry addr run,safe_iff ok entry addr run]
  exact Classical.not_not

end FormLang.Stage2.TermParserGuest
