import FormLang.Stage2.TermParserGuestCode

/-!
# Execution and prefix cancellation in the resolved slot 10 program

`key` is a rolling hash. `val` is intentionally shifted through bit 63.
These additions have **word** semantics, even on successful inputs. Other
arithmetic uses the named semantics with an explicit native safety cut.
The trace counts source commands (including labels), not instructions.
-/
namespace FormLang.Stage2.TermParserGuest
open NamedControl

def setReg (s : St) (r : Fin 23) (v : Nat) : St :=
  {s with regs := fun i => if i = r then v else s.regs i}

def store (s : St) (p v : Nat) : St := {s with mem := Isa.upd s.mem p v}

def wraps : NamedScalar.Line 23 → Bool
  | .assign d (.bin (.reg _) .add (.reg _)) => d == R.val || d == R.key
  | .assign d (.bin (.bin (.reg _) .add (.reg _)) .add (.reg _)) => d == R.key
  | _ => false

def assigned (s : St) (d : Fin 23) (e : NamedScalar.Expr 23 true) : St :=
  let v := e.eval s
  setReg s d (if wraps (.assign d e) then v % 2^64 else v)

def post (p : Cursor) (s t : St) : St :=
  match p with
  | .scalar (.assign d e) :: _ => assigned s d e
  | _ => t

inductive Trace : Cursor → St → Cursor → St → Nat → Prop where
  | refl {p s} : Trace p s p s 0
  | step {p q r s t u c k} : Step B.entry p s q t c → Trace q (post p s t) r u k →
      Trace p s r u (k+1)

def Run (p : Cursor) (s : St) (q : Cursor) (t : St) : Prop :=
  ∃ k, Trace p s q t k

namespace Run
variable {p q r : Cursor} {s t u : St} {l : Label} {a : Test 23} {x : NamedParse.Bytes}
  {i : Fin 23} {addr e : NamedScalar.Expr 23 true}

theorem refl : Run p s p s := ⟨_, .refl⟩

theorem step {c} (one : Step B.entry p s q t c) (tail : Run q (post p s t) r u) : Run p s r u := by
  obtain ⟨_, path⟩ := tail
  exact ⟨_, .step one path⟩

theorem trans (head : Run p s q t) (tail : Run q t r u) : Run p s r u := by
  obtain ⟨_, path⟩ := head
  induction path with
  | refl => exact tail
  | step h _ ih => exact step h (ih tail)

theorem assign (tail : Run p (assigned s i e) q t) :
    Run (.scalar (.assign i e) :: p) s q t := step .scalar tail

theorem store (tail : Run p (TermParserGuest.store s (addr.eval s) (e.eval s)) q t) :
    Run (.scalar (.store addr e) :: p) s q t := step .scalar tail

theorem label (tail : Run p s q t) : Run (.label x :: p) s q t := step .label tail

theorem jump (tail : Run l.cursor s q t) : Run (.jump l.bytes :: p) s q t :=
  step (.jump l.anchor) tail

theorem yes (hit : a.holds s = true) (tail : Run l.cursor s q t) :
    Run (.branch a l.bytes :: p) s q t := step (.yes l.anchor hit) tail

theorem no (miss : a.holds s = false) (tail : Run p s q t) :
    Run (.branch a x :: p) s q t := step (.no miss) tail

end Run

private theorem same_target {p q a b : Cursor} {x : NamedParse.Bytes}
    (distinct : (labels (p ++ .label x :: a)).Nodup)
    (eq : p ++ .label x :: a = q ++ .label x :: b) : a = b := by
  have late (r : Cursor) (l : Cmd 23) (tail : Cursor) :
      (labels (l :: r ++ .label x :: tail)).Nodup → l ≠ .label x := by
    rintro h rfl
    rw [List.cons_append, labels, List.filterMap_cons, Cmd.binds, List.nodup_cons] at h
    exact h.1 (label_mem.mpr (by simp))
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact (List.cons.inj eq).2
    | cons h q => exact False.elim (late q h b (eq ▸ distinct) (List.cons.inj eq.symm).1)
  | cons h p ih =>
    cases q with
    | nil => exact False.elim (late p h a distinct (List.cons.inj eq).1)
    | cons l q =>
      apply ih _ (List.cons.inj eq).2
      rw [List.cons_append,labels,List.filterMap_cons] at distinct
      split at distinct
      · exact distinct
      · exact (List.nodup_cons.mp distinct).2

set_option maxRecDepth 4096 in
theorem unique_labels : (labels B.entry).Nodup := by decide +kernel

private theorem deterministic {p q r : Cursor} {s t u : St} {c d}
    (left : Step B.entry p s q t c) (right : Step B.entry p s r u d) : q = r ∧ t = u := by
  cases left with
  | jump h => cases right with
    | jump g => exact ⟨same_target (h ▸ unique_labels) (h.symm.trans g),rfl⟩
  | yes h hit => cases right with
    | yes g _ => exact ⟨same_target (h ▸ unique_labels) (h.symm.trans g),rfl⟩
    | no miss => rw [hit] at miss; contradiction
  | no miss => cases right with
    | yes _ hit => rw [hit] at miss; contradiction
    | no => exact ⟨rfl,rfl⟩
  | scalar | label => cases right; exact ⟨rfl,rfl⟩

variable {p q : Cursor} {s t u : St}

theorem Run.after (whole : Run p s B.halt u) (first : Run p s q t) : Run q t B.halt u := by
  obtain ⟨_,path⟩ := first
  induction path with
  | refl => exact whole
  | step one _ ih =>
    obtain ⟨_,rest⟩ := whole
    cases rest with
    | refl => cases one
    | step head tail =>
      obtain ⟨rfl,rfl⟩ := deterministic one head
      exact ih ⟨_,tail⟩

/-- The reported status is all that is used here. Driver acceptance also
requires a nonzero length and frame guards. -/
structure Success (p : Cursor) (s u : St) : Prop where
  run : Run p s B.halt u
  status : u.mem 524286 = 0

theorem Success.after (ok : Success p s u) (first : Run p s q t) : Success q t u :=
  ⟨ok.run.after first,ok.status⟩

theorem Success.halt (ok : Success B.halt s u) : s.mem 524286 = 0 := by
  obtain ⟨⟨_,path⟩,status⟩ := ok
  cases path with
  | refl => exact status
  | step one _ => cases one

theorem Success.reject (ok : Success p s u) (path : Run p s B.halt t)
    (failed : t.mem 524286 ≠ 0) : False := failed (ok.after path).halt

theorem Success.eq (ok : Success B.halt s u) : s = u := by
  obtain ⟨⟨_,path⟩,_⟩ := ok
  cases path with
  | refl => rfl
  | step one _ => cases one

theorem Success.invalid (ok : Success B.invalid s u) (failed : s.mem 524286 ≠ 0) : False :=
  ok.reject (.store (.store (.label .refl))) failed

theorem Success.deep (ok : Success B.deep s u) : False :=
  (ok.after (q := B.invalid) (.store (.label .refl))).invalid (by exact (by decide : (4:Nat) ≠ 0))

theorem Success.unknown (ok : Success B.unknown s u) : False :=
  (ok.after (q := B.invalid) (.store (.jump .refl))).invalid (by exact (by decide : (2:Nat) ≠ 0))

theorem Success.duplicate (ok : Success B.duplicate s u) : False :=
  (ok.after (q := B.invalid) (.store (.jump .refl))).invalid (by exact (by decide : (3:Nat) ≠ 0))

end FormLang.Stage2.TermParserGuest
