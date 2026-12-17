import FormLang.Stage2.HostedCompileSimdStage

/-!
# Slot 23: compiler result and SIMD admission

`route` is in source order. On a low ISA cursor the raw cursor is still
in `w`. On a bad ELF cursor the width store has already occurred, but not
the payload count store. A zero plan bypasses even the zero-width test.
-/
namespace FormLang.Stage2.HostedCompile.Simd
open ProofDriver
open Assemble (counter)

structure Exit where
  code : Code
  state : St
  events : List Event

def vectorRoute (s : St) (k : Exit) : Exit :=
  if width s = 0 ∨ width s > 65536 then ⟨B.halt,testing s,[]⟩
  else if s.mem 22020095 ≤ 5248000 ∨ s.mem 22020095 > 5489664 then ⟨B.halt,withEnd s,[]⟩
  else k

def route (s : St) (k : Exit) : Exit :=
  if s.mem 18874367 < 2097152 then ⟨B.halt,withCursor s,[]⟩
  else if width s > 4 * s.regs R.n then ⟨B.halt,scalar s,[]⟩
  else if s.mem 8500000 = 0 then ⟨B.final_image,scalar s,[]⟩
  else vectorRoute s k

variable {s : St} {m : RAM} {k : Exit}

@[simp] theorem scalar_width (s : St) : (scalar s).regs R.w = width s := by
  simp [scalar,setReg,HostPort.setReg]

private theorem slotReg {s t : St} {p q : Code} {a : Fin (2^64)} {r : Fin 23} {v : Nat}
    {es : List Event} (value : s.regs r = v) (tail : Run p (store s a.val v) q t es)
    (off : a.val ≠ 9999 := by exact of_decide_eq_true rfl)
    (small : a.val < 33554432 := by exact of_decide_eq_true rfl) :
    Run (.scalar (.store (.lit a) (.reg r)) :: p) s q t es := by
  subst v
  exact Run.slot tail off small

private theorem subtract {s t : St} {p q : Code} {a : Fin (2^64)} {r : Fin 23} {v n : Nat}
    {es : List Event} (value : s.regs r = v) (amount : a.val = n)
    (tail : Run p (setReg s r (v - n)) q t es) :
    Run (.scalar (.assign r (.bin (.reg r) .sub (.lit a))) :: p) s q t es := by
  subst n v
  exact Run.assign ⟨trivial,trivial⟩ tail

private theorem finishHeader (pre : Input s) :
    Run (B.compiled.drop 14) (withEnd s) B.stage_rows (counter (header s) (header s).mem 0) [] := by
  have endPtr : (withEnd s).regs R.limit = s.mem 22020095 := rfl
  have size : (setReg (withEnd s) R.limit (limit s)).regs R.limit = limit s := by
    simp [setReg,HostPort.setReg]
  have safe : 8500000 < 33554432 := by decide
  have add : 8500003 + s.mem 8500000 < 2^64 := by have := pre.plan; omega
  exact subtract endPtr (n := 5248000) rfl (slotReg size
    (Run.assign ⟨trivial,⟨trivial,safe⟩,add⟩ (Run.assign trivial (Run.label Run.refl))))

private theorem vector (pre : Input s) (ok : FormOK s) (plan : s.mem 8500000 ≠ 0)
    (tail : Ready s → Run B.stage_rows (counter (header s) (header s).mem 0) k.code k.state k.events) :
    Run (B.compiled.drop 6) (scalar s) (vectorRoute s k).code (vectorRoute s k).state
      (vectorRoute s k).events := by
  have w : (testing s).regs R.w = width s := scalar_width s
  unfold vectorRoute
  refine Run.slot ?_
  by_cases zero : width s = 0
  · rw [ite_eq_left (show width s = 0 ∨ width s > 65536 from .inl zero)]
    exact Run.yes (l := .halt) (decide_eq_true (w.trans zero)) trivial trivial Run.refl
  have nz : (testing s).regs R.w ≠ 0 := by rwa [w]
  refine Run.no (decide_eq_false nz) trivial trivial ?_
  by_cases big : width s > 65536
  · rw [ite_eq_left (show width s = 0 ∨ width s > 65536 from .inr big)]
    have gt : (testing s).regs R.w > 65536 := by rwa [w]
    exact Run.yes (l := .halt) (decide_eq_true gt) trivial trivial Run.refl
  rw [ite_eq_right (not_or_intro zero big)]
  have small : ¬ (testing s).regs R.w > 65536 := by rwa [w]
  have plus : 16777216 + 5242880 < 2^64 := by decide
  have rd : 16777216 + 5242880 - 1 < 33554432 := by decide
  have endPtr : (store (testing s) 8500001 (width s)).mem (16777216 + 5242880 - 1) =
      s.mem 22020095 := rfl
  refine Run.no (decide_eq_false small) trivial trivial (slotReg w
    (assignValue ⟨trivial,trivial,plus⟩ (v := 16777216 + 5242880) rfl
      (assignValue ⟨⟨trivial,trivial⟩,rd⟩ endPtr ?_)))
  by_cases low : s.mem 22020095 ≤ 5248000
  · rw [ite_eq_left (show s.mem 22020095 ≤ 5248000 ∨ s.mem 22020095 > 5489664 from .inl low)]
    exact Run.yes (l := .halt) (decide_eq_true low) trivial trivial Run.refl
  refine Run.no (decide_eq_false low) trivial trivial ?_
  by_cases high : s.mem 22020095 > 5489664
  · rw [ite_eq_left (show s.mem 22020095 ≤ 5248000 ∨ s.mem 22020095 > 5489664 from .inr high)]
    exact Run.yes (l := .halt) (decide_eq_true high) trivial trivial Run.refl
  rw [ite_eq_right (not_or_intro low high)]
  have ready : Ready s := ⟨ok,plan,by omega,by omega,by omega,by omega⟩
  exact Run.no (decide_eq_false high) trivial trivial (Run.silentThen (finishHeader pre) (tail ready))

/-- An arbitrary continuation may be used once its exact pre-call tests
are discharged. All other outcomes are silent, including the scalar case. -/
theorem enter (pre : Input s) (k : Exit)
    (tail : Ready s → Run B.stage_rows (counter (header s) (header s).mem 0) k.code k.state k.events) :
    Run B.compiled s (route s k).code (route s k).state (route s k).events := by
  have rd : s.regs R.image - 1 < 33554432 := by rw [pre.image]; decide
  have load : (store s 75 36).mem (s.regs R.image-1) = s.mem 18874367 := by rw [pre.image]; rfl
  unfold route
  refine Run.slot (assignValue ⟨⟨trivial,trivial⟩,rd⟩ load ?_)
  by_cases low : s.mem 18874367 < 2097152
  · rw [ite_eq_left low]
    exact Run.yes (l := .halt) (decide_eq_true low) trivial trivial Run.refl
  rw [ite_eq_right low]
  have got : (withCursor s).regs R.w = s.mem 18874367 := rfl
  refine Run.no (decide_eq_false low) trivial trivial (subtract got (n := 2097152) rfl ?_)
  have n := pre.bound
  have two : s.regs R.n + s.regs R.n < 2^64 := by omega
  have three : s.regs R.n + s.regs R.n + s.regs R.n < 2^64 := by omega
  have four : s.regs R.n + s.regs R.n + s.regs R.n + s.regs R.n < 2^64 := by omega
  have size : (scalar s).regs R.w > s.regs R.n + s.regs R.n + s.regs R.n + s.regs R.n ↔
      width s > 4 * s.regs R.n := by rw [scalar_width]; omega
  by_cases big : width s > 4 * s.regs R.n
  · rw [ite_eq_left big]
    exact Run.yes (l := .halt) (decide_eq_true (size.mpr big)) trivial
      ⟨⟨⟨trivial,trivial,two⟩,trivial,three⟩,trivial,four⟩ Run.refl
  rw [ite_eq_right big]
  refine Run.no (decide_eq_false (mt size.mp big)) trivial
    ⟨⟨⟨trivial,trivial,two⟩,trivial,three⟩,trivial,four⟩ ?_
  have safe : 8500000 < 33554432 := by decide
  by_cases noPlan : s.mem 8500000 = 0
  · rw [ite_eq_left noPlan]
    exact Run.yes (l := .final_image) (decide_eq_true noPlan) ⟨trivial,safe⟩ trivial Run.refl
  rw [ite_eq_right noPlan]
  exact Run.no (decide_eq_false noPlan) ⟨trivial,safe⟩ trivial
    (vector pre ⟨by omega,by omega⟩ noPlan tail)

theorem Ready.route (h : Ready s) (k : Exit) : Simd.route s k = k := by
  rw [Simd.route,ite_eq_right (Nat.not_lt.mpr h.floor),ite_eq_right (Nat.not_lt.mpr h.bound),
    ite_eq_right h.plan,vectorRoute,ite_eq_right (not_or_intro (Nat.ne_of_gt h.pos) (Nat.not_lt.mpr h.small)),
    ite_eq_right (not_or_intro (Nat.not_le.mpr h.elf) (Nat.not_lt.mpr h.top))]

theorem scalar_run (pre : Input s) (ok : FormOK s) (none : s.mem 8500000 = 0) :
    Run B.compiled s B.final_image (scalar s) [] := by
  have path := enter pre ⟨B.final_image,scalar s,[]⟩ fun ready => False.elim (ready.plan none)
  rw [route,ite_eq_right (Nat.not_lt.mpr ok.floor),ite_eq_right (Nat.not_lt.mpr ok.bound),
    ite_eq_left none] at path
  exact path

theorem prepare (pre : Input s) (h : Ready s) : Run B.compiled s B.before_393 (staged s) [] := by
  have path := enter pre ⟨B.before_393,staged s,[]⟩ (stage pre)
  rw [h.route] at path
  exact path

/-- Slot 37 acts on the lower arena. Its full reply is an explicit service
boundary, with no assumption on its split, total, output or frame. -/
theorem invoke (pre : Input s) (h : Ready s) (m : RAM) :
    Run B.compiled s B.after_393 (returned s m) [event s m] :=
  Run.silentThen (prepare pre h) (Run.call m Run.refl)

end FormLang.Stage2.HostedCompile.Simd
