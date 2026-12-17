import FormLang.Stage2.HostedCompileSimdGuards

/-!
# Slot 23: the reply is data, not a success hypothesis

`run` covers arbitrary initial compiler words and arbitrary full host RAM
`m` returned at command 37. Neither the result flag at 524286 nor any
alignment assumption participates in this part of the production caller.
-/
namespace FormLang.Stage2.HostedCompile.Simd
open ProofDriver SelfHost
open Assemble (counter)

structure Passed (s : St) (m : RAM) : Prop where
  pos : 0 < m 524285
  bound : m 524285 ≤ width s
  total : m 524287 = m 524285 + limit s

def compact (m : RAM) := read m 9000000 (m 524285)
def patch (s : St) (m : RAM) := read m (9000000 + m 524285) (limit s)

def withSplit (s : St) (m : RAM) := setReg (returned s m) R.w (m 524285)

def installed (s : St) (m : RAM) :=
  let dst := write m 22025216 (patch s m)
  setReg (counter (withSplit s m) dst (limit s)) R.image 9000000

def response (s : St) (m : RAM) : Code × St :=
  if m 524285 = 0 ∨ m 524285 > width s then (B.halt,returned s m)
  else if m 524287 ≠ m 524285 + limit s then (B.halt,withSplit s m)
  else (B.final_image,installed s m)

def result (s : St) (m : RAM) : Exit :=
  route s ⟨(response s m).1,(response s m).2,[event s m]⟩

variable {s : St} {m : RAM}

theorem returned_width (s : St) (m : RAM) : (returned s m).regs R.w = width s := by
  simp [returned,staged,tableCounter,counter,serve,setReg,HostPort.serve,HostPort.setReg,
    show R.w ≠ R.q by decide,show R.w ≠ R.p by decide,tableWidth]

theorem split_limit (s : St) (m : RAM) : (withSplit s m).regs R.limit = limit s := by
  simp [withSplit,returned,staged,tableCounter,tableBase,counter,serve,setReg,HostPort.serve,
    HostPort.setReg,show R.limit ≠ R.q by decide,show R.limit ≠ R.p by decide,
    show R.limit ≠ R.w by decide,show R.limit ≠ R.dst by decide,payloadLimit]

private theorem install (kind : s.regs R.kind = 1) (h : Ready s) (small : m 524285 ≤ width s) :
    Run B.install_payload (counter (withSplit s m) m 0) B.final_image (installed s m) [] := by
  have size : (withSplit s m).regs R.w ≤ 65536 := Nat.le_trans small h.small
  have c := installPayload (withSplit s m) rfl size (split_limit s m) h.size.1 h.size.2 m
  have next : s.regs R.kind ≠ 3 := by rw [kind]; decide
  exact Run.silentThen c (Run.assign trivial
    (Run.yes (l := .final_image) (decide_eq_true next) trivial trivial Run.refl))

/-- Rejection of the split leaves the previous `w`. Rejection of the total
leaves the new `w`. Neither refusal performs a single payload store. -/
theorem resume (pre : Input s) (h : Ready s) (m : RAM) :
    Run B.after_393 (returned s m) (response s m).1 (response s m).2 [] := by
  have split : 524285 < 33554432 := by decide
  have total : 524287 < 33554432 := by decide
  unfold response
  by_cases zero : m 524285 = 0
  · rw [ite_eq_left (show m 524285 = 0 ∨ m 524285 > width s from .inl zero)]
    exact Run.yes (l := .halt) (decide_eq_true zero) ⟨trivial,split⟩ trivial Run.refl
  refine Run.no (decide_eq_false zero) ⟨trivial,split⟩ trivial ?_
  by_cases big : m 524285 > width s
  · rw [ite_eq_left (show m 524285 = 0 ∨ m 524285 > width s from .inr big)]
    have hit : m 524285 > (returned s m).regs R.w := by rwa [returned_width]
    exact Run.yes (l := .halt) (decide_eq_true hit) ⟨trivial,split⟩ trivial Run.refl
  rw [ite_eq_right (not_or_intro zero big)]
  have miss : ¬ m 524285 > (returned s m).regs R.w := by rwa [returned_width]
  refine Run.no (decide_eq_false miss) ⟨trivial,split⟩ trivial
    (assignValue ⟨trivial,split⟩ (v := m 524285) rfl ?_)
  have plus : m 524285 + (withSplit s m).regs R.limit < 2^64 := by
    rw [split_limit]
    have := h.size.2
    have := h.small
    omega
  by_cases bad : m 524287 ≠ m 524285 + limit s
  · rw [ite_eq_left bad]
    have hit : m 524287 ≠ m 524285 + (withSplit s m).regs R.limit := by rwa [split_limit]
    exact Run.yes (l := .halt) (decide_eq_true hit) ⟨trivial,total⟩
      ⟨trivial,trivial,plus⟩ Run.refl
  rw [ite_eq_right bad]
  have ok : ¬ m 524287 ≠ m 524285 + (withSplit s m).regs R.limit := by rwa [split_limit]
  exact Run.no (decide_eq_false ok) ⟨trivial,total⟩ ⟨trivial,trivial,plus⟩
    (Run.assign trivial (Run.label (install pre.kind h (Nat.le_of_not_gt big))))

/-- Total safe execution. The event list is empty on every pre-call exit
and a singleton with the actual request and reply on every post-call exit. -/
theorem run (pre : Input s) (m : RAM) :
    Run B.compiled s (result s m).code (result s m).state (result s m).events := by
  unfold result
  refine enter pre _ (fun h => ?_)
  exact Run.silentThen (stage pre h) (Run.call m (resume pre h m))

theorem vector_run (pre : Input s) (h : Ready s) (m : RAM) :
    Run B.compiled s (response s m).1 (response s m).2 [event s m] :=
  Run.thenSilent (invoke pre h m) (resume pre h m)

theorem Passed.response (ok : Passed s m) : Simd.response s m = (B.final_image,installed s m) := by
  rw [Simd.response,ite_eq_right (not_or_intro (Nat.ne_of_gt ok.pos) (Nat.not_lt.mpr ok.bound)),
    ite_eq_right (not_not_intro ok.total)]

theorem accepted (pre : Input s) (h : Ready s) (ok : Passed s m) :
    Run B.compiled s B.final_image (installed s m) [event s m] := by
  have path := vector_run pre h m
  rw [ok.response] at path
  exact path

theorem refused (pre : Input s) (h : Ready s) (bad : ¬ Passed s m) :
    Run B.compiled s B.halt
      (if m 524285 = 0 ∨ m 524285 > width s then returned s m else withSplit s m) [event s m] := by
  have path := vector_run pre h m
  unfold response at path
  split
  · rename_i no
    rw [ite_eq_left no] at path
    exact path
  · rename_i good
    have fail : m 524287 ≠ m 524285 + limit s := fun eq => bad ⟨by omega,by omega,eq⟩
    rw [ite_eq_right good,ite_eq_left fail] at path
    exact path

/-- The early refusal has no event, even if given an arbitrary putative
return. The exact state includes the status and any one count already stored. -/
def stopped (s : St) :=
  if s.mem 18874367 < 2097152 then withCursor s
  else if width s > 4 * s.regs R.n then scalar s
  else if width s = 0 ∨ width s > 65536 then testing s
  else withEnd s

theorem rejected (pre : Input s) (off : ¬ Ready s) (bad : ¬ (FormOK s ∧ s.mem 8500000 = 0)) :
    Run B.compiled s B.halt (stopped s) [] := by
  have path := enter pre ⟨B.halt,withEnd s,[]⟩ fun h => False.elim (off h)
  unfold route vectorRoute at path
  unfold stopped
  split
  · rename_i low
    rw [ite_eq_left low] at path
    exact path
  rename_i lo
  rw [ite_eq_right lo] at path
  split
  · rename_i high
    rw [ite_eq_left high] at path
    exact path
  rename_i hi
  have plan : s.mem 8500000 ≠ 0 := fun eq => bad ⟨⟨by omega,by omega⟩,eq⟩
  rw [ite_eq_right hi,ite_eq_right plan,ite_self] at path
  split
  · rename_i wide
    rw [ite_eq_left wide] at path
    exact path
  · rename_i bounded
    rw [ite_eq_right bounded] at path
    exact path

end FormLang.Stage2.HostedCompile.Simd
