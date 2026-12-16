import FormLang.Stage2.ProofLogicGuestGuard
import FormLang.Stage2.LogicGuestImage
import FormLang.Stage2.NativeBackward

/-! Execute the source-bound jobs on `bootstrap/logic.form` and on the
payload decoded back from its emitted ELF. Form execution is the wrapping
Sys semantics `AffineGuest.Exec`. RV64 execution is at payload entry with
word-valued virtual memory. Neither model postulates a successful checker,
clean scratch space, a dynamic instruction count or an exit condition.
This does not verify a guest parser/interner, the host, ELF loading or a
physical machine. -/
namespace FormLang.Stage2.ProofLogic
open Isa SelfHost AffineGuest LogicCheck LogicLedger ProofSource Backend.Rv64 NativeBootstrap

/-- A run observed at the Form level. Do not require frame preservation
as part of the observation. -/
def FormVerdict (s : MSt) (v : Nat) : Prop :=
  ∃ p t, Front.parse LogicGuest.text = some p ∧ Exec p s t ∧ t.mem 524287 = v

/-- Observe any ECALL of the decoded image, without assuming its PC. -/
def DecodedVerdict (gp : Nat) (x : RSt) (v : Nat) : Prop :=
  ∃ img pc y n, image (compile LogicGuest.program) = .ok img ∧
    PayloadHalt (elf img).data.toList x pc y n ∧ y.mem (gp + 8 * 524287) = v

/-- Stronger forward guarantee: the two final states are related throughout
`window`, including the immutable staged frame and the actual verdict word.
436 is an instruction index, not a bound on the number of steps. -/
def Execution (w : Frame) (s : MSt) (gp : Nat) (x : RSt) (v : Nat) : Prop :=
  ∃ p t img y n, Front.parse LogicGuest.text = some p ∧ Exec p s t ∧
    At t.mem base w ∧ t.mem 524287 = v ∧ image (compile p) = .ok img ∧
    PayloadHalt (elf img).data.toList x 436 y n ∧ Rel gp window t y ∧
    y.mem (gp + 8 * 524287) = v

variable {w : Frame} {s : MSt} {gp : Nat} {x : RSt} {v : Nat}
  {prev : Earlier} {a : Input} {j : Job}

private theorem end_index {C P} (ok : lowerA C = .ok P) (len : P.length = 437) :
    start C C.length = 436 := by
  obtain ⟨pre,rfl,size⟩ := (lowerFrom_layout _ _ 0 _ ok).2
  rw [List.length_append,List.length_singleton] at len
  rw [start_len,← size]
  omega

theorem execute (framed : LogicGuest.Framed w) (input : At s.mem base w)
    (rel : Rel gp window s x) : Execution w s gp x (LogicCheck.check w).toNat := by
  obtain ⟨P,ok,words⟩ := LogicGuest.emitted
  have len := LogicGuest.emitted_size ok
  have built := NativeElf.image_eq _ _ words (by rw [List.length_map,len]; decide)
  have decoded := decode_image ok (by rw [len]; decide)
  obtain ⟨t,exec,kept,bit⟩ := LogicGuest.run_frame framed input
  obtain ⟨y,n,steps,final,stop⟩ := exec.rv64 ok rel
  rw [end_index ok len] at steps stop
  exact ⟨_,t,_,y,n,LogicGuest.source_parse,exec,kept,bit,built,
    ⟨_,decoded,decoded_steps steps,fetch_map_ecall stop⟩,final,
    (final.mem 524287 (by decide)).trans bit⟩

theorem Execution.form (run : Execution w s gp x v) : FormVerdict s v := by
  obtain ⟨p,t,_,_,_,parsed,exec,_,out,_⟩ := run
  exact ⟨p,t,parsed,exec,out⟩

theorem Execution.decoded (run : Execution w s gp x v) : DecodedVerdict gp x v := by
  obtain ⟨p,_,img,y,n,parsed,_,_,_,built,halt,_,out⟩ := run
  cases Option.some.inj (LogicGuest.source_parse.symm.trans parsed)
  exact ⟨img,436,y,n,built,halt,out⟩

/-- Match the emitter and decoder results first, then use determinism up
to ECALL. A different exit or a spurious successful run is impossible. -/
theorem Execution.reflect (run : Execution w s gp x v) {img pc y n}
    (built : image (compile LogicGuest.program) = .ok img)
    (observed : PayloadHalt (elf img).data.toList x pc y n) :
    pc = 436 ∧ y.mem (gp + 8 * 524287) = v := by
  obtain ⟨p,_,file,_,_,parsed,_,_,_,emit,⟨_,dec,steps,stop⟩,_,out⟩ := run
  cases Option.some.inj (LogicGuest.source_parse.symm.trans parsed)
  cases Except.ok.inj (emit.symm.trans built)
  obtain ⟨_,read,path,exit⟩ := observed
  cases Option.some.inj (dec.symm.trans read)
  obtain ⟨here,rfl,_⟩ := halt_unique steps stop path exit
  exact ⟨here,out⟩

theorem form_verdict_iff (framed : LogicGuest.Framed w) (input : At s.mem base w) :
    FormVerdict s v ↔ (LogicCheck.check w).toNat = v := by
  constructor
  · rintro ⟨_,_,parsed,exec,out⟩
    exact (LogicGuest.verdict_eq framed input parsed exec).symm.trans out
  · rintro rfl
    obtain ⟨p,t,parsed,exec,_,out⟩ := LogicGuest.run_source framed input
    exact ⟨p,t,parsed,exec,out⟩

theorem decoded_verdict_iff (framed : LogicGuest.Framed w) (input : At s.mem base w)
    (rel : Rel gp window s x) : DecodedVerdict gp x v ↔ (LogicCheck.check w).toNat = v := by
  have run := execute framed input rel
  constructor
  · rintro ⟨_,_,_,_,built,observed,out⟩
    exact (run.reflect built observed).2.symm.trans out
  · rintro rfl; exact run.decoded

/-- The staged input can be chosen concretely: the bootstrap's ordinary
word-array entry starts at `base`. No nonzero, ASCII or byte-size restriction
on logic frame words is inferred from this choice of memory. -/
theorem staged (w : Frame) : At (initialForm w).mem base w :=
  (Stage1.At_append.mp (initial_text w)).1

theorem related (framed : LogicGuest.Framed w) :
    Rel GP_VA window (initialForm w) (initialTarget w) := by
  obtain ⟨⟨_,_,arena,_⟩,_⟩ := framed
  have rel := initial_rel w arena.words
  have le : window ≤ Resource.memoryEnd := by decide
  exact ⟨rel.gpx,rel.reg,rel.word,fun i hi => rel.mem i (Nat.lt_of_lt_of_le hi le),
    fun i hi => rel.mword i (Nat.lt_of_lt_of_le hi le),by decide⟩

/-- Starting from a linked source job with just the non-checker guards,
compute its complete ledger verdict in both machines, including zero. -/
theorem Ready.execute (ok : Ready prev a w j) (input : At s.mem base w)
    (rel : Rel gp window s x) : Execution w s gp x (j.check prev).toNat := by
  rw [ok.bit]
  exact ProofLogic.execute ok.guest input rel

theorem Ready.initial (ok : Ready prev a w j) :
    Execution w (initialForm w) GP_VA (initialTarget w) (j.check prev).toNat :=
  ok.execute (staged w) (related ok.guest)

theorem Ready.verdict_iff (ok : Ready prev a w j) (input : At s.mem base w) :
    FormVerdict s v ↔ (j.check prev).toNat = v := by
  rw [ok.bit]; exact form_verdict_iff ok.guest input

theorem Ready.decoded_iff (ok : Ready prev a w j) (input : At s.mem base w)
    (rel : Rel gp window s x) : DecodedVerdict gp x v ↔ (j.check prev).toNat = v := by
  rw [ok.bit]; exact decoded_verdict_iff ok.guest input rel

variable {xs : List Bound} {ws : List Frame}

/-- Every position is executable, even when an earlier or later job has a
bad proof. This is not a claim that a short-circuiting host runs later jobs. -/
theorem preflight_execute (ok : preflight xs ws = true) {i : Nat}
    (src : (xs.filterMap project)[i]? = some a) (frame : ws[i]? = some w) :
    ∃ prev j, elaborate prev a w = some j ∧ Ready prev a w j ∧
      Execution w (initialForm w) GP_VA (initialTarget w) (j.check prev).toNat := by
  obtain ⟨prev,j,made,ready⟩ := (preflight_at ok).2 src frame
  exact ⟨prev,j,made,ready,ready.initial⟩

/-- Observations may come from different initial states for different
jobs. They must be on this frame, not on some other valid deduction. -/
def FormObserved (w : Frame) (v : Nat) : Prop :=
  ∃ s : MSt, At s.mem base w ∧ FormVerdict s v

def DecodedObserved (w : Frame) (v : Nat) : Prop :=
  ∃ (s : MSt) (gp : Nat) (x : RSt),
    At s.mem base w ∧ Rel gp window s x ∧ DecodedVerdict gp x v

theorem form_observed_iff (framed : LogicGuest.Framed w) :
    FormObserved w v ↔ (LogicCheck.check w).toNat = v := by
  constructor
  · rintro ⟨_,input,run⟩; exact (form_verdict_iff framed input).mp run
  · exact fun bit => ⟨_,staged w,(form_verdict_iff framed (staged w)).mpr bit⟩

theorem decoded_observed_iff (framed : LogicGuest.Framed w) :
    DecodedObserved w v ↔ (LogicCheck.check w).toNat = v := by
  constructor
  · rintro ⟨_,_,_,input,rel,run⟩; exact (decoded_verdict_iff framed input rel).mp run
  · rintro rfl
    exact ⟨_,_,_,staged w,related framed,(execute framed (staged w) (related framed)).decoded⟩

private theorem check_observed_iff (obs : Frame → Nat → Prop)
    (exactBit : ∀ {w v}, LogicGuest.Framed w → (obs w v ↔ (LogicCheck.check w).toNat = v)) :
    check xs ws = true ↔ preflight xs ws = true ∧ ∀ w ∈ ws, obs w 1 := by
  rw [check_split]
  apply and_congr_right
  intro ok
  apply forall_congr'
  intro w
  apply forall_congr'
  intro hit
  rw [exactBit (preflight_frame ok hit),Bool.toNat_eq_one]

/-- Exact module equivalences. No successful source parse, frame
correspondence or machine execution is needed on either theorem as input. -/
theorem check_form_iff : check xs ws = true ↔
    preflight xs ws = true ∧ ∀ w ∈ ws, FormObserved w 1 :=
  check_observed_iff FormObserved form_observed_iff

theorem check_decoded_iff : check xs ws = true ↔
    preflight xs ws = true ∧ ∀ w ∈ ws, DecodedObserved w 1 :=
  check_observed_iff DecodedObserved decoded_observed_iff

/-- Either a non-checker guard fails, or there is a concrete rejecting
execution and *no* staged state can turn that frame into an acceptance. -/
theorem check_false_iff : check xs ws = false ↔ preflight xs ws = false ∨
    (preflight xs ws = true ∧ ∃ w ∈ ws,
      Execution w (initialForm w) GP_VA (initialTarget w) 0 ∧
      ¬FormObserved w 1 ∧ ¬DecodedObserved w 1) := by
  rw [Bool.eq_false_iff,Ne,check_split]
  cases ok : preflight xs ws with
  | false => simp
  | true =>
    simp only [true_and,Bool.true_eq_false,false_or]
    rw [← List.all_eq_true,← Ne,← Bool.eq_false_iff,List.all_eq_false]
    constructor
    · rintro ⟨w,hit,bad⟩
      have frame := preflight_frame ok hit
      have run := execute frame (staged w) (related frame)
      rw [Bool.eq_false_iff.mpr bad] at run
      exact ⟨w,hit,run,fun yes => bad (Bool.toNat_eq_one.mp ((form_observed_iff frame).mp yes)),
        fun yes => bad (Bool.toNat_eq_one.mp ((decoded_observed_iff frame).mp yes))⟩
    · rintro ⟨w,hit,run,_⟩
      have zero := (form_verdict_iff (preflight_frame ok hit) (staged w)).mp run.form
      exact ⟨w,hit,Bool.eq_false_iff.mp (Bool.toNat_eq_zero.mp zero)⟩

end FormLang.Stage2.ProofLogic
