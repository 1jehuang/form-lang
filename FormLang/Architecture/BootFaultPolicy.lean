import FormLang.Backend.X64Receipt

/-! Finite reporting traces. Frames supply the sampled vector, slot and response
words. Exhaustion means transfer to DONE, not a timeout. A malformed exit
halts immediately, even if the caller supplied a suffix. This models completed
serial writes, not delivery of interrupts, progress, or UART readiness. -/
namespace FormLang.Architecture.BootFaultPolicy
open Backend.X64.Receipt

abbrev Row := Word × Option UInt8

def row : Row → Bytes
  | (s, none) => line s.toNat 0 0
  | (s, some v) => line s.toNat 1 v.toNat

/-- Operational stream: execute the reporting program until halt or DONE. -/
def run (p : Program) : List Frame → Output
  | [] => (puts p.done, .halt 16)
  | f :: fs =>
    let out := p.run f
    match out.2 with
    | .halt _ => out
    | .ret => (out.1 ++ (run p fs).1, (run p fs).2)

def silent (f : Frame) := f.vector = 32 ∨ f.vector = 128
instance (f : Frame) : Decidable (silent f) := by unfold silent; infer_instance

def malformed (f : Frame) := f.vector = 129 ∧ ¬canonical f.ok.toNat f.value.toNat
instance (f : Frame) : Decidable (malformed f) := by unfold malformed; infer_instance

/-- A fault reports an abort, indistinguishable from a canonical (0,0) exit. -/
def report (f : Frame) : Row :=
  (f.slot, if f.vector = 129 ∧ f.ok.toNat = 1 then some (UInt8.ofNat f.value.toNat) else none)

/-- Independent slot/value policy. The flag selects DONE vs FAIL. -/
def project : List Frame → List Row × Bool
  | [] => ([], true)
  | f :: fs => if silent f then project fs else if malformed f then ([], false)
    else (report f :: (project fs).1, (project fs).2)

def render (rs : List Row) (done : Bool) : Output :=
  (rs.flatMap row ++ banner done, .halt (if done then 16 else 17))

private theorem canonical_row (s : Word) (a v : Nat) (h : canonical a v) :
    line s.toNat a v = row (s, if a = 1 then some (UInt8.ofNat v) else none) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,lt⟩
  · rfl
  · simp [row, Nat.mod_eq_of_lt lt]

theorem step (f : Frame) : expected.run f =
    if silent f then ([],.ret) else if malformed f then (banner false,.halt 17)
    else (row (report f),.ret) := by
  change interrupt f = _
  rw [interrupt_eq]
  by_cases e : f.vector = 129
  · by_cases c : canonical f.ok.toNat f.value.toNat
    · simp [spec, silent, malformed, e, c, report, canonical_row f.slot _ _ c]
    · simp [spec, silent, malformed, e, c]
  · simp at e
    simp [spec, silent, malformed, e, report, row]

theorem projected (fs : List Frame) :
    run expected fs = render (project fs).1 (project fs).2 := by
  induction fs with
  | nil => exact terminal true
  | cons f fs ih =>
    rw [run, step, project]
    by_cases s : silent f <;> by_cases m : malformed f <;>
      simp [s, m, ih, render, List.append_assoc]

theorem checked_run {image} (cert : accept image) (fs : List Frame) :
    (program image).map (fun p => run p fs) = some (render (project fs).1 (project fs).2) := by
  rw [decoded cert, Option.map_some, projected]

theorem silent_skip {f : Frame} (h : silent f) (fs : List Frame) :
    run expected (f :: fs) = run expected fs := by
  rw [projected, projected, project, ite_eq_left h]

/-- Silent frames preserve both bytes and termination, even after an early halt. -/
theorem silent_insert (pre middle post : List Frame) (h : ∀ f ∈ middle, silent f) :
    run expected (pre ++ middle ++ post) = run expected (pre ++ post) := by
  induction pre with
  | nil =>
    simp only [List.nil_append]
    induction middle with
    | nil => rfl
    | cons f fs ih =>
      simp only [List.forall_mem_cons] at h
      rw [List.cons_append, silent_skip h.1, ih h.2]
  | cons f fs ih => simp only [List.cons_append, run, ih]

theorem fault_abort {f : Frame} (s : ¬silent f) (e : f.vector ≠ 129) (fs : List Frame) :
    run expected (f :: fs) =
      (line f.slot.toNat 0 0 ++ (run expected fs).1, (run expected fs).2) := by
  simp at e
  simp [run, step, s, malformed, e, report, row]

private theorem digits_exact {n x : Nat} {bs rest : Bytes}
    (h : readDigits n bs = some (x,rest)) : x < 16^n ∧ bs = digits n x ++ rest := by
  induction n generalizing bs x with
  | zero => simp [readDigits] at h; obtain ⟨rfl,rfl⟩ := h; simp [digits]
  | succ n ih =>
    cases bs with
    | nil => simp [readDigits] at h
    | cons b bs =>
      let d := if b < 58 then b.toNat - 48 else b.toNat - 87
      have de : (if b < 58 then b.toNat - 48 else b.toNat - 87) = d := rfl
      by_cases hd : d < 16 ∧ ascii d = b
      · cases r : readDigits n bs with
        | none => simp [readDigits, guard, r] at h
        | some p =>
          obtain ⟨v,t⟩ := p
          simp [readDigits, guard, de, hd.1, hd.2, r] at h
          obtain ⟨rfl,rfl⟩ := h
          obtain ⟨lt,eq⟩ := ih r
          have pos : 0 < 16^n := Nat.pow_pos (by decide)
          constructor
          · rw [Nat.pow_succ, Nat.mul_comm _ 16]
            have := Nat.mul_le_mul_right (16^n) hd.1
            rw [Nat.succ_mul] at this
            omega
          · simp [digits, Nat.mul_comm d, Nat.mul_add_div pos, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt,
              hd.2, eq]
      · simp [readDigits, guard, de, hd, failure] at h

private theorem field_exact {bs rest : Bytes} {v : Nat} (h : readField bs = some (v,rest)) :
    bs = field v ++ rest := by
  simp [readField, Option.bind_eq_some_iff] at h
  obtain ⟨x,t,rd,h⟩ := h
  split at h
  · rename_i eq
    cases eq
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    simpa [field] using (digits_exact rd).2
  · contradiction

private theorem line_exact {s : Word} {bs rest : Bytes} {v : Option UInt8}
    (h : readLine s.toNat bs = some (v,rest)) : bs = row (s,v) ++ rest := by
  simp [readLine, Option.bind_eq_some_iff, guard] at h
  obtain ⟨_,u,r₁,rfl,a,w,r₂,x,t,r₃,h⟩ := h
  split at h
  · rename_i eq
    cases eq
    simp [Option.bind_eq_some_iff] at h
    obtain ⟨c,rfl,rfl⟩ := h
    rw [field_exact r₁, field_exact r₂, field_exact r₃, ← canonical_row s _ _ c]
    simp [line, List.append_assoc]
  · contradiction

private theorem exit_row (s : Word) (v : Option UInt8) :
    (interrupt (exitFrame s v)).1 = row (s,v) := by
  rw [interrupt_eq]
  cases v with
  | none => rfl
  | some v =>
    have lt : v.toNat < 2^64 := Nat.lt_trans v.toNat_lt (by decide)
    simp [spec, exitFrame, canonical, Nat.mod_eq_of_lt lt, v.toNat_lt, row]

def ordered (a b : Option UInt8) : List Row := [(0x201000,a),(0x202000,b)]

theorem transcript_eq (a b : Option UInt8) :
    transcript a b = (render (ordered a b) true).1 := by
  simp [transcript, exit_row, terminal, render, ordered, List.append_assoc]

/-- On arbitrary byte lists, not just outputs of this driver. -/
theorem readPair_iff {bs : Bytes} {a b : Option UInt8} :
    readPair bs = some (a,b) ↔ bs = transcript a b := by
  refine ⟨fun h => ?_, fun e => e.symm ▸ paired a b⟩
  simp [readPair, guard, Option.bind_eq_some_iff] at h
  obtain ⟨_,u,r₁,_,t,r₂,rfl,rfl,rfl⟩ := h
  rw [line_exact (s := 0x201000) r₁, line_exact (s := 0x202000) r₂]
  simp [transcript, exit_row, terminal]

private theorem field_inj {x y : Nat} {u v : Bytes} (hx : x < 2^64) (hy : y < 2^64)
    (h : field x ++ u = field y ++ v) : x = y ∧ u = v := by
  have e := congrArg (readDigits 16) h
  unfold field at e
  rw [List.append_assoc, List.append_assoc, roundtrip _ _ _ hx, roundtrip _ _ _ hy] at e
  simpa using e

private theorem row_inj {a b : Row} {u v : Bytes}
    (h : row a ++ u = row b ++ v) : a = b ∧ u = v := by
  obtain ⟨s,x⟩ := a
  obtain ⟨t,y⟩ := b
  cases x <;> cases y <;> simp only [row, line, List.append_assoc] at h <;>
    obtain ⟨st,h₁⟩ := field_inj s.isLt t.isLt h <;>
    have eq := BitVec.toNat_inj.mp st <;> subst t <;>
    obtain ⟨ok,h₂⟩ := field_inj (by decide) (by decide) h₁ <;> try contradiction
  · simpa using h₂
  · rename_i x y
    obtain ⟨xy,h⟩ := field_inj (Nat.lt_trans x.toNat_lt (by decide))
      (Nat.lt_trans y.toNat_lt (by decide)) h₂
    simpa [UInt8.toNat_inj.mp xy] using h

private theorem render_length (rs : List Row) (done : Bool) :
    (render rs done).1.length = rs.length * 52 + 15 := by
  have len (r : Row) : (row r).length = 52 := by
    obtain ⟨s,x⟩ := r
    cases x <;> exact width _ _ _
  have bannerLen : (banner done).length = 15 := by cases done <;> decide
  induction rs with
  | nil => exact bannerLen
  | cons r rs ih =>
    simp only [render, List.flatMap_cons, List.length_append, len, List.length_cons] at ih ⊢
    omega

private theorem render_inj {rs ts : List Row} {d e : Bool}
    (h : (render rs d).1 = (render ts e).1) : rs = ts ∧ d = e := by
  induction rs generalizing ts with
  | nil =>
    have l := congrArg List.length h
    simp [render_length] at l
    have nil : ts = [] := List.length_eq_zero_iff.mp (by omega)
    subst ts
    have inj : ∀ a b, banner a = banner b → a = b := by decide
    exact ⟨rfl, inj d e h⟩
  | cons r rs ih =>
    cases ts with
    | nil =>
      have l := congrArg List.length h
      simp [render_length] at l
    | cons t ts =>
      simp only [render, List.flatMap_cons, List.append_assoc] at h
      obtain ⟨rfl,rest⟩ := row_inj h
      obtain ⟨rfl,rfl⟩ := ih (ts := ts) rest
      exact ⟨rfl,rfl⟩

/-- Erase timers and yields only. Malformed exits are tested separately. -/
def reports (fs : List Frame) := (fs.filter fun f => !decide (silent f)).map report

theorem done_iff (fs : List Frame) :
    (project fs).2 = true ↔ ∀ f ∈ fs, ¬malformed f := by
  induction fs with
  | nil => simp [project]
  | cons f fs ih =>
    by_cases s : silent f
    · have valid : ¬malformed f := by
        rcases s with h | h <;> simp [malformed, h]
      simp [project, s, ih, valid]
    by_cases m : malformed f <;> simp [project, s, m, ih]

theorem done_reports {fs : List Frame} (h : ∀ f ∈ fs, ¬malformed f) :
    (project fs).1 = reports fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.forall_mem_cons] at h
    by_cases s : silent f <;> simp [project, s, h.1, ih h.2, reports]

theorem accepted_iff (fs : List Frame) (a b : Option UInt8) :
    readPair (run expected fs).1 = some (a,b) ↔
      (∀ f ∈ fs, ¬malformed f) ∧ reports fs = ordered a b := by
  rw [readPair_iff, projected, transcript_eq]
  constructor
  · intro h
    obtain ⟨eq,d⟩ := render_inj h
    have valid := (done_iff fs).mp d
    exact ⟨valid, (done_reports valid).symm.trans eq⟩
  · rintro ⟨valid,eq⟩
    rw [done_reports valid, eq, (done_iff fs).mpr valid]

/-- For a receipt-checked image, exact successful output including debug exit.
No ordering or number of terminal events is assumed. -/
theorem checked_transcript_iff {image} (cert : accept image) (fs : List Frame)
    (a b : Option UInt8) :
    (program image).map (fun p => run p fs) = some (transcript a b, .halt 16) ↔
      (∀ f ∈ fs, ¬malformed f) ∧ reports fs = ordered a b := by
  rw [decoded cert, Option.map_some, Option.some.injEq]
  constructor
  · intro h
    exact (accepted_iff fs a b).mp (by rw [h]; exact paired a b)
  · rintro ⟨valid,eq⟩
    rw [projected, done_reports valid, eq, (done_iff fs).mpr valid, transcript_eq]
    rfl

def host (image : ByteArray) (fs : List Frame) :=
  (program image).bind fun p => readPair (run p fs).1

theorem checked_host_iff {image} (cert : accept image) (fs : List Frame)
    (a b : Option UInt8) : host image fs = some (a,b) ↔
      (∀ f ∈ fs, ¬malformed f) ∧ reports fs = ordered a b := by
  rw [host, decoded cert, Option.bind_some, accepted_iff]

theorem rejected_iff {image} (cert : accept image) (fs : List Frame) :
    host image fs = none ↔
      (∃ f ∈ fs, malformed f) ∨ (∀ a b, reports fs ≠ ordered a b) := by
  constructor
  · intro h
    by_cases m : ∃ f ∈ fs, malformed f
    · exact .inl m
    right
    intro a b eq
    have ok := (checked_host_iff cert fs a b).mpr ⟨fun f hf bad => m ⟨f,hf,bad⟩,eq⟩
    rw [h] at ok
    cases ok
  · intro bad
    cases h : host image fs with
    | none => rfl
    | some pair =>
      obtain ⟨a,b⟩ := pair
      obtain ⟨valid,eq⟩ := (checked_host_iff cert fs a b).mp h
      rcases bad with ⟨f,hf,m⟩ | wrong
      · exact False.elim (valid f hf m)
      · exact False.elim (wrong a b eq)

theorem malformed_exit {image fs f} (cert : accept image) (mem : f ∈ fs) (bad : malformed f) :
    (run expected fs).2 = .halt 17 ∧ host image fs = none := by
  have fail : (project fs).2 ≠ true := fun d => (done_iff fs).mp d f mem bad
  exact ⟨by simp [projected, render, fail], (rejected_iff cert fs).mpr (.inl ⟨f,mem,bad⟩)⟩

theorem short_or_extra {image fs} (cert : accept image) (count : (reports fs).length ≠ 2) :
    host image fs = none := by
  apply (rejected_iff cert fs).mpr
  exact .inr fun _ _ eq => count (by rw [eq]; rfl)

theorem reversed {image fs a b} (cert : accept image)
    (rev : reports fs = [(0x202000,b),(0x201000,a)]) : host image fs = none := by
  apply (rejected_iff cert fs).mpr
  exact .inr fun _ _ => by simp [ordered, rev]

/-- Even in an arbitrary context the host cannot distinguish a fault from
an explicit invalid result at the same slot. This is not a no-fault guarantee. -/
theorem fault_as_invalid {image f} (cert : accept image) (s : ¬silent f)
    (e : f.vector ≠ 129) (pre post : List Frame) :
    host image (pre ++ f :: post) = host image (pre ++ exitFrame f.slot none :: post) := by
  have eq : run expected (pre ++ f :: post) =
      run expected (pre ++ exitFrame f.slot none :: post) := by
    induction pre with
    | nil =>
      rw [List.nil_append, List.nil_append, fault_abort s e]
      have exit : expected.run (exitFrame f.slot none) = (line f.slot.toNat 0 0,.ret) := by
        rw [step]; rfl
      rw [run, exit]
    | cons g gs ih => simp only [List.cons_append, run, ih]
  rw [host, host, decoded cert, Option.bind_some, Option.bind_some, eq]

/-- Includes truncation mid-field and any nonempty suffix after DONE. -/
theorem wrong_wire_length {bs : Bytes} (h : bs.length ≠ 119) : readPair bs = none := by
  cases r : readPair bs with
  | none => rfl
  | some pair =>
    obtain ⟨a,b⟩ := pair
    exact False.elim (h (by rw [readPair_iff.mp r, wire_length]))

end FormLang.Architecture.BootFaultPolicy
