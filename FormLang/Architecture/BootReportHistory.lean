import FormLang.Architecture.BootFaultPolicy
import FormLang.Architecture.BootIRQBudget

/-! One sampled receipt frame per dispatch boundary. Continuing calls must be
silent, but the converse is deliberately not assumed: a final timer can retire
its caller without emitting a row. We do not derive the samples from the IRQ
stack, assume UART progress, or treat a fuel prefix as a real DONE transfer. -/
namespace FormLang.Architecture.BootReportHistory
open Backend.X64.Receipt BootFaultPolicy BootNativeExecution

variable {length : Nat} {h : History length}

def stops (h : History length) := (List.range length).filter fun n => !h.keep n

theorem mem_stops {n : Nat} : n ∈ stops h ↔ n < length ∧ h.keep n = false := by
  simp [stops]

private theorem sorted (h : History length) : (stops h).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem at_most_two (h : History length) : (stops h).length ≤ 2 := by
  have ord := sorted h
  match e : stops h with
  | [] | [_] | [_,_] => simp
  | i :: j :: k :: rest =>
    rw [e] at ord
    simp only [List.pairwise_cons, List.forall_mem_cons] at ord
    have mem (n) (p : n ∈ i :: j :: k :: rest) := mem_stops.mp (e.symm ▸ p : n ∈ stops h)
    have hi := mem i (by simp)
    have hj := mem j (by simp)
    have hk := mem k (by simp)
    have := (h.two_retirements ord.1.1 hj.1 hi.2 hj.2).2
    have := ord.2.1.1
    omega

/-- The two off bits determine the whole retirement list, not just a subsequence. -/
theorem stops_eq {n m : Nat} (lt : n < m) (hm : m < length)
    (a : h.keep n = false) (b : h.keep m = false) : stops h = [n,m] := by
  have left := (mem_stops (h := h)).mpr ⟨Nat.lt_trans lt hm,a⟩
  have right := (mem_stops (h := h)).mpr ⟨hm,b⟩
  have ord := sorted h
  have bound := at_most_two h
  generalize stops h = l at *
  match l with
  | [] | [_] => simp_all
  | [i,j] =>
    simp at ord left right
    have : i = n ∧ j = m := by omega
    rw [this.1,this.2]
  | _ :: _ :: _ :: _ => simp at bound

theorem finished_iff : h.Finished ↔ ∃ n m, stops h = [n,m] := by
  constructor
  · rintro ⟨m,len,zero,_⟩
    have hm : m < length := by omega
    obtain ⟨b,n,lt,a⟩ := h.zero_requires_two hm zero
    exact ⟨n,m,stops_eq lt hm a b⟩
  · rintro ⟨n,m,e⟩
    have lt : n < m := by simpa [e] using sorted h
    have a := (mem_stops (h := h) (n := n)).mp (by simp [e])
    have b := (mem_stops (h := h) (n := m)).mp (by simp [e])
    obtain ⟨zero,len⟩ := h.two_retirements lt b.1 a.2 b.2
    exact ⟨m,len,zero,(h.terminal m b.1).mp zero⟩

/-- The receipt slot is a job identifier, not the dispatch token address. -/
def address (i : Bool) : Word := if i then 0x202000 else 0x201000

structure Samples (h : History length) where
  frame : Nat → Frame
  continuing : ∀ n, n < length → h.keep n = true → silent (frame n)
  owner : ∀ n, n < length → h.keep n = false → (frame n).slot = address (h.caller n)

namespace Samples
variable (s : Samples h)

def frames := (List.range length).map s.frame

def visible (n : Nat) := !decide (silent (s.frame n))

def value (n : Nat) := (report (s.frame n)).2

def receipt (n : Nat) : Row := (address (h.caller n), s.value n)

/-- Candidate rows in wire order. Malformed exits are checked separately. -/
theorem reports_eq : reports s.frames = ((stops h).filter s.visible).map s.receipt := by
  unfold reports frames stops
  rw [List.filter_map, List.map_map, List.filter_filter]
  have same : (List.range length).filter (fun n => s.visible n && !h.keep n) =
      (List.range length).filter s.visible := by
    apply List.filter_congr
    intro n hn
    cases k : h.keep n with
    | false => simp
    | true => simp [visible, s.continuing n (List.mem_range.mp hn) k]
  rw [same]
  apply List.map_congr_left
  intro n hn
  obtain ⟨hn,v⟩ := List.mem_filter.mp hn
  have off : h.keep n = false := by
    cases k : h.keep n with
    | false => rfl
    | true => simp [s.continuing n (List.mem_range.mp hn) k] at v
  exact Prod.ext (s.owner n (List.mem_range.mp hn) off) rfl

/-- Non-silent faults are legitimate abort rows. Only a malformed exit fails. -/
def terminal (n : Nat) := ¬silent (s.frame n) ∧ ¬malformed (s.frame n)

def Ready := ∃ n m, stops h = [n,m] ∧ h.caller n = false ∧ s.terminal n ∧ s.terminal m

private theorem valid_iff : (∀ f ∈ s.frames, ¬malformed f) ↔
    ∀ n ∈ stops h, ¬malformed (s.frame n) := by
  simp only [frames, List.forall_mem_map, List.mem_range]
  constructor
  · exact fun ok n hn => ok n (mem_stops.mp hn).1
  intro ok n hn
  cases k : h.keep n with
  | false => exact ok n (mem_stops.mpr ⟨hn,k⟩)
  | true => rcases s.continuing n hn k with v | v <;> simp [malformed,v]

private theorem pair_iff {a b : Option UInt8} {n m : Nat} (e : stops h = [n,m]) :
    ((∀ f ∈ s.frames, ¬malformed f) ∧ reports s.frames = ordered a b) ↔
      h.caller n = false ∧ s.terminal n ∧ s.terminal m ∧ s.value n = a ∧ s.value m = b := by
  have lt : n < m := by simpa [e] using sorted h
  have off := (mem_stops (h := h) (n := n)).mp (by simp [e])
  have last := (mem_stops (h := h) (n := m)).mp (by simp [e])
  have ne := BootIRQBudget.Trace.no_retry lt last.1 off.2
  rw [s.valid_iff, s.reports_eq, e]
  by_cases vn : silent (s.frame n) <;> by_cases vm : silent (s.frame m) <;>
    simp [visible,terminal,vn,vm,ordered,receipt]
  cases i : h.caller n <;> cases j : h.caller m <;> simp [i,j,address] at ne ⊢
  grind

def Success (a b : Option UInt8) := ∃ n m, stops h = [n,m] ∧ h.caller n = false ∧
  s.terminal n ∧ s.terminal m ∧ s.value n = a ∧ s.value m = b

private theorem success_iff (a b : Option UInt8) :
    ((∀ f ∈ s.frames, ¬malformed f) ∧ reports s.frames = ordered a b) ↔ s.Success a b := by
  constructor
  · intro ok
    have size := congrArg List.length ok.2
    rw [s.reports_eq, List.length_map] at size
    change _ = 2 at size
    have bound := List.length_filter_le s.visible (stops h)
    have cap := at_most_two h
    have pair : ∃ n m, stops h = [n,m] := by
      have len : (stops h).length = 2 := by omega
      generalize stops h = l at len ⊢
      match l with
      | [] | [_] | [_,_] | _ :: _ :: _ :: _ => simp_all
    obtain ⟨n,m,e⟩ := pair
    exact ⟨n,m,e,(s.pair_iff e).mp ok⟩
  · rintro ⟨n,m,e,ok⟩
    exact (s.pair_iff e).mpr ok

variable {image : ByteArray} (cert : accept image)
include cert

/-- With two reporting retirements, the actual row order follows dispatch,
including when that order is rejected by the fixed-order host parser. -/
theorem ordered_run {n m : Nat} (lt : n < m) (hm : m < length)
    (a : h.keep n = false) (b : h.keep m = false) (u : s.terminal n) (v : s.terminal m) :
    (program image).map (fun p => run p s.frames) =
      some (render [s.receipt n, s.receipt m] true) := by
  have e := stops_eq lt hm a b
  have ok : ∀ f ∈ s.frames, ¬malformed f := by
    rw [s.valid_iff, e]
    simp [u.2,v.2]
  rw [checked_run cert, done_reports ok, (done_iff _).mpr ok, s.reports_eq, e]
  simp [visible,u.1,v.1]

theorem transcript_iff (a b : Option UInt8) :
    (program image).map (fun p => run p s.frames) = some (transcript a b, .halt 16) ↔
      s.Success a b := (checked_transcript_iff cert _ _ _).trans (s.success_iff a b)

theorem host_iff (a b : Option UInt8) :
    host image s.frames = some (a,b) ↔ s.Success a b :=
  (checked_host_iff cert _ _ _).trans (s.success_iff a b)

theorem rejection_iff : host image s.frames = none ↔ ¬s.Ready := by
  constructor
  · rintro fail ⟨n,m,e,i,u,v⟩
    have ok := (s.host_iff cert _ _).mpr ⟨n,m,e,i,u,v,rfl,rfl⟩
    rw [fail] at ok
    cases ok
  · intro bad
    cases r : host image s.frames with
    | none => rfl
    | some p =>
      obtain ⟨a,b⟩ := p
      obtain ⟨n,m,e,i,u,v,_⟩ := (s.host_iff cert a b).mp r
      exact False.elim (bad ⟨n,m,e,i,u,v⟩)

theorem unfinished (active : ¬h.Finished) : host image s.frames = none := by
  apply (s.rejection_iff cert).mpr
  rintro ⟨n,m,e,_⟩
  exact active (finished_iff.mpr ⟨n,m,e⟩)

theorem reverse_completion {n m : Nat} (lt : n < m) (hm : m < length)
    (a : h.keep n = false) (b : h.keep m = false) (rev : h.caller n = true) :
    host image s.frames = none := by
  rw [s.rejection_iff cert]
  simp [Ready,stops_eq lt hm a b,rev]

/-- A retiring timer is not a canonical invalid response: it emits no row. -/
theorem timeout {k : Nat} (hk : k < length) (off : h.keep k = false)
    (tick : (s.frame k).vector = 32) : host image s.frames = none := by
  apply (s.rejection_iff cert).mpr
  rintro ⟨n,m,e,_,u,v⟩
  have mem := (mem_stops (h := h)).mpr ⟨hk,off⟩
  simp [e] at mem
  rcases mem with rfl | rfl
  · exact u.1 (.inl tick)
  · exact v.1 (.inl tick)

end Samples
end FormLang.Architecture.BootReportHistory
