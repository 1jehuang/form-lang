import FormLang.Stage2.ImportsGuestSafeScan
import FormLang.Stage2.ImportsGuestSafeFinish

/-! Classify nonempty rows, checking each fixed-offset load. The six-letter
import path saves the precise return cursor, and the first word's whitespace
cost leaves extra room for a request terminator or a child stack frame. -/
namespace FormLang.Stage2.ImportsGuest.Safety

structure Strip (s t : St) (e : Nat) : Prop where
  stable : Stable s t
  low : s.regs R.p ≤ t.regs R.start
  lt : t.regs R.start < t.regs R.stop
  stop : t.regs R.stop ≤ t.regs R.p
  hi : t.regs R.p ≤ e
  pad : t.regs R.stop < t.regs R.p ∨ t.regs R.p = e
  last : Solid (s.mem (t.regs R.stop - 1))
  gap : t.regs R.split = 0 ∨ t.regs R.split + 1 < t.regs R.stop ∨ t.regs R.split = t.regs R.stop

structure Saved (s t : St) (e r : Nat) : Prop where
  mem : t.mem = Isa.upd s.mem (s.regs R.sp+1) r
  heap : t.regs R.heap = s.regs R.heap
  limit : t.regs R.limit = s.regs R.limit
  out : t.regs R.out = s.regs R.out
  requests : t.regs R.requests = s.regs R.requests
  sp : t.regs R.sp = s.regs R.sp
  stop : t.regs R.stop ≤ r
  hi : r ≤ e

structure Ref (s t : St) (e r : Nat) : Prop extends Saved s t e r where
  start : t.regs R.start = t.regs R.p
  paid : s.regs R.p + 7 ≤ t.regs R.p
  lt : t.regs R.p < t.regs R.stop

variable {s t : St} {e r : Nat}

private theorem skip (a : Saved s t e r) (hi : e < 4797152)
    (last : Solid (t.mem (t.regs R.stop-1))) (paid : s.regs R.p + 6 ≤ t.regs R.p)
    (lt : t.regs R.p + 1 < t.regs R.stop) (tail : ∀ {u}, Ref s u e r → Guard B.intern u) :
    Guard B.skip t := by
  induction fuel : t.regs R.stop - t.regs R.p using Nat.strongRecOn generalizing t with
  | ind fuel ih =>
    have bound := a.hi
    have stop := a.stop
    let u := setReg (setReg t R.p (t.regs R.p+1)) R.ch (t.mem (t.regs R.p+1))
    have save : Saved s u e r := ⟨a.mem,a.heap,a.limit,a.out,a.requests,a.sp,a.stop,a.hi⟩
    have step : s.regs R.p + 7 ≤ t.regs R.p + 1 := Nat.succ_le_succ paid
    have name : Guard B.name u := .assign trivial (.jump (tail ⟨⟨a.mem,a.heap,a.limit,a.out,
      a.requests,a.sp,a.stop,a.hi⟩,rfl,step,lt⟩))
    have loop (ws : ¬ Solid (t.mem (t.regs R.p + 1))) : Guard B.skip u := by
      have more : t.regs R.p + 1 + 1 < t.regs R.stop := by
        by_cases eq : t.regs R.p + 1 = t.regs R.stop - 1
        · rw [eq] at ws; contradiction
        omega
      exact ih (t.regs R.stop - (t.regs R.p + 1)) (by omega) save last
        (Nat.le_succ_of_le paid) more rfl
    refine .assign (by import_bounds) (.assign (by import_bounds) (.branch ⟨trivial,trivial⟩ ?_ ?_))
    · exact fun eq => loop (fun solid => solid.1 (of_decide_eq_true eq))
    intro _
    refine .branch ⟨trivial,trivial⟩ (fun _ => name) ?_
    intro ge
    have low : ¬ t.mem (t.regs R.p + 1) < 9 := of_decide_eq_false ge
    refine .branch ⟨trivial,trivial⟩ ?_ (fun _ => .label name)
    intro le
    have high : t.mem (t.regs R.p + 1) ≤ 13 := of_decide_eq_true le
    exact loop (fun solid => by have := solid.2; omega)

private theorem save (a : Strip s t e) (low : 5129 < s.regs R.p) (hi : e < 4797152)
    (top : s.regs R.sp ≤ 5128) (len : t.regs R.split = t.regs R.start + 6)
    (ne : t.regs R.split ≠ t.regs R.stop)
    (tail : ∀ {u r}, Ref s u e r → Guard B.intern u) : Guard (B.keyword.drop 12) t := by
  obtain ⟨mem,heap,limit,out,requests,sp,_⟩ := a.stable
  have begin := a.low
  have gap := a.gap
  have lt : t.regs R.split + 1 < t.regs R.stop := by omega
  refine .store (by import_bounds) (.assign trivial (.label (skip (s := s) (r := t.regs R.p)
    ⟨?_,heap,limit,out,requests,sp,a.stop,a.hi⟩ hi ?_ (show s.regs R.p + 6 ≤ t.regs R.split by omega) lt tail)))
  · change Isa.upd t.mem (t.regs R.sp+1) (t.regs R.p) = _; rw [sp,mem]
  · change Solid (Isa.upd t.mem (t.regs R.sp+1) (t.regs R.p) (t.regs R.stop-1))
    rw [Isa.upd,ite_eq_right (by omega),mem]; exact a.last

private theorem Strip.kind (a : Strip s t e) (k : Nat) : Strip s (setReg t R.kind k) e :=
  ⟨a.stable,a.low,a.lt,a.stop,a.hi,a.pad,a.last,a.gap⟩

private theorem localKeywords (t : St) (hi : t.regs R.start < 4797152)
    (plain : Guard B.localLine t) (proof : Guard B.proof t) :
    Guard B.definition t ∧ Guard B.theorem_kw t := by
  constructor
  · iterate 3 refine .branch (by import_bounds) (fun _ => plain) (fun _ => ?_)
    exact .jump proof
  · iterate 7 refine .branch (by import_bounds) (fun _ => plain) (fun _ => ?_)
    exact .label proof

private theorem keyword (a : Strip s t e) (low : 5129 < s.regs R.p) (hi : e < 4797152)
    (top : s.regs R.sp ≤ 5128) (locals : ∀ {u}, Strip s u e → Guard B.localLine u)
    (ref : ∀ {u r}, Ref s u e r → Guard B.intern u) : Guard B.keyword t := by
  let u := setReg t R.kind 1
  have b : Strip s u e := a.kind _
  have bound : t.regs R.start < 4797152 := by have := a.lt; have := a.stop; have := a.hi; omega
  have plain := locals b
  have proof : Guard B.proof u := .assign trivial (.label (locals (b.kind 2)))
  obtain ⟨defn,thm⟩ := localKeywords u bound plain proof
  refine .assign trivial (.branch (by import_bounds) (fun _ => defn) ?_)
  refine fun _ => .branch (by import_bounds) (fun _ => thm) ?_
  refine fun _ => .branch (by import_bounds) (fun _ => plain) ?_
  intro matchLen
  have len : t.regs R.split = t.regs R.start + 6 := by
    have : ¬ t.regs R.split ≠ t.regs R.start + 6 := of_decide_eq_false matchLen
    omega
  iterate 6 refine .branch (by import_bounds) (fun _ => plain) (fun _ => ?_)
  refine .branch ⟨trivial,trivial⟩ (fun _ => badImport _) ?_
  exact fun _ => .branch ⟨trivial,trivial⟩ (fun _ => badImport _)
    (fun ne => save b low hi top len (of_decide_eq_false ne) ref)

theorem readLine (text : Text s.mem (s.regs R.p) e (s.regs R.limit)) (live : s.regs R.p < e)
    (top : s.regs R.sp ≤ 5128) (blank : ∀ {u}, Row s u e → Guard B.next_line u)
    (locals : ∀ {u}, Strip s u e → Guard B.localLine u)
    (ref : ∀ {u r}, Ref s u e r → Guard B.intern u) : Guard (B.next_line.drop 1) s := by
  have range := text.range
  have low : 5129 < s.regs R.p := by omega
  have hi : e < 4797152 := by omega
  refine row text live ?_
  intro t a
  refine .branch ⟨trivial,trivial⟩ (fun _ => blank a) ?_
  intro nz
  obtain ⟨lo,lt,last⟩ := a.word (of_decide_eq_false nz)
  have b : Strip s t e := ⟨a.stable,lo,lt,a.stop,a.hi,a.pad,last,by have := a.gap; omega⟩
  refine .branch ⟨trivial,trivial⟩ (fun _ => keyword b low hi top locals ref) ?_
  exact fun _ => .assign trivial (.label (keyword ⟨a.stable,lo,lt,a.stop,a.hi,a.pad,last,
    .inr (.inr rfl)⟩ low hi top locals ref))

end FormLang.Stage2.ImportsGuest.Safety
