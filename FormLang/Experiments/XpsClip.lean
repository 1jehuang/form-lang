import FormLang.Experiments.XpsABI
import FormLang.Experiments.XpsMap

/-! Compose the decoded Map.form clip adapter with the Form leaf. In
contrast to a firmware call, the nested callee is executed, not assumed
to return. Both return slots are read at their original low addresses. -/
namespace FormLang.Experiments.XpsABI
open Backend.X64 XpsPage
open Backend.X64.Dispatch.Low (Hit Stable)

/-- Below clip's RSP there is 8 bytes of padding, its inner CALL's link
and six saved registers. Only the seven used words need hits. -/
structure ClipFrame (b : Nat) (t : XSt) : Prop extends Ready b 64 t where
  slots : ∀ i, i < 7 → ∀ w, Hit t.m (t.r RSP - 16 - 8*i) w
  outer : Hit t.m (t.r RSP) false
  supervisor : t.m.cpl ≠ 3
  words : ∀ q, q < 16 → t.r q < W

theorem clipEntry {b : Nat} {t : XSt} (h : ClipFrame b t) :
    let c := issue clip b t
    c.ip = b + 0x1b80 ∧ Called t c.cpu 16 (b + 0x1755) ∧
      arguments c.cpu = arguments t ∧ Frame c.cpu := by
  let c := issue clip b t
  have room := h.room
  have sp : c.cpu.r RSP = t.r RSP - 16 := by change t.r RSP - 8 - 8 = _; omega
  have mem (p : Nat) : c.cpu.m.mem p =
      if p = t.r RSP - 16 then b + 0x1755 else t.m.mem p := by
    rw [show t.r RSP - 16 = t.r RSP - 8 - 8 by omega]; rfl
  have regs (q : Nat) (hq : q ≠ RSP) : c.cpu.r q = t.r q := by
    simp [c, issue, clip, step, push, write, XSt.set, XSt.r, X86.upd, hq]
  have align : c.cpu.r RSP % 16 = 8 := by rw [sp]; have := h.aligned; omega
  have st : Stable t c.cpu := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨rfl, ⟨sp, align, ?_, ?_, ?_, h.direction⟩, rfl,
    ⟨?_, align, ?_, ?_, ?_, h.supervisor, h.direction⟩⟩
  · rw [sp, mem, ite_eq_left rfl]
  · intro q hq; apply regs; simp [saved] at hq; unfold RSP; omega
  · intro p hp; rw [mem, ite_eq_right (by omega)]
  · rw [sp]; omega
  · intro i hi w; rw [sp]; exact st.hit (h.slots (i+1) (by omega) w)
  · rw [sp]; exact st.hit (h.slots 0 (by decide) false)
  · intro q hq
    by_cases eq : q = RSP
    · rw [eq, sp]; have := h.fit; omega
    · rw [regs q eq]; exact h.words q hq

def packed (d : Row) := (choose d).pages * 2^32 + (choose d).first

private theorem fits (d : Row) :
    (choose d).first < 2^32 ∧ (choose d).pages < 2^32 ∧
      ((choose d).pages = 0 → (choose d).first = 0) := by
  simp only [choose]; split
  · simp only; omega
  · exact ⟨by decide, by decide, fun _ => rfl⟩

private theorem pack (d : Row) :
    ((choose d).first ||| (((choose d).pages <<< 32) % W)) = packed d := by
  obtain ⟨lo, hi, _⟩ := fits d
  have fit : (choose d).pages <<< 32 < W := by rw [Nat.shiftLeft_eq]; omega
  rw [Nat.mod_eq_of_lt fit, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt lo, Nat.shiftLeft_eq]
  rfl

/-- The two extractions and zero branch used by mapSummary. -/
theorem unpack (d : Row) :
    packed d >>> 32 = (choose d).pages ∧ packed d &&& 0xffffffff = (choose d).first ∧
    (packed d = 0 ↔ (choose d).pages = 0) ∧ packed d < W := by
  obtain ⟨lo, hi, zero⟩ := fits d
  rw [Nat.shiftRight_eq_div_pow, show (0xffffffff : Nat) = 2^32-1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  unfold packed
  omega

/-- Executing the caller's update on this packed word is precisely one
step of the map summary, including its no-page and minimum branches. -/
def update (s : Summary) (part : Nat) : Summary :=
  if part = 0 then s else
    let start := part &&& 0xffffffff
    ⟨if s.least = 0 then start else if s.least ≤ start then s.least else start,
      s.total + (part >>> 32)⟩

theorem update_eq (s : Summary) (d : Row) : update s (packed d) = s.push d := by
  obtain ⟨count, start, zero, _⟩ := unpack d
  simp only [update, count, start, zero, Summary.push, Nat.min_def]

/-- clip's actual direct target, a witnessed execution through form_page,
the readable return to the adapter and its own return to the caller. The
only memory that can change is one link word and six leaf saves. -/
theorem clipRun {b : Nat} {t : XSt} (h : ClipFrame b t) (valid : (arguments t).valid) :
    let c := issue clip b t
    c.ip = b + 0x1b80 ∧
    ∃ u pc n, XSteps program 0 c.cpu pc u n ∧ fetchX program pc = some .ret ∧
      Hit u.m (u.r RSP) false ∧ (ret u).ip = b + clip.code.link ∧
      let z := finish clip (ret u).cpu
      Hit z.cpu.m (t.r RSP) false ∧ Returned t saved z ∧
      z.cpu.r 0 = packed (arguments t) ∧
      (∀ p, p < t.r RSP - 64 ∨ t.r RSP - 8 ≤ p → z.cpu.m.mem p = t.m.mem p) := by
  intro c
  obtain ⟨dest, call, args, frame⟩ := clipEntry h
  obtain ⟨u, pc, n, run, fetch, span, savedRegs, sp, df, hit, link, stable, mem⟩ :=
    identityStack frame (args.symm ▸ valid)
  rw [args] at span
  have room := h.room
  have s : u.r RSP + 8 + 8 = t.r RSP := by rw [sp, call.sp]; omega
  have ctx : Stable t c.cpu := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have keep (p : Nat) (hp : p < t.r RSP - 64 ∨ t.r RSP - 8 ≤ p) : u.m.mem p = t.m.mem p := by
    rw [mem _ (by rw [call.sp]; omega)]
    change (if p = t.r RSP - 8 - 8 then b + 0x1755 else t.m.mem p) = _
    exact ite_eq_right (by omega)
  refine ⟨dest, u, pc, n, run, fetch, hit, link.trans call.ra, ?_,
    ⟨?_, ?_, ?_, df⟩, ?_, keep⟩
  · exact (ctx.trans stable).hit h.outer
  · change u.m.mem (u.r RSP + 8 + 8) = _; rw [s]; exact keep _ (by omega)
  · change u.r RSP + 8 + 8 + 8 = _; rw [s]
  · intro q hq
    have keepReg := (savedRegs q hq).trans (call.regs q hq)
    have ne : q ≠ 4 ∧ q ≠ 0 ∧ q ≠ 2 := by simp [saved] at hq; omega
    simpa [finish, clip, ret, step, exec1, RSP, ne.1, ne.2.1, ne.2.2] using keepReg
  · change (u.r 0 ||| ((u.r 2 <<< 32) % W)) = _
    have lo : u.r 0 = (choose (arguments t)).first := congrArg Span.first span
    have hi : u.r 2 = (choose (arguments t)).pages := congrArg Span.pages span
    rw [lo, hi, pack]

/-- Consumer-level corollary for a completed snapshot. The fold does not
need to materialize the list of pages that specifies its two fields. -/
theorem packedSummary (ds : List Row) :
    ((ds.map packed).foldl update ⟨0, 0⟩).describes (eligible ds) := by
  have eq (rows : List Row) (s : Summary) :
      (rows.map packed).foldl update s = rows.foldl Summary.push s := by
    induction rows generalizing s with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons, List.foldl_cons, update_eq, ih]
  rw [eq]; exact summary_exact ds

-- The development gate supplies the observed normalized rows as Nat
-- literals. Reduce only a small fold, never the expanded list of pages.
scoped instance (d : Row) : Decidable d.valid := by unfold Row.valid; infer_instance
scoped instance : DecidableRel Row.apart := fun a b => by unfold Row.apart; infer_instance

structure Confirmed (ds : List Row) (least total : Nat) : Prop where
  valid : ∀ d ∈ ds, d.valid
  apart : ds.Pairwise Row.apart
  nodup : (eligible ds).Nodup
  result : (Summary.mk least total).describes (eligible ds)

theorem confirm {ds : List Row} {least total : Nat} (hv : ∀ d ∈ ds, d.valid)
    (ha : ds.Pairwise Row.apart)
    (result : let s := (ds.map packed).foldl update ⟨0,0⟩
              s.least = least ∧ s.total = total) : Confirmed ds least total := by
  refine ⟨hv, ha, distinct ha, ?_⟩
  rw [← result.1, ← result.2]
  exact packedSummary ds

end FormLang.Experiments.XpsABI
