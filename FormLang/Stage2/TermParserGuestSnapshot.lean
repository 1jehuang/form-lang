import FormLang.Stage2.TermParserGuestEntry
import FormLang.Stage2.TermParserGuestSnapshotLoops

/-!
# From the final token to `begin_parse` in slot 10

Use the three counted spans following the NUL. A quote starts a prefix of
snapshot operations: even a payload-only request traverses both earlier
spans. Flags are read before their cells become lengths. No validity of a
requested source or payload, or alignment of the image, is assumed.
-/
namespace FormLang.Stage2.TermParserGuest
open SelfHost SelfHost.Stage1 TermQuote

namespace Snap
variable {s t u v : St} {snap : Snapshot} {n i p : Nat} {xs : List Nat}

/-- After taking `n` snapshots, all later flags still have their input
values. The shared middle interval contains status, input, tokens and trie. -/
private structure Taken (s t : St) (snap : Snapshot) (n : Nat) : Prop where
  globals : t.regs R.globals = s.regs R.globals
  budget : t.regs R.budget = s.regs R.budget
  frame : ∀ k, 5000 ≤ k → k < 8000000 → t.mem k = s.mem k
  flags : ∀ i, n ≤ i → i < 3 → t.mem (4999-i) = s.mem (4999-i)
  copies : ∀ i, i < n → Copied t.mem snap i

private theorem Taken.start : Taken s s snap 0 :=
  ⟨rfl,rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩

private theorem apart (prior : Ready snap i) (lt : i < n) (bound : n < 3) :
    base i + (fields snap i).length ≤ base n := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · have size := (ready_image.mp prior).2.1
    rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl <;> simp [base,fields] <;> omega
  · have size := (ready_source.mp prior).2.2.1
    have eq : n = 2 := by omega
    rw [eq]
    change 8600000 + snap.source.length ≤ 8800000
    omega

private theorem base_low (i : Nat) : 8000000 ≤ base i := by
  unfold base
  split <;> first | decide | split <;> decide

private theorem Taken.advance (prev : Taken s t snap n)
    (globals : v.regs R.globals = t.regs R.globals) (budget : v.regs R.budget = t.regs R.budget)
    (same : ∀ k, k ≠ 4999-n → k < base n → v.mem k = t.mem k)
    (copy : Copied v.mem snap n) : Taken s v snap (n+1) := by
  have bound := copy.ready.1
  have lo := base_low n
  refine ⟨globals.trans prev.globals,budget.trans prev.budget,?_,?_,?_⟩
  · intro k a b
    exact (same k (by omega) (by omega)).trans (prev.frame k a b)
  · intro i a b
    exact (same _ (by omega) (by omega)).trans (prev.flags i (by omega) b)
  · intro i hi
    by_cases last : i = n
    · subst i; exact copy
    have prior := prev.copies i (by omega)
    have size := apart prior.ready (by omega : i < n) bound
    refine ⟨prior.ready,(same _ (by omega) (by omega)).trans prior.count,?_⟩
    have low := base_low i
    exact At_frame prior.data fun k a b => same k (by omega) (by omega)

private theorem Taken.finish (done : Taken s t snap n)
    (stop : ∀ i, n ≤ i → i < 3 → t.mem (4999-i) = 0) : Saved s t snap := by
  refine ⟨done.globals,done.budget,done.frame,?_⟩
  intro i req
  by_cases before : i < n
  · exact done.copies i before
  have ge := Nat.le_of_not_lt before
  exact (req.2.2 ((done.flags i ge req.1).symm.trans (stop i ge req.1))).elim

private structure Window (s : St) (p : Nat) (xs : List Nat) : Prop where
  status : s.mem 524286 ≠ 0
  lo : 5000 ≤ p
  room : p+1+xs.length ≤ 8000000
  count : s.mem p = xs.length
  data : At s.mem (p+1) xs

private theorem windows (input : SnapshotStart s snap) :
    Window s (s.regs R.pc+1) snap.image ∧
    Window s (s.regs R.pc+2+snap.image.length) snap.source ∧
    Window s (s.regs R.pc+2+snap.image.length+1+snap.source.length) snap.payload := by
  have lo := input.lo
  have room := input.room
  have data := input.data
  simp only [spans,ProofDriver.counted,List.length_append,List.length_cons] at room
  simp only [spans,ProofDriver.counted,List.cons_append,At_cons,At_append] at data
  obtain ⟨ni,im,ns,src,np,pay⟩ := data
  exact ⟨⟨input.status,by omega,by omega,ni,im⟩,
    ⟨input.status,by omega,by omega,ns,src⟩,⟨input.status,by omega,by omega,np,pay⟩⟩

private theorem Window.keep (w : Window s p xs) (prev : Taken s t snap n) : Window t p xs := by
  have lo := w.lo
  have room := w.room
  exact ⟨by rw [prev.frame _ (by decide) (by decide)]; exact w.status,lo,room,
    (prev.frame _ lo (by omega)).trans w.count,
    At_frame w.data fun k a b => prev.frame k (by omega) (by omega)⟩

private theorem Window.reading {cnt off : Nat} (w : Window s p xs) (zero : t.regs R.tmp = 0)
    (start : t.regs R.pc + off = p+1) (small : cnt < 5000)
    (mem : t.mem = Isa.upd s.mem cnt (s.mem p)) : Reading t off cnt xs := by
  have lo := w.lo
  refine ⟨?_,?_,?_,?_⟩
  · rw [mem,upd_apply,ite_eq_right (by omega)]; exact w.status
  · rw [mem,upd_apply,ite_eq_left rfl,zero,Nat.zero_add,w.count]
  · rw [start,zero,Nat.add_zero]; exact w.room
  · rw [start,zero,Nat.add_zero,mem]; exact At_upd_out w.data (.inl (by omega))

private theorem image (ok : Success B.snapshot s u) (flag : s.mem 4999 ≠ 0)
    (w : Window s (s.regs R.pc+1) snap.image) (fits : ∀ v ∈ snap.image, v < 2^64) :
    ∃ t, Success (B.copy_image.drop 7) t u ∧ Taken s t snap 1 ∧
      t.regs R.pc = s.regs R.pc ∧ t.regs R.tmp = snap.image.length := by
  let a := store s 4999 (s.mem (s.regs R.pc+1))
  have start := ok.after (t := a) (.no (decide_eq_false flag) (.store .refl))
  obtain ⟨pos,limit,ok⟩ := checked start w.status
  change 0 < s.mem (s.regs R.pc+1) at pos
  change s.mem (s.regs R.pc+1) ≤ 524288 at limit
  rw [w.count] at pos limit
  let b := setReg a R.tmp 0
  have r : Reading b 2 4999 snap.image := w.reading rfl rfl (by decide) rfl
  obtain ⟨t,done,part,whole⟩ := copyImage (ok.after (.assign (.label .refl))) r
  have copy : Copied t.mem snap 0 := ⟨ready_image.mpr ⟨pos,limit,whole,fits⟩,
    (part.frame 4999 (show 4999 < 8000000 by decide)).trans w.count,part.data⟩
  exact ⟨t,done,Taken.start.advance part.globals part.budget
    (fun k ne lt => (part.frame k lt).trans (ite_eq_right ne)) copy,part.pc,
    part.tmp.trans (Nat.zero_add _)⟩

private theorem source (prev : Taken s t snap 1) (ok : Success B.source_span t u)
    (w : Window t (t.regs R.pc+2+t.regs R.tmp) snap.source) :
    ∃ v, Success (B.copy_source.drop 6) v u ∧ Taken s v snap 2 ∧
      v.regs R.pc = t.regs R.pc+2+t.regs R.tmp ∧ v.regs R.tmp = snap.source.length := by
  let p := t.regs R.pc+2+t.regs R.tmp
  let a := store (setReg t R.pc p) 4998 (t.mem p)
  have start := ok.after (t := a) (.assign (.store .refl))
  obtain ⟨pos,limit,ok⟩ := checked start w.status
  change 0 < t.mem p at pos
  change t.mem p ≤ 131072 at limit
  rw [w.count] at pos limit
  let b := setReg a R.tmp 0
  have r : Reading b 1 4998 snap.source := w.reading rfl rfl (by decide) rfl
  obtain ⟨v,done,part,valid⟩ := copySource (ok.after (.assign (.label .refl))) r pos
  have prior := ready_image.mp (prev.copies 0 (by decide)).ready
  have copy : Copied v.mem snap 1 := ⟨ready_source.mpr ⟨prior,pos,limit,valid⟩,
    (part.frame 4998 (show 4998 < 8600000 by decide)).trans w.count,part.data⟩
  exact ⟨v,done,prev.advance part.globals part.budget
    (fun k ne lt => (part.frame k lt).trans (ite_eq_right ne)) copy,part.pc,
    part.tmp.trans (Nat.zero_add _)⟩

private theorem saveLength (offset : Fin (2^64)) (endpos : t.regs R.base = offset.val+n) :
    Run (.scalar (.store (.lit 4997) (.bin (.reg R.base) .sub (.lit offset))) ::
      .label Label.begin_parse.bytes :: B.begin_parse) t B.begin_parse (store t 4997 n) := by
  apply Run.store
  change Run _ (store t 4997 (t.regs R.base - offset.val)) _ _
  rw [endpos,Nat.add_sub_cancel_left]
  exact .label .refl

private theorem payload (prev : Taken s t snap 2) (ok : Success (B.copy_source.drop 6) t u)
    (flag : t.mem 4997 ≠ 0) (w : Window t (t.regs R.pc+1+t.regs R.tmp) snap.payload) :
    ∃ v, Success B.begin_parse v u ∧ Taken s v snap 3 := by
  let p := t.regs R.pc+1+t.regs R.tmp
  let a := setReg t R.pc p
  have start := ok.after (t := a) (.no (decide_eq_false flag) (.assign .refl))
  obtain ⟨pos,limit,ok⟩ := checked start w.status
  change 0 < t.mem p at pos
  change t.mem p ≤ 241664 at limit
  rw [w.count] at pos limit
  let b := setReg (setReg a R.start (p + t.mem p)) R.base 8800000
  have endpos : b.regs R.start = b.regs R.pc + snap.payload.length := congrArg (p + ·) w.count
  have room : b.regs R.start ≤ 8000000 := by
    rw [endpos]; change p + snap.payload.length ≤ 8000000
    have := w.room
    omega
  have run : Success B.unpack b u := ok.after (.assign (.assign (.label .refl)))
  obtain ⟨v,done,out,base,valid⟩ := unpack run w.status (Nat.le_refl _) endpos room w.data pos
  have prior := ready_source.mp (prev.copies 1 (by decide)).ready
  have ready : Ready snap 2 := ready_payload.mpr ⟨prior.1,prior.2,pos,limit,valid⟩
  let bytes := payloadBytes snap.payload
  have size : v.regs R.base = 8800000 + bytes.length := by
    rw [payloadBytes_length]; exact base
  have data : At v.mem 8800000 bytes := by
    unfold bytes
    rw [payloadBytes_exact valid]
    exact out.data
  have copy : Copied (store v 4997 bytes.length).mem snap 2 :=
    ⟨ready,rfl,At_upd_out data (.inl (by decide))⟩
  exact ⟨_,done.after (saveLength 8800000 size),prev.advance out.globals out.budget
    (fun k ne lt => (ite_eq_right ne).trans (out.frame k lt)) copy⟩

private theorem sourceTest (ok : Success (B.copy_image.drop 7) t u) :
    Success B.source_span t u ∨ (Success B.begin_parse t u ∧ t.mem 4998 = 0 ∧ t.mem 4997 = 0) := by
  by_cases src : t.mem 4998 ≠ 0
  · exact .inl (ok.after (.yes (decide_eq_true src) .refl))
  have next := ok.after (.no (decide_eq_false src) .refl)
  by_cases pay : t.mem 4997 = 0
  · exact .inr ⟨next.after (.yes (decide_eq_true pay) .refl),Decidable.not_not.mp src,pay⟩
  exact .inl (next.after (.no (decide_eq_false pay) (.label .refl)))

end Snap
open Snap

/-- A successful run from immediately after the NUL token reaches the
parser with every requested immutable snapshot and the lexer frame intact. -/
theorem snapshot {s u : St} {snap : TermQuote.Snapshot} (input : SnapshotStart s snap)
    (ok : Success B.snapshot s u) : ∃ t, Success B.begin_parse t u ∧ Saved s t snap := by
  by_cases skip : s.mem 4999 = 0
  · exact ⟨s,ok.after (.yes (decide_eq_true skip) .refl),rfl,rfl,fun _ _ _ => rfl,
      fun _ req => (req.2.1 skip).elim⟩
  obtain ⟨im,src,pay⟩ := windows input
  obtain ⟨t,next,first,pc,tmp⟩ := image ok skip im input.fits
  rcases sourceTest next with run | ⟨done,noSrc,noPay⟩
  · obtain ⟨v,last,second,pos,len⟩ := source first run (by rw [pc,tmp]; exact src.keep first)
    by_cases stop : v.mem 4997 = 0
    · refine ⟨v,last.after (.yes (decide_eq_true stop) .refl),second.finish ?_⟩
      intro i lo hi
      have : i = 2 := by omega
      subst i; exact stop
    obtain ⟨x,done,all⟩ := payload second last stop (by rw [pos,len,pc,tmp]; exact pay.keep second)
    exact ⟨x,done,all.finish (by intros; omega)⟩
  · refine ⟨t,done,first.finish ?_⟩
    intro i lo hi
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · exact noSrc
    · exact noPay

end FormLang.Stage2.TermParserGuest
