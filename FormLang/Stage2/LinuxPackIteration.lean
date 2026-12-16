import FormLang.Stage2.LinuxPackString

/-! Retire one iteration of any of the five loops. Unlike successful LOOP
and REP back edges, a bad element advances RSI but does not decrement RCX.
Only dword narrowing writes a truncated element before branching to bad. -/
namespace FormLang.Stage2.LinuxPack
open Backend.X64 (XSt)
open Backend.Rv64 (le)
open Artifact (Bytes)

variable {p : Layout} {x y : XSt} {s d n v : Nat} {l : Loop}

private theorem dword_test (c : Cursor x s d n) (value : x.r 0 = v) :
    ∃ y, Steps 0x23b x (if v < 256^4 then 0x245 else 0x16d) y ∧ Dry x y ∧ Cursor y s d n := by
  let y := { x.set 0 (v/2^32) with cf := decide (v/2^31%2 = 1), zf := decide (v/2^32 = 0) }
  have shift : Steps 0x23b x 0x23f y := one (op := .shrRAX32) (len := 4) rfl (by rw [tick,value])
  have dry : Dry x y := by
    refine ⟨⟨rfl,?_,fun h => h,fun h => h⟩,rfl⟩
    intro r h0 _ _ _ _ _
    change (x.set 0 (v/2^32)).r r = x.r r
    simp [h0]
  refine ⟨y,shift.trans (one (op := .jcc .ne (-216)) (len := 6) rfl ?_),dry,
    ⟨c.df,c.src,c.dst,c.rcx⟩⟩
  have test : taken y .ne = true ↔ ¬v < 256^4 := by simp [y,taken]
  rw [tick]
  by_cases ok : v < 256^4
  · rw [ite_eq_right (fun e => test.mp e ok),ite_eq_left ok]
  · rw [ite_eq_left (test.mpr ok),ite_eq_right ok]; rfl

private theorem checked (c : Cursor x s d n) (value : x.r 0 = v) (ok : v < 256^l.output) :
    ∃ y, Steps l.stored x l.branch y ∧ Dry x y ∧ Cursor y s d n := by
  by_cases e : l = .pack4
  · subst l
    obtain ⟨_,t,d,r⟩ := dword_test c value
    rw [ite_eq_left (show v < 256^4 from ok)] at t
    exact ⟨_,t,d,r⟩
  · have eq : l.branch = l.stored := by cases l <;> first | rfl | contradiction
    rw [eq]
    exact ⟨x,.refl,.refl x,c⟩

private theorem branch_op (ordinary : l ≠ .words) :
    ∃ rel, code.lookup l.branch = some (.loop rel,2) ∧
      l.branch+2 = l.done ∧ target (l.branch+2) rel = l.first := by
  cases l with
  | pack1 => exact ⟨-17,rfl,rfl,rfl⟩
  | unpack1 => exact ⟨-10,rfl,rfl,rfl⟩
  | pack4 => exact ⟨-15,rfl,rfl,rfl⟩
  | unpack4 => exact ⟨-5,rfl,rfl,rfl⟩
  | words => contradiction

private theorem branch (ordinary : l ≠ .words) (c : Cursor x s d (n+1)) :
    Steps l.branch x (l.pc n) (x.set 1 n) := by
  obtain ⟨_,op,fall,jump⟩ := branch_op ordinary
  apply one op
  rw [tick,c.decrement,jump,fall,Loop.pc]

/-- A single REP MOVSQ element goes through a read translation and then
a separate write translation. It does not clobber the accumulator. -/
theorem Access.rep (a : Access p .words x s d n v) :
    ∃ z, Steps 0x24e x (Loop.words.pc n) z ∧ Stable x z ∧ Cursor z (s+8) (d+8) n ∧
      z.r 0 = x.r 0 ∧ Patch p x z d (le v 8) := by
  have c := a.cursor
  obtain ⟨y,rd,dry,regs⟩ := mapped_read a.src a.srcLane (Loop.words.widths.1) a.fit a.holds
  obtain ⟨u,wr,st,regs',patch⟩ := mapped_write (x := y) (dry.hit a.dst) a.dstLane
    Loop.words.widths.2.pos v
  let z := ((u.set 6 (s+8)).set 7 (d+8)).set 1 n
  have dz : Dry u z := ((Dry.set _ 6 _ (by decide)).trans (.set _ 7 _ (by decide))).trans
    (.set _ 1 _ (by decide))
  have stable := (dry.toStable.trans st).trans dz.toStable
  refine ⟨z,one (op := .repMovsq) (len := 3) rfl ?_,stable,
    ⟨stable.df.trans c.df,rfl,rfl,rfl⟩,congrFun (regs'.trans regs) 0,(patch.before dry.mem).after dz.mem⟩
  change read x s 8 = _ at rd
  change write y d 8 v = _ at wr
  have src : advance x 6 8 = s+8 := c.advance_src a.srcRoom
  have dst : advance x 7 8 = d+8 := c.advance_dst a.dstRoom
  simp only [tick,c.rcx,Nat.succ_ne_zero,ite_false,c.src,rd,Option.bind_eq_bind,
    Option.bind_some,c.dst,wr,src,dst,c.decrement]
  rfl

theorem Access.success (a : Access p l x s d n v) (ok : v < 256^l.output) :
    ∃ z, Steps l.first x (l.pc n) z ∧ Stable x z ∧ Cursor z (s+l.input) (d+l.output) n ∧
      Patch p x z d (le v l.output) := by
  by_cases rep : l = .words
  · subst l
    obtain ⟨z,t,st,c,_,patch⟩ := a.rep
    exact ⟨z,t,st,c,patch⟩
  obtain ⟨_,t,st,c,value,patch⟩ := a.store rep (by intro e; subst l; exact ok)
  obtain ⟨u,test,dry,r⟩ := checked c value ok
  have dz := dry.trans (Dry.set u 1 n (by decide))
  exact ⟨_,t.trans (test.trans (branch rep r)),st.trans dz.toStable,
    ⟨r.df,r.src,r.dst,rfl⟩,patch.after dz.mem⟩

/-- Bytes written by the failing element itself, excluding the preceding
successful prefix. LODSQ has already advanced the source in both cases. -/
def Loop.failedBytes (l : Loop) (v : Nat) : Bytes := if l = .pack4 then le v 4 else []

theorem Access.fault (a : Access p l x s d n v) (bad : 256^l.output ≤ v) :
    ∃ z, Steps l.first x 0x16d z ∧ Stable x z ∧
      Cursor z (s+l.input) (d+(l.failedBytes v).length) (n+1) ∧ Patch p x z d (l.failedBytes v) := by
  have narrow : l = .pack1 ∨ l = .pack4 := by
    have fit := a.fit
    cases l <;> simp [Loop.input,Loop.output] at fit bad ⊢ <;> omega
  rcases narrow with rfl | rfl
  · obtain ⟨_,run,dry,c,value⟩ := a.load (by decide)
    have test := byte_test value a.fit
    rw [ite_eq_right (show ¬v < 256 from Nat.not_lt.mpr bad)] at test
    have dz := dry.trans (Dry.flags _ v 255)
    exact ⟨_,run.trans test,dz.toStable,⟨c.df,c.src,c.dst,c.rcx⟩,
      (Patch.empty p x d).after dz.mem⟩
  · obtain ⟨_,run,st,c,value,patch⟩ := a.store (by decide) (by simp)
    obtain ⟨z,test,dry,r⟩ := dword_test c value
    rw [ite_eq_right (show ¬v < 256^4 from Nat.not_lt.mpr bad)] at test
    refine ⟨z,run.trans test,st.trans dry.toStable,?_,patch.after dry.mem⟩
    simpa [Loop.failedBytes,Loop.output] using r

end FormLang.Stage2.LinuxPack
