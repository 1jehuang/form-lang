import FormLang.Backend.X64UserCopyLink

/-!
# Actual read and write attempts in the linked quadword copier

Use the same decoder and deterministic byte-PC executor as the contract.
A faulting word is an attempted read even though the probe never retired.
Count instructions up to, but not including, RET. Fault delivery and RET
are not charged, and the separate handler's own memory is not modeled.
-/
namespace FormLang.Backend.X64.UserLink

abbrev Log := List Nat × List Nat

/-- Ordered read and write projections of explicit MOV accesses, using the
    pre-state registers. The checked code has no subword or stack MOVs. -/
def observe (i : XInstr) (t : XSt) (log : Log) : Log :=
  match i with
  | .ld _ a => (t.r a :: log.1, log.2)
  | .st a _ => (log.1, t.r a :: log.2)
  | _ => log

inductive Trace (m : Image) (user : Nat → Option Nat) : Int → XSt → XSt → Nat → Log → Prop where
  | done {p t} : m.fetch p = some (.ret,1) → Trace m user p t t 0 ([],[])
  | step {p t q v u n c log i w} : m.fetch p = some (i,w) → tick m user p t = some (q,v,n) →
      Trace m user q v u c log → Trace m user p t u (c+n) (observe i t log)

variable {m : Image} {user : Nat → Option Nat} {p q : Int} {i : XInstr} {t u v : XSt}
  {n c : Nat} {log : Log}

theorem Trace.run (tr : Trace m user p t u c log) :
    ∃ r, Run m user p t r u c ∧ m.fetch r = some (.ret,1) := by
  induction tr with
  | done read => exact ⟨_, .stop, read⟩
  | step _ action _ ih =>
    obtain ⟨r,steps,last⟩ := ih
    exact ⟨r,.step action steps,last⟩

/-- The data attempt selected at any stopped prefix is in the full trace.
Neither the read nor its retirement is a premise. -/
theorem Trace.covers (tr : Trace m user p t u c log) (part : Run m user p t q v n)
    (read : m.fetch q = some (i,w)) :
    (observe i v ([],[])).1 ⊆ log.1 ∧ (observe i v ([],[])).2 ⊆ log.2 := by
  induction part generalizing c log with
  | stop =>
    cases tr with
    | done ret => rw [ret] at read; cases read; exact ⟨List.Subset.refl _,List.Subset.refl _⟩
    | @step _ _ _ _ _ _ _ _ ins _ fetch _ _ =>
      rw [fetch] at read; cases read
      cases i <;> simp [observe]
  | step act _ ih =>
    cases tr with
    | done ret => simp [tick,ret,advance] at act
    | @step _ _ _ _ _ _ _ _ ins _ _ action rest =>
      rw [act] at action; cases action
      obtain ⟨rs,ws⟩ := ih rest read
      exact ⟨List.Subset.trans rs (by cases ins <;> simp [observe]),
        List.Subset.trans ws (by cases ins <;> simp [observe])⟩

private theorem before (ok : m.check = true) (fetch : fetchX ucCode p = some i)
    (other : ¬UserLd i t) (step : next i p t = some q)
    (tail : Trace m user (m.loc q) (exec1 i t) u c log) :
    Trace m user (m.loc p) t u (c+1) (observe i t log) := by
  have effect : observe (withRel (relAt ucCode p.toNat i) i) t log = observe i t log := by
    cases i <;> rfl
  rw [← effect]
  exact .step (decode ok fetch).1 (issue ok fetch other step) tail

/-- First absent word, or the end of the request. -/
structure First (user : Nat → Option Nat) (s n j : Nat) : Prop where
  bound : j ≤ n
  present : ∀ a < j, user (s+8*a) ≠ none
  missing : j < n → user (s+8*j) = none

def probes (s n j : Nat) := List.range' s (if j < n then j+1 else j) 8

private theorem finish (ok : m.check = true) (t : XSt) :
    Trace m user (m.loc 10) t (t.set 0 (t.r 2)) 1 ([],[]) :=
  before (p := 10) (q := 11) (i := .movR 0 2) ok rfl (by simp [UserLd]) rfl
    (.done (decode (k := 11) (i := .ret) ok rfl).1)

private theorem test_done (ok : m.check = true) (t : XSt) (z : t.r 2 = 0) :
    ∃ u, Trace m user (m.loc 2) t u 3 ([],[]) ∧ u.r 0 = 0 := by
  have jump : next (.jz 7) 3 (exec1 (.test 2) t) = some 10 := by simp [next,exec1,z]
  refine ⟨_,before (p := 2) (q := 3) (i := .test 2) ok rfl (by simp [UserLd]) rfl
    (before ok rfl (by simp [UserLd]) jump (finish ok _)),?_⟩
  simp [exec1,z]

private theorem test_more (ok : m.check = true) (t : XSt) (nz : t.r 2 ≠ 0)
    (tail : Trace m user (m.loc 4) (exec1 (.test 2) t) u c log) :
    Trace m user (m.loc 2) t u (c+2) log := by
  have jump : next (.jz 7) 3 (exec1 (.test 2) t) = some 4 := by simp [next,exec1,nz]
  exact before (p := 2) (q := 3) (i := .test 2) ok rfl (by simp [UserLd]) rfl
    (before ok rfl (by simp [UserLd]) jump tail)

private theorem failed (ok : m.check = true) (low : t.r 6 < X86.KBASE)
    (miss : user (t.r 6) = none) :
    Trace m user (m.loc 4) t (t.set 0 (t.r 2)) 1 ([t.r 6],[]) := by
  have read : m.fetch (m.loc 4) = some (.ld 0 6,3) := (decode (k := 4) (i := .ld 0 6) ok rfl).1
  exact .step (n := 0) read (by simp [tick,read,low,miss,recovery ok]) (finish ok _)

private def advanceWord (t : XSt) (value : Nat) : XSt :=
  let load := (exec1 (.test 2) t).set 0 value
  let store := load.setM (t.r 7-X86.KBASE) value
  exec1 (.subR 2 9) (exec1 (.lea 7 7 8) (exec1 (.lea 6 6 8) store))

private theorem successful (ok : m.check = true) (low : t.r 6 < X86.KBASE)
    (high : X86.KBASE ≤ t.r 7) (hc : t.m.cpl ≠ 3) (nz : t.r 2 ≠ 0)
    (hit : user (t.r 6) = some value)
    (tail : Trace m user (m.loc 2) (advanceWord t value) u c log) :
    Trace m user (m.loc 2) t u (c+8) (t.r 6 :: log.1, t.r 7 :: log.2) := by
  let start := exec1 (.test 2) t
  let loaded := start.set 0 value
  have store : exec1 (.st 7 0) loaded = loaded.setM (t.r 7-X86.KBASE) value := by
    rw [exec1,x86_st (by simpa [loaded,start,exec1] using high) (by simpa [loaded,start,exec1] using hc)]
    simp [loaded,start,exec1]
  have afterStore := before (p := 6) (q := 7) (i := .lea 6 6 8) (t := loaded.setM (t.r 7-X86.KBASE) value)
    ok rfl (by simp [UserLd]) rfl <|
    before (q := 8) (i := .lea 7 7 8) ok rfl (by simp [UserLd]) rfl <|
    before (q := 9) (i := .subR 2 9) ok rfl (by simp [UserLd]) rfl <|
    before (q := 2) (i := .jmp (-7)) ok rfl (by simp [UserLd]) rfl tail
  rw [← store] at afterStore
  have toStore := before (p := 5) (q := 6) (t := loaded) (i := .st 7 0) ok rfl
    (by simp [UserLd]) rfl afterStore
  have read : m.fetch (m.loc 4) = some (.ld 0 6,3) := (decode (k := 4) (i := .ld 0 6) ok rfl).1
  have a : m.loc 4 + 3 = m.loc 5 := after (k := 4) (i := .ld 0 6) m rfl
  have issueLoad : tick m user (m.loc 4) start = some (m.loc 5,loaded,1) := by
    simp [tick,read,start,low,hit,a,loaded,exec1]
  exact test_more ok _ nz (.step read issueLoad toStore)

theorem First.more {s j : Nat} (here : user s ≠ none) (tail : First user (s+8) n j) :
    First user s (n+1) (j+1) := by
  refine ⟨Nat.succ_le_succ tail.bound,?_,?_⟩
  · rintro (_ | a) ha
    · simpa using here
    · rw [show s+8*(a+1) = s+8+8*a by omega]; exact tail.present a (by omega)
  · intro lt
    rw [show s+8*(j+1) = s+8+8*j by omega]; exact tail.missing (by omega)

private theorem advanceWord_regs {s d value : Nat} (hdw : d+8*(n+1) < W64)
    (h6 : t.r 6 = s) (h7 : t.r 7 = d) (h2 : t.r 2 = n+1) (h8 : t.r 8 = 8)
    (h9 : t.r 9 = 1) (hc : t.m.cpl ≠ 3) :
    let next := advanceWord t value
    next.r 6 = s+8 ∧ next.r 7 = d+8 ∧ next.r 2 = n ∧ next.r 8 = 8 ∧
      next.r 9 = 1 ∧ next.m.cpl ≠ 3 := by
  simp [advanceWord,exec1,x86_add,h6,h7,h2,h8,h9,hc]
  exact wr_nat (by unfold W64 at hdw; omega)

private theorem probes_more (s n j : Nat) :
    probes s (n+1) (j+1) = s :: probes (s+8) n j := by
  by_cases early : j < n <;> simp [probes,early,List.range'_succ]

private theorem loopTrace (ok : m.check = true) (user : Nat → Option Nat) (s d n : Nat)
    (hd : X86.KBASE ≤ d) (hdw : d + 8*n < W64) (hs : s + 8*n ≤ X86.KBASE)
    (t : XSt) (h6 : t.r 6 = s) (h7 : t.r 7 = d) (h2 : t.r 2 = n) (h8 : t.r 8 = 8)
    (h9 : t.r 9 = 1) (hc : t.m.cpl ≠ 3) :
    ∃ u j, First user s n j ∧ u.r 0 = n-j ∧
      Trace m user (m.loc 2) t u (8*j+3) (probes s n j, List.range' d j 8) := by
  induction n generalizing t s d with
  | zero =>
    obtain ⟨u,done,ax⟩ := test_done (user := user) ok t h2
    exact ⟨u,0,⟨by decide,by simp,by simp⟩,ax,done⟩
  | succ n ih =>
    have low : t.r 6 < X86.KBASE := by omega
    have nz : t.r 2 ≠ 0 := by omega
    cases found : user s with
    | none =>
      have miss := failed (t := exec1 (.test 2) t) (user := user) ok low (by simpa [exec1,h6] using found)
      refine ⟨(exec1 (.test 2) t).set 0 (t.r 2),0,⟨Nat.zero_le _,by simp,by simp [found]⟩,?_,?_⟩
      · simp [exec1,h2]
      · simpa [probes,h6,exec1] using test_more ok t nz miss
    | some value =>
      obtain ⟨src,dst,sub,stride,decr,priv⟩ := advanceWord_regs (value := value) hdw h6 h7 h2 h8 h9 hc
      obtain ⟨u,j,first,ax,rest⟩ := ih (s+8) (d+8) (by omega) (by omega) (by omega)
        (advanceWord t value) src dst sub stride decr priv
      refine ⟨u,j+1,First.more (by simp [found]) first,by simpa using ax,?_⟩
      have act := successful ok low (by omega) hc nz (by rw [h6]; exact found) rest
      rw [h6,h7] at act
      rw [probes_more, List.range'_succ, show 8*(j+1)+3 = 8*j+3+8 by omega]
      exact act

/-- Exactly two setup instructions, eight per completed transfer and three
for the final TEST/JZ and result move. The missing read, if any, is in
`probes` even though it does not increment the retirement count. -/
theorem exact_trace (ok : m.check = true) (user : Nat → Option Nat) (t : XSt) (s d n : Nat)
    (hd : X86.KBASE ≤ d) (hdw : d + 8*n < W64) (hs : s + 8*n ≤ X86.KBASE)
    (h6 : t.r 6 = s) (h7 : t.r 7 = d) (h2 : t.r 2 = n) (hc : t.m.cpl ≠ 3) :
    ∃ u j, First user s n j ∧ u.r 0 = n-j ∧
      Trace m user m.base t u (8*j+5) (probes s n j, List.range' d j 8) := by
  let start := (t.set 8 8).set 9 1
  obtain ⟨u,j,first,ax,rest⟩ := loopTrace ok user s d n hd hdw hs start
    (by simp [start,h6]) (by simp [start,h7]) (by simp [start,h2])
    (by simp [start]) (by simp [start]) (by simpa [start] using hc)
  have tr := before (p := 0) (q := 1) (i := .movI 8 8) (t := t) ok rfl (by simp [UserLd]) rfl <|
    before (q := 2) (i := .movI 9 1) ok rfl (by simp [UserLd]) rfl rest
  rw [show m.loc 0 = (m.base : Int) by simp [Image.loc,bpos]] at tr
  exact ⟨u,j,first,ax,tr⟩

/-- No stuck prefix or alternative terminal verdict can be hidden in the
existential postcondition. This includes stopping right before a fault. -/
theorem complete (ok : m.check = true) (user : Nat → Option Nat) (t : XSt) (s d n : Nat)
    (hd : X86.KBASE ≤ d) (hdw : d + 8*n < W64) (hs : s + 8*n ≤ X86.KBASE)
    (h6 : t.r 6 = s) (h7 : t.r 7 = d) (h2 : t.r 2 = n) (hc : t.m.cpl ≠ 3) :
    ∃ u j, First user s n j ∧ u.r 0 = n-j ∧
      Trace m user m.base t u (8*j+5) (probes s n j, List.range' d j 8) ∧
      (∀ a < j, user (s + 8*a) = some (u.m.mem (d-X86.KBASE + 8*a))) ∧
      (∀ a, (∀ b < j, a ≠ d-X86.KBASE + 8*b) → u.m.mem a = t.m.mem a) ∧
      (∀ r ∈ [3, RSP, 5, 12, 13, 14, 15], u.r r = t.r r) ∧ u.df = t.df ∧
      (∀ pc v c, Run m user m.base t pc v c →
        ∃ r, Run m user pc v (m.base+0x36) u r ∧ 8*j+5 = c+r) := by
  obtain ⟨u,j,first,ax,tr⟩ := exact_trace ok user t s d n hd hdw hs h6 h7 h2 hc
  obtain ⟨endPC,run,ret⟩ := tr.run
  obtain ⟨v,c,a,steps,last,result,le,post⟩ := contract ok user t s d n hd hdw hs h6 h7 h2 hc
  have done : tick m user (m.base+0x36) v = none := by simp [tick,last,advance]
  obtain ⟨_,rfl,rfl⟩ := steps.unique run done (by simp [tick,ret,advance])
  have eq : a = j := by have := first.bound; omega
  subst a
  exact ⟨_,_,first,ax,tr,post.1,post.2.2.1,post.2.2.2.1,post.2.2.2.2,
    fun _ _ _ part => part.extend steps done⟩

end FormLang.Backend.X64.UserLink
