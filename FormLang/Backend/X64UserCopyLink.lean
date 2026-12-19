import FormLang.Backend.X64Enc
import FormLang.Backend.X64UserCopy

/-!
# After linking the user-copy leaf

Check the actual linked text and the two signed, field-relative offsets,
not the relocations or the ELF producer. Run on virtual byte PCs using
`dec`, including the backward JMP. The only read-fault transition consults
the installed table. Stop at the decoded RET, as in `uc_x64_contract`.
The loader, physical trap/return mechanism, direct map, immutable code,
private destination and frozen view of user words remain external.
-/
namespace FormLang.Backend.X64.UserLink

structure Image where
  base : Nat
  text : List UInt8
  table : Nat
  record : List UInt8

/-- A single read entry. The displacement of the second field is relative
    to its own address, four bytes after the beginning of the record. -/
def Image.fields (m : Image) : Option (Int × Int) := do
  guard (m.record.length == 12 && m.record.drop 8 == [0,0,0,0])
  let raw := m.record.map UInt8.toNat
  let src ← rel4 raw
  let dst ← rel4 (raw.drop 4)
  return ((m.table : Int) + src, (m.table : Int) + 4 + dst)

def Image.recover (m : Image) (atPC : Int) : Option Int := do
  let (src,dst) ← m.fields
  if atPC = src then some dst else none

def Image.fetch (m : Image) (p : Int) : Option (XInstr × Nat) :=
  if m.base ≤ p then dec ((m.text.map UInt8.toNat).drop (p-m.base).toNat) else none

/-- A position in the model used only for comparison, never by the CPU. -/
def Image.loc (m : Image) (k : Int) : Int := (m.base : Int) + bpos ucCode k.toNat

def Image.check (m : Image) : Bool :=
  m.base + m.text.length ≤ W64 && m.table + 12 ≤ W64 && m.table % 4 == 0 &&
  (m.table + 12 ≤ m.base || m.base + m.text.length ≤ m.table) &&
  m.fields == some (m.loc 4, m.loc 10) &&
  match encFrom ucCode 0 ucCode with
  | .ok code => m.text == code
  | .error _ => false

variable {m : Image} {k q : Int} {i : XInstr} {t : XSt}

theorem code (ok : m.check = true) : encFrom ucCode 0 ucCode = .ok m.text := by
  have same := ((Bool.and_eq_true _ _).mp ok).2
  split at same
  · rename_i bs h
    rw [h, eq_of_beq same]
  · contradiction

theorem recovery (ok : m.check = true) (p : Int) :
    m.recover p = if p = m.loc 4 then some (m.loc 10) else none := by
  have table := eq_of_beq ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1).2
  by_cases atLoad : p = m.loc 4
  · subst p; simp [Image.recover, table]
  · simp [Image.recover, table, atLoad]

private theorem wellFormed : ∀ i ∈ ucCode, XOk i := by
  simp [ucCode, XOk, W64]

private theorem index (h : fetchX ucCode k = some i) :
    0 ≤ k ∧ ∃ hk : k.toNat < ucCode.length, ucCode[k.toNat] = i := by
  unfold fetchX at h
  split at h
  · exact ⟨by assumption, List.getElem?_eq_some_iff.mp h⟩
  · contradiction

theorem decode (ok : m.check = true) (h : fetchX ucCode k = some i) :
    m.fetch (m.loc k) = some (withRel (relAt ucCode k.toNat i) i, blen i) ∧
    brOk ucCode k.toNat i = true := by
  obtain ⟨_,hk,rfl⟩ := index h
  have ge : (m.base : Int) ≤ m.loc k := by unfold Image.loc; omega
  have sub : (m.loc k - m.base).toNat = bpos ucCode k.toNat := by unfold Image.loc; omega
  rw [Image.fetch,ite_eq_left ge,sub]
  exact (encodeAll_dec (code ok) wellFormed).2 k.toNat hk

theorem after (m : Image) (h : fetchX ucCode k = some i) :
    m.loc k + blen i = m.loc (k+1) := by
  obtain ⟨ge,hk,rfl⟩ := index h
  have hs : (k+1).toNat = k.toNat+1 := by omega
  unfold Image.loc bpos
  rw [hs,List.take_succ_eq_append_getElem hk,List.map_append,List.sum_append,
    List.map_singleton,List.sum_singleton,Int.natCast_add,Int.add_assoc]

/-- Branch offsets in the bytes are relative to the end, not the start. -/
def advance (i : XInstr) (endPC : Int) (t : XSt) : Option Int :=
  match i with
  | .jmp d => some (endPC+d)
  | .jz d => some (if t.zf then endPC+d else endPC)
  | .ret => none
  | _ => some endPC

private theorem jump (m : Image) {o : Int} (h : fetchX ucCode k = some i)
    (br : i = .jmp o ∨ i = .jz o) (fits : brOk ucCode k.toNat i = true) :
    m.loc k + blen i + relAt ucCode k.toNat i = m.loc (k+o) := by
  have bound := (index h).1
  rw [after m h, Image.loc, Image.loc]
  have shift := (relAt_target br.symm fits).2.2
  rw [show (k+1).toNat = k.toNat+1 by omega, Int.add_assoc, shift, Int.toNat_of_nonneg bound]

private theorem pc_step (m : Image) (h : fetchX ucCode k = some i)
    (fits : brOk ucCode k.toNat i = true) (nxt : next i k t = some q) :
    advance (withRel (relAt ucCode k.toNat i) i) (m.loc k + blen i) t = some (m.loc q) := by
  cases i
  case ret => contradiction
  case jmp o =>
    cases nxt
    exact congrArg some (jump m h (Or.inl rfl) fits)
  case jz o =>
    cases nxt
    simp only [withRel,advance]
    split
    · exact congrArg some (jump m h (Or.inr rfl) fits)
    · exact congrArg some (after m h)
  all_goals cases nxt; exact congrArg some (after m h)

/-- Byte execution is deterministic through the first RET. A failed probe
uses the linked table but does not retire. -/
def tick (m : Image) (user : Nat → Option Nat) (p : Int) (t : XSt) :
    Option (Int × XSt × Nat) := do
  let (i,w) ← m.fetch p
  if let .ld rd ra := i then
    if t.r ra < X86.KBASE then
      match user (t.r ra) with
      | some v => return (p+w,t.set rd v,1)
      | none => return (← m.recover p,t,0)
  return (← advance i (p+w) t, exec1 i t, 1)

private theorem ordinary (read : m.fetch k = some (i,w)) (other : ¬UserLd i t)
    (nextPC : advance i (k+w) t = some q) :
    tick m user k t = some (q,exec1 i t,1) := by
  simp only [tick, read, Option.bind_eq_bind, Option.bind, pure]
  split
  · rename_i rd ra
    have notLow : ¬t.r ra < X86.KBASE := fun low => other ⟨rd,ra,rfl,low⟩
    simp [notLow, nextPC]
  · simp [nextPC]

inductive Run (m : Image) (user : Nat → Option Nat) : Int → XSt → Int → XSt → Nat → Prop where
  | stop {p t} : Run m user p t p t 0
  | step {p t q u r v n c} : tick m user p t = some (q,u,n) → Run m user q u r v c →
      Run m user p t r v (c+n)

private theorem same_effect (o : Int) (i : XInstr) (t : XSt) :
    exec1 (withRel o i) t = exec1 i t ∧ (UserLd (withRel o i) t ↔ UserLd i t) := by
  cases i <;> first | exact ⟨rfl, Iff.rfl⟩ | simp [withRel, exec1, UserLd]

variable {user : Nat → Option Nat} {u : XSt} {c : Nat}

theorem issue (ok : m.check = true) (fetch : fetchX ucCode k = some i)
    (other : ¬UserLd i t) (step : next i k t = some q) :
    tick m user (m.loc k) t = some (m.loc q,exec1 i t,1) := by
  obtain ⟨read,valid⟩ := decode ok fetch
  rw [← (same_effect (relAt ucCode k.toNat i) i t).1]
  exact ordinary read (mt (same_effect _ i t).2.mp other) (pc_step m fetch valid step)

theorem simulate (ok : m.check = true) (h : FSteps ucCode ucTable user k t q u c) :
    Run m user (m.loc k) t (m.loc q) u c := by
  induction h with
  | refl => exact .stop
  | step fetch other step _ ih => exact .step (issue ok fetch other step) ih
  | uld fetch low value _ ih =>
    have read := (decode ok fetch).1
    rw [← after m fetch] at ih
    exact .step (by simp [tick,read,withRel,low,value]) ih
  | @fault p _ _ _ l _ _ _ fetch low miss lookup _ ih =>
    have ge := (index fetch).1
    have atLoad : p = 4 ∧ l = 10 := by
      simp [ucTable,tblOf,Fixup.lookup] at lookup
      omega
    obtain ⟨rfl,rfl⟩ := atLoad
    have read := (decode ok fetch).1
    exact .step (n := 0) (by simp [tick,read,withRel,low,miss,recovery ok]) ih

/-- A checked link executes up to RET and returns the number of uncopied
words in RAX. Only the prefix copied before the first fault is updated. -/
theorem contract (ok : m.check = true) (user : Nat → Option Nat) (t : XSt) (s d n : Nat)
    (hd : X86.KBASE ≤ d) (hdw : d + 8 * n < W64) (hs : s + 8 * n ≤ X86.KBASE)
    (h6 : t.r 6 = s) (h7 : t.r 7 = d) (h2 : t.r 2 = n) (hc : t.m.cpl ≠ 3) :
    ∃ u c j, Run m user m.base t (m.base + 0x36) u c ∧
      m.fetch (m.base + 0x36) = some (.ret,1) ∧ u.r 0 = n - j ∧ j ≤ n ∧
      (∀ a < j, user (s + 8 * a) = some (u.m.mem (d - X86.KBASE + 8 * a))) ∧
      (j < n → user (s + 8 * j) = none) ∧
      (∀ p, (∀ a < j, p ≠ d - X86.KBASE + 8 * a) → u.m.mem p = t.m.mem p) ∧
      (∀ r ∈ [3, RSP, 5, 12, 13, 14, 15], u.r r = t.r r) ∧ u.df = t.df := by
  obtain ⟨u,c,j,steps,post⟩ := uc_x64_contract user t s d n hd hdw hs h6 h7 h2 hc
  have run := simulate ok steps
  have ret := (decode (k := 11) (i := .ret) ok rfl).1
  have entry : m.loc 0 = (m.base : Int) := by simp [Image.loc,bpos]
  have stop : m.loc 11 = (m.base : Int) + 0x36 := by rfl
  rw [entry,stop] at run
  rw [stop] at ret
  exact ⟨u,c,j,run,ret,post⟩

/-- A finite prefix never goes past, or away from, a completed run.
Induct on transitions, not on retirements: taking a fixup costs zero. -/
theorem Run.extend {p : Int} {v : XSt} {b : Nat} (part : Run m user k t p v b)
    (done : Run m user k t q u c) (last : tick m user q u = none) :
    ∃ r, Run m user p v q u r ∧ c = b + r := by
  induction part generalizing c with
  | stop => exact ⟨c,done,(Nat.zero_add c).symm⟩
  | step beginStep _ ih =>
    cases done with
    | stop => rw [last] at beginStep; contradiction
    | step nextStep rest =>
      rw [beginStep] at nextStep
      cases nextStep
      obtain ⟨r,path,charges⟩ := ih rest
      exact ⟨r,path,by omega⟩

theorem Run.unique {p : Int} {v : XSt} {b : Nat} (left : Run m user k t p v b)
    (right : Run m user k t q u c) (l : tick m user p v = none) (r : tick m user q u = none) :
    p = q ∧ v = u ∧ b = c := by
  obtain ⟨cost,rest,bill⟩ := left.extend right r
  cases rest with
  | stop => simp [bill]
  | step first _ => rw [l] at first; contradiction

end FormLang.Backend.X64.UserLink
