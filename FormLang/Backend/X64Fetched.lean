import FormLang.Backend.X64Enc
import FormLang.Backend.X64Abi

namespace FormLang.Backend.X64.Fetched
open Isa

/-- Decode at a text-relative byte PC. The exact consumed slice suffices. -/
structure Fetch (B : List UInt8) (p : Nat) (i : XInstr) (n : Nat) : Prop where
  positive : 0 < n
  bounded : p + n ≤ B.length
  decoded : dec ((B.map UInt8.toNat).drop p) = some (i,n)
  localDecode : ∀ tail, dec (((B.drop p).take n).map UInt8.toNat ++ tail) = some (i,n)

def advance (e : Int) (t : XSt) : XInstr → Option Int
  | .ret => none
  | .jz d => some (if t.zf then e + d else e)
  | .jmp d => some (e + d)
  | _ => some e

inductive Steps (B : List UInt8) : Nat → XSt → Nat → XSt → Nat → Prop where
  | refl {p t} : Steps B p t p t 0
  | step {p t i w} {q : Nat} {r u n} : Fetch B p i w → advance (↑p + ↑w) t i = some ↑q →
      Steps B q (exec1 i t) r u n → Steps B p t r u (n+1)

/-- RET exits to an absolute caller address. -/
inductive Returns (B : List UInt8) : Nat → XSt → UInt64 → XSt → Nat → Prop where
  | ret {p t q u n w} : Steps B p t q u n → Fetch B q .ret w →
      Returns B p t (UInt64.ofNat (u.m.mem (u.r RSP - X86.KBASE))) (exec1 .ret u) (n+1)

variable {P : List XInstr} {B : List UInt8} {p q : Int} {i : XInstr} {t u : XSt} {n : Nat}

def offset (P : List XInstr) (p : Int) := bpos P p.toNat

theorem instruction (hB : encFrom P 0 P = .ok B) (ok : ∀ x ∈ P, XOk x)
    (f : fetchX P p = some i) :
    Fetch B (offset P p) (withRel (relAt P p.toNat i) i) (blen i) := by
  unfold fetchX at f
  split at f <;> try contradiction
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp f
  have d := ((encodeAll_dec hB ok).2 p.toNat lt).1
  obtain ⟨_,bs,post,s,e⟩ := (encFrom_spec P P 0 B hB).2 p.toNat lt
  simp only [Nat.zero_add,eq] at e d
  have a := enc_dec (ok _ (List.mem_of_getElem? f)) e
  have pos : 0 < bs.length := by
    cases bs with
    | nil => have bad := a []; contradiction
    | cons => simp
  change B.drop (offset P p) = bs ++ post at s
  have len := congrArg List.length s
  rw [List.length_drop,List.length_append] at len
  refine ⟨by rw [enc_len e]; exact pos,by rw [enc_len e]; omega,d,?_⟩
  rw [s,enc_len e,List.take_left]
  exact a

theorem successor (hB : encFrom P 0 P = .ok B) (f : fetchX P p = some i)
    (a : next i p t = some q) :
    advance (↑(offset P p) + ↑(blen i)) t (withRel (relAt P p.toNat i) i) =
      some ↑(offset P q) := by
  unfold fetchX at f
  split at f <;> try contradiction
  rename_i hp
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp f
  have hb := ((encFrom_spec P P 0 B hB).2 p.toNat lt).1
  simp only [Nat.zero_add,eq] at hb
  have sz : bpos P (p.toNat+1) = bpos P p.toNat + blen i := by simp [bpos,List.take_add_one,f]
  have fall : (offset P p : Int) + blen i = offset P (p+1) := by
    unfold offset
    rw [show (p+1).toNat = p.toNat+1 by omega,sz,Int.natCast_add]
  have branch (o : Int) (br : i = .jz o ∨ i = .jmp o) :
      (offset P p : Int) + blen i + relAt P p.toNat i = offset P (p+o) := by
    have z := (relAt_target br hb).2.2
    rw [Int.toNat_of_nonneg hp,sz,Int.natCast_add] at z
    exact z
  cases i <;> simp only [next,Option.some.injEq,reduceCtorEq] at a
  case jmp => subst q; exact congrArg some (branch _ (Or.inr rfl))
  case jz =>
    subst q
    simp only [withRel,advance,Option.some.injEq]
    split
    · exact branch _ (Or.inl rfl)
    · exact fall
  all_goals subst q; exact congrArg some fall

theorem simulate (hB : encFrom P 0 P = .ok B) (ok : ∀ x ∈ P, XOk x)
    (h : XSteps P p t q u n) : Steps B (offset P p) t (offset P q) u n := by
  induction h with
  | refl => exact .refl
  | @step pc x j _ _ _ _ f a _ ih =>
    refine .step (instruction hB ok f) (successor hB f a) ?_
    rw [show exec1 (withRel (relAt P pc.toNat j) j) x = exec1 j x by cases j <;> rfl]
    exact ih

theorem simulate_ret (hB : encFrom P 0 P = .ok B) (ok : ∀ x ∈ P, XOk x)
    (h : XSteps P p t q u n) (f : fetchX P q = some .ret) :
    Returns B (offset P p) t (UInt64.ofNat (u.m.mem (u.r RSP - X86.KBASE)))
      (exec1 .ret u) (n+1) :=
  .ret (simulate hB ok h) (instruction hB ok f)

/-- The immutable text packaged by `object`, not an ELF loader or MMU model. -/
theorem object_sysv {sym : String} {C : List Instr} {base : Nat} {o : ByteArray}
    (ho : object sym C base = .ok o) {t0 : XSt} (hsp : X86.KBASE + 48 ≤ t0.r RSP)
    (hcpl : t0.m.cpl ≠ 3)
    {s s' : MSt} {c : Cost Res} {n : Nat} (h : SRun C (wEnv base t0) 0 s C.length s' c n)
    (hreg : ∀ r q, homeO r = some q → t0.r q = s.regs r)
    (hword : ∀ r q, homeO r = some q → s.regs r < W)
    (hmem : ∀ a, Win (wEnv base t0) a → t0.m.mem (base + 8 * a - X86.KBASE) = s.mem a)
    (hmword : ∀ a, Win (wEnv base t0) a → s.mem a < W)
    (rip0 : UInt64) (he : Hardware.SysVLeaf.entry (proj t0 rip0)) :
    let ra := UInt64.ofNat (t0.m.mem (t0.r RSP - X86.KBASE))
    ∃ (text : List UInt8) (out : XSt), o = elfObj sym ⟨text.toArray⟩ ∧
      Returns text 0 t0 ra out (7 + n + 6 + 1) ∧
      Hardware.SysVLeaf.returned (proj t0 rip0) (proj out ra) ra ∧
      ∀ a, Win (wEnv base t0) a → out.m.mem (base + 8 * a - X86.KBASE) = s'.mem a := by
  intro ra
  obtain ⟨P,text,hP,hB,e⟩ := object_text ho
  obtain ⟨x,r,f,hr,abi,mem⟩ := wrapper_sysv hP hsp hcpl h hreg hword hmem hmword rip0 he
  have run := simulate_ret hB (fnCode_xok hP) r f
  rw [hr] at run
  exact ⟨text,exec1 .ret x,e,run,abi,mem⟩

end FormLang.Backend.X64.Fetched
