import FormLang.Architecture.ServiceResidentScrubBefore
import FormLang.Architecture.ServiceResidentScrubClassify
import FormLang.Architecture.ServiceResidentScrubFault

/-! The linked JNE in each range reaches the common status override.
A missing operand cannot execute that branch, or issue an earlier OUT. -/
namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

variable {rd : Reader} {code : Source} {s t : S} {r : Regs} {ws ps : List Nat}
  {pc a n d i k : Nat} {b : ByteArray}

/-- A nonzero qword issues the dedicated error status after clearing the
registers. A missing qword leaves the scanner without an output at any fuel. -/
def Denied (code : Source) (rd : Reader) (s : S) (ws : List Nat) (answer : Option Nat)
    (cut probes : Nat) : Prop :=
  match answer with
  | none => (∃ t, run code rd cut s = some t ∧ t.out = none ∧ t.stores = ws ∧
      t.probes.length = probes ∧ step code rd t = none) ∧
      (∀ j u, run code rd j s = some u → j ≤ cut ∧ u.out = none)
  | some _ => ∃ t, run code rd (cut+20) s = some t ∧ t.pc = 0x11e0b0 ∧
      t.out = some (0xf4,0x12) ∧ t.stores = ws ∧ t.probes.length = probes+1 ∧
      t.zf = true ∧ t.df = false ∧ t.ie = false ∧
      ∀ q, q < 16 → t.r q = if q = 0 then 0x12 else if q = 4 then 0x11b020 else 0

theorem span_length (a i : Nat) (ps : List Nat) :
    (spanRev a i ps).length = ps.length + i := by
  simp only [spanRev,List.length_append,List.length_reverse,Span.visits,List.length_map,
    List.length_range,Nat.add_comm]

def extra (answer : Option Nat) : Nat := if answer.isSome then 20 else 0

def seen (answer : Option Nat) : Nat := if answer.isSome then 1 else 0

def Last (code : Source) (rd : Reader) (t : S) (ans : Option Nat) : Prop :=
  match ans with
  | none => t.out = none ∧ step code rd t = none
  | some v => t.pc = 0x11e0b0 ∧ t.out = some (0xf4,v) ∧
      t.zf = true ∧ t.df = false ∧ t.ie = false ∧
      ∀ q, q < 16 → t.r q = if q = 0 then v else if q = 4 then 0x11b020 else 0

theorem refused_path (h : check b) (valid : Intact code ws)
    (prior : Path rd s (core pc r ws ps) k) (zero : r 0 = 0)
    (dst : ∀ {m}, Text m → fetch m pc = some (.mov 7 a,5))
    (count : ∀ {m}, Text m → fetch m (pc+5) = some (.mov 1 n,5))
    (site : ∀ {m}, Text m → fetch m (pc+10) = some (.scas,3))
    (branch : ∀ {m}, Text m → fetch m (pc+13) = some (.jne d,2))
    (jump : pc+15+d = 0x11e07e) (safe : a+8*n < 2^64) (bad : Miss rd ws ⟨a,n⟩ i) :
    let ans := rd ws (a+8*i)
    ∃ t, Path rd s t (k+2+i+extra ans) ∧ t.stores = ws ∧
      t.probes = spanRev a (i+seen ans) ps ∧ Last code rd t (ans.map fun _ => 0x12) := by
  have init := prior.trans (setup rd r ws ps dst count)
  obtain ⟨pre,stuck,fail⟩ := bad_scan (ps := ps) site zero bad.1 safe bad.2.1 bad.2.2
  cases read : rd ws (a+8*i) with
  | none =>
    have p := init.trans pre
    refine ⟨_,p,rfl,rfl,rfl,?_⟩
    simp only [step,core,site (valid ws ⟨[],rfl⟩)]
    exact stuck read
  | some v =>
    let g := indexed r (a+8*(i+1)) (n-(i+1))
    let seen := spanRev a (i+1) ps
    have p := init.trans (fail v read)
    have next : Path rd {core (pc+13) g ws seen with zf := false}
        {core 0x11e07e g ws seen with zf := false} 1 := by
      rw [← jump]
      exact .step branch rfl (.refl _)
    have path := (p.trans next).trans (mismatch h rd g ws seen)
    refine ⟨_,path,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro q lt
    change finish b (put g 3 0x12) _ q = _
    rw [registers h _ _ q lt]
    rfl

theorem refused (h : check b) (valid : Intact code ws)
    (prior : Path rd s (core pc r ws ps) k) (zero : r 0 = 0)
    (dst : ∀ {m}, Text m → fetch m pc = some (.mov 7 a,5))
    (count : ∀ {m}, Text m → fetch m (pc+5) = some (.mov 1 n,5))
    (site : ∀ {m}, Text m → fetch m (pc+10) = some (.scas,3))
    (branch : ∀ {m}, Text m → fetch m (pc+13) = some (.jne d,2))
    (jump : pc+15+d = 0x11e07e) (safe : a+8*n < 2^64) (bad : Miss rd ws ⟨a,n⟩ i) :
    Denied code rd s ws (rd ws (a+8*i)) (k+2+i) (ps.length+i) := by
  have result := refused_path h valid prior zero dst count site branch jump safe bad
  cases read : rd ws (a+8*i) with
  | none =>
    rw [read] at result
    obtain ⟨t,p,stores,probes,silent,stop⟩ := result
    have exec := p.execute (stores.symm ▸ valid : Intact code t.stores)
    exact ⟨⟨t,exec,silent,stores,by rw [probes,span_length]; rfl,stop⟩,
      (blocked exec silent stop).1⟩
  | some v =>
    rw [read] at result
    obtain ⟨t,p,stores,probes,atEnd,out,flags⟩ := result
    exact ⟨t,p.execute (stores.symm ▸ valid : Intact code t.stores),atEnd,out,stores,by rw [probes,span_length]; rfl,flags⟩

#print axioms refused_path
#print axioms refused
end FormLang.Architecture.ServiceResidentWipe.Scrub
