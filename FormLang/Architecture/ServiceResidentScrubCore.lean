import FormLang.Architecture.ServiceResidentScrubRun
import FormLang.Architecture.ServiceResidentScrubErase

/-! Shared boundaries of the straight-line and repeated instructions, after
CLI and CLD. The three scalar MOVs precede all REP stores. -/
namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

def core (pc : Nat) (r : Regs) (ws ps : List Nat) : S :=
  ⟨pc,r,true,false,false,ws,ps,none⟩

def stage (r : Regs) (v : Nat) : Regs := put (put r 3 v) 0 0

def scalar : List Nat := [0x1010c4,0x101130,0x101128]

def codeFor (clean : Bool) : Nat := if clean then 0x10 else 0x11

def entry (clean : Bool) : Nat := if clean then 0x100633 else 0x100629

def spanRev (a n : Nat) (rev : List Nat) := (Span.mk a n).visits.reverse ++ rev

theorem indexed_eq (r : Regs) (a n c d : Nat) :
    indexed (indexed r a n) c d = indexed r c d := by
  funext q
  by_cases h : q = 1 <;> by_cases g : q = 7 <;> simp [indexed,put,h,g]

theorem indexed_zero (r : Regs) (a n : Nat) : indexed r a n 0 = r 0 := rfl

theorem indexed_status (r : Regs) (a n : Nat) : indexed r a n 3 = r 3 := rfl

theorem span_succ (a n : Nat) (rev : List Nat) :
    spanRev a (n+1) rev = spanRev (a+8) n (a :: rev) := by
  simp only [spanRev,visits_succ,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]

#print axioms indexed_eq
#print axioms span_succ
end FormLang.Architecture.ServiceResidentWipe.Scrub
