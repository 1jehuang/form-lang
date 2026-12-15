import FormLang.Architecture.ServiceResidentScrubDecode
import FormLang.Architecture.ServiceResidentWipe

/-! Forward, stack-free terminal instructions through the first debug OUT.
One REP step accounts for one qword, not a hardware timing unit. Only ZF,
DF and IF are tracked. Stores and probes accumulate in reverse order.
The read interface takes the *current* zero-store history, not a forecast
of an eventual successful wipe. A missing read stops the projection. -/
namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

structure S where
  pc : Nat
  r : Regs
  zf : Bool
  df : Bool
  ie : Bool
  stores : List Nat
  probes : List Nat
  out : Option (Nat × Nat)

def start (pc : Nat) (r : Regs) (zf df ie : Bool) : S :=
  ⟨pc, r, zf, df, ie, [], [], none⟩

abbrev Reader := List Nat → Read

def ram (m : Bytes) (rev : List Nat) : Bytes := erase rev.reverse m

def live (m : Bytes) : Reader := fun rev => memory (ram m rev)

def put (r : Regs) (i v : Nat) : Regs := fun q => if q = i then v else r q

def indexed (r : Regs) (a n : Nat) : Regs := put (put r 7 a) 1 n

/-- The restricted forward form refuses a wrapping cursor. -/
def rep (rd : Reader) (test : Bool) (len : Nat) (s : S) : Option S := do
  if s.r 1 = 0 then return {s with pc := s.pc + len}
  guard (s.df = false ∧ s.r 0 = 0 ∧ s.r 7 + 8 < 2^64 ∧ s.r 1 < 2^64)
  let a := s.r 7
  let n := s.r 1 - 1
  let r := indexed s.r (a+8) n
  if test then
    let v ← rd s.stores a
    return {s with pc := if n = 0 ∨ v ≠ 0 then s.pc+len else s.pc,
                   r, zf := v == 0, probes := a :: s.probes}
  else
    return {s with pc := if n = 0 then s.pc+len else s.pc,
                   r, stores := a :: s.stores}

def act (rd : Reader) (op : Op) (len : Nat) (s : S) : Option S :=
  if s.out.isSome then none else
  let t := {s with pc := s.pc + len}
  match op with
  | .cmp i => some {t with zf := s.r 0 % 2^32 == i}
  | .jne d => some {t with pc := if s.zf then t.pc else t.pc + d}
  | .jmp d => some {t with pc := t.pc + d}
  | .mov q v => some {t with r := put s.r q v}
  | .cli => some {t with ie := false}
  | .cld => some {t with df := false}
  | .zero q => some {t with r := put s.r q 0, zf := true}
  | .store a => some {t with stores := a :: s.stores}
  | .stos => rep rd false len s
  | .scas => rep rd true len s
  | .copy => some {t with r := put s.r 0 (s.r 3 % 2^32)}
  | .out p => some {t with out := some (p, s.r 0 % 2^32)}
  | .hlt => none

theorem halted {s : S} (sent : s.out ≠ none) (rd : Reader) (op : Op) (len : Nat) :
    act rd op len s = none := by
  rw [act, ite_eq_left (Option.isSome_iff_ne_none.mpr sent)]

#print axioms halted
end FormLang.Architecture.ServiceResidentWipe.Scrub
