import FormLang.Architecture.BootSerialReturn

/-! Chronology of an actual UART log. Each completed byte includes every
status read, the first THRE hit, then exactly one byte-sized THR write. -/
namespace FormLang.Architecture.ServicePortLog
open Backend.X64 BootSerialReturn

/-- The transmitted bytes in chronological order, omitting status reads. -/
def writes (log : List Event) : Receipt.Bytes := log.filterMap fun e => match e with
  | .wr 0x3f8 v => some (UInt8.ofNat v)
  | _ => none

/-- One byte consumes exactly the busy prefix and the first THRE sample.
No bound or readiness is assumed for the rest of the stream. -/
def First (lsr : Nat → Nat) (n j : Nat) :=
  ∃ k, j = n+k+1 ∧ thre (lsr (n+k)) ∧ ∀ i < k, ¬ thre (lsr (n+i))

end FormLang.Architecture.ServicePortLog

namespace FormLang.Architecture.ServicePlatformPortOrder
open BootSerialReturn
open ServicePortLog (First)

def group (k v : Nat) : List Event := List.replicate k (.rd 0x3fd) ++ [.wr 0x3f8 v]

inductive Ordered (lsr : Nat → Nat) : Nat → List Event → Prop where
  | empty : Ordered lsr 0 []
  | next {n j v es} (prior : Ordered lsr n es) (first : First lsr n j) (small : v < 256) :
      Ordered lsr j (es ++ group (j-n) v)

variable {lsr : Nat → Nat} {s t : S}

theorem advance {v} (h : Ordered lsr s.reads s.log) (read : First lsr s.reads t.reads)
    (small : v < 256)
    (out : t.log = s.log ++ List.replicate (t.reads - s.reads) (.rd 0x3fd) ++ [.wr 0x3f8 v]) :
    Ordered lsr t.reads t.log := by
  rw [out, List.append_assoc]
  exact .next h read small

#print axioms advance
end FormLang.Architecture.ServicePlatformPortOrder
