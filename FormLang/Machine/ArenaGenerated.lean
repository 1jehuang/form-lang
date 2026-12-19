import FormLang.Machine.Arena
import FormLang.Machine.ObjectGenerated

namespace FormLang.Machine.ArenaGenerated
open Obj ObjectLayout Isa Backend ObjectSpelling

theorem header : Good RegStart.runtimeLead := by
  have pushOK {r : Nat} (h : r < 16) : Encoded (.push r) :=
    regular (i := .push r) (d := 0) h rfl
  intro i hi
  simp [RegStart.runtimeLead, saved] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact pushOK (by decide)
          | exact regular (i := .movR 15 2) (d := 0) (by unfold X64.XOk; decide) rfl

def available : Mode → Bool
  | .spill => false
  | .regs h => !used h 2 && (List.range 27).all fun i => !(used h i) || h i != 2

def supported (C : List Instr) (o : Result) : Bool :=
  let m := ObjectMap.runtime C o.regs
  available m && ObjectMap.good m && legal m o && C.all (usedBy m)

def code (C : List Instr) (o : Result) : Bytes :=
  let m := ObjectMap.runtime C o.regs
  text m C RegStart.runtimeLead o

def emit (C : List Instr) (name : String) (o : Result) : Option ByteArray :=
  if name.toUTF8.size ≤ 255 ∧ supported C o = true ∧ branches C.length 0 C = true then
    let b := code C o
    if b.size ≤ 1500000 then some (X64.elfObj name ⟨b⟩) else none
  else none

def compile (rows : ByteArray) (name : String) (o : Result) : Option ByteArray := do
  let C ← Wire.decode rows.data
  emit C name o

variable {C : List Instr} {name : String} {o : Result}
  {rows file : ByteArray}

/-- No validation hypothesis: the only bounds on the writer are source
operands, the ABI and branch range, symbol length, and output capacity. -/
theorem writes (s : supported C o = true) (e : branches C.length 0 C = true)
    (n : name.toUTF8.size ≤ 255) (z : (code C o).size ≤ 1500000) :
    emit C name o = some (X64.elfObj name ⟨code C o⟩) ∧
    Arena.accept (X64.elfObj name ⟨code C o⟩) name C o = true := by
  constructor
  · simp only [emit,ite_eq_left (And.intro n (And.intro s e)),ite_eq_left z]
  · simp only [supported,Bool.and_eq_true,List.all_eq_true] at s
    obtain ⟨⟨⟨a,g⟩,r⟩,u⟩ := s
    obtain ⟨pos,first,all,last⟩ := ObjectImage.recover header r u e z
    rw [Arena.accept,ObjectContainer.emitted n z]
    unfold code
    cases m : ObjectMap.runtime C o.regs with
    | spill => rw [m] at a; contradiction
    | regs h =>
      rw [m] at a g r pos first all last
      simp only [pos,Bool.and_eq_true,validWith]
      exact ⟨a,⟨⟨⟨⟨g,r⟩,beq_iff_eq.mpr first⟩,all⟩,last⟩⟩

theorem accepted (ok : emit C name o = some file) : Arena.accept file name C o = true := by
  unfold emit at ok
  split at ok <;> try contradiction
  rename_i a
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i z
  cases ok
  exact (writes a.2.1 a.2.2 a.1 z).2

theorem checked (ok : compile rows name o = some file) :
    ∃ C, Wire.decode rows.data = some C ∧ Arena.accept file name C o = true := by
  obtain ⟨C,d,w⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨C,d,accepted w⟩

theorem sysv (ok : compile rows name o = some file) :
    ∃ C, Wire.decode rows.data = some C ∧ Wire.encode C = rows.data ∧
    let m := ObjectMap.runtime C o.regs
    ∃ b : Bytes, file = Backend.X64.elfObj name ⟨b⟩ ∧
      b = file.data.extract 64 (64+b.size) ∧
      ∀ caller : HW, let c : Call := ⟨caller,caller.r 2⟩
        (∀ {z k}, Path C m c 0 (inputs m c) C.length z k →
          ∃ r, Exit b 0 c.caller (RegStart.runtimeLead.length + k + (epilogue m o).length) r ∧
            Returned c m o z r) ∧
        (Defined C m c 0 (inputs m c) → ∀ {r n}, Exit b 0 c.caller n r →
          ∃ z k, Path C m c 0 (inputs m c) C.length z k ∧
            n = RegStart.runtimeLead.length + k + (epilogue m o).length ∧ Returned c m o z r) := by
  obtain ⟨C,d,a⟩ := checked ok
  exact ⟨C,d,(Wire.decode_iff.mp d).2,Arena.sysv a⟩

end FormLang.Machine.ArenaGenerated
