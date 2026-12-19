import FormLang.Machine.ObjectAllocated
import FormLang.Machine.ObjectContainer
import FormLang.Machine.ObjectImage
import FormLang.Machine.Target

/-! Constructive correctness of the scalar SysV object backend. This is a
writer, not the independent translation validator: it reads no machine
instructions. The theorem covers the whole ELF including the symbol, not
just an oracle list of micro-operations. -/
namespace FormLang.Machine.ObjectGenerated
open Obj ObjectLayout ObjectAllocated Isa Backend

def code (C : List Instr) (gp : UInt64) (o : Result) : Bytes :=
  let m := ObjectMap.assign C o.regs
  text m C (lead m gp) o

def emit (C : List Instr) (name : String) (gp : UInt64) (o : Result) : Option ByteArray :=
  if name.toUTF8.size ≤ 255 ∧ supported C o = true ∧ branches C.length 0 C = true then
    let b := code C gp o
    if b.size ≤ 1500000 then some (X64.elfObj name ⟨b⟩) else none
  else none

def compile (rows : ByteArray) (name : String) (gp : UInt64) (o : Result) : Option ByteArray := do
  let C ← Wire.decode rows.data
  emit C name gp o

variable {C : List Instr} {name : String} {gp : UInt64} {o : Result}
  {rows file : ByteArray}

/-- No validation hypothesis: the only bounds on the writer are source
operands, the ABI and branch range, symbol length, and output capacity. -/
theorem writes (s : supported C o = true) (e : branches C.length 0 C = true)
    (n : name.toUTF8.size ≤ 255) (z : (code C gp o).size ≤ 1500000) :
    emit C name gp o = some (X64.elfObj name ⟨code C gp o⟩) ∧
    accept (X64.elfObj name ⟨code C gp o⟩) name C gp o = true := by
  constructor
  · simp only [emit,ite_eq_left (And.intro n (And.intro s e)),ite_eq_left z]
  · let m := ObjectMap.assign C o.regs
    obtain ⟨g,r,u⟩ := correct s
    obtain ⟨pos,first,all,last⟩ := ObjectImage.recover (ObjectPreamble.header m gp) r u e z
    rw [accept,ObjectContainer.emitted n z]
    change (match positionsWith (code C gp o) C m (lead m gp) with
      | none => false
      | some l => valid (code C gp o) C gp m o l) = true
    unfold code
    rw [pos]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨g,r⟩,beq_iff_eq.mpr first⟩,all⟩,last⟩

theorem accepted (ok : emit C name gp o = some file) : accept file name C gp o = true := by
  unfold emit at ok
  split at ok <;> try contradiction
  rename_i a
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i z
  cases ok
  exact (writes a.2.1 a.2.2 a.1 z).2

theorem checked (ok : compile rows name gp o = some file) :
    ∃ C, Wire.decode rows.data = some C ∧ Target.check rows file (.sysv name gp o) = some C := by
  unfold compile at ok
  obtain ⟨C,d,w⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨C,d,by simp [Target.check, Target.verify, d, accepted w]⟩

/-- Both directions for a generated object and an arbitrary initial caller.
The source memory separation discipline is still needed, including on the
reverse direction. n counts fetched instructions before the final RET. -/
theorem sysv {c : Call} (ok : compile rows name c.gp o = some file) :
    ∃ C, Wire.decode rows.data = some C ∧ Wire.encode C = rows.data ∧
    let m := ObjectMap.assign C o.regs
    ∃ b : Bytes, file = X64.elfObj name ⟨b⟩ ∧ b = file.data.extract 64 (64+b.size) ∧
      (∀ {z k}, Path C m c 0 (inputs m c) C.length z k →
        ∃ r, Exit b 0 c.caller ((lead m c.gp).length + k + (epilogue m o).length) r ∧
          Returned c m o z r) ∧
      (Defined C m c 0 (inputs m c) → ∀ {r n}, Exit b 0 c.caller n r →
        ∃ z k, Path C m c 0 (inputs m c) C.length z k ∧
          n = (lead m c.gp).length + k + (epilogue m o).length ∧ Returned c m o z r) := by
  obtain ⟨C,d,a⟩ := checked ok
  exact ⟨C,d,(Wire.decode_iff.mp d).2,Target.sysv a⟩

end FormLang.Machine.ObjectGenerated
