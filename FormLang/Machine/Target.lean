import FormLang.Machine.Wire
import FormLang.Machine.RVBack
import FormLang.Machine.Arena

/-! Translation validation at the binary interface. The scalar program is
read from the emitted four-word rows. A success names the *unique* program
encoded in those bytes. No parsed instruction, code map, register assignment
or decoded instruction stream need be supplied by a caller. -/
namespace FormLang.Machine.Target
open Isa

inductive Format where
  | rv64
  | sysv (symbol : String) (base : UInt64) (result : Obj.Result)
  | arena (symbol : String) (result : Obj.Result)

def verify (file : ByteArray) (C : List Instr) : Format → Bool
  | .rv64 => RVScalar.accept C file
  | .sysv sym gp out => Obj.accept file sym C gp out
  | .arena sym out => Arena.accept file sym C out

def check (rows file : ByteArray) (kind : Format) : Option (List Instr) := do
  let C ← Wire.decode rows.data
  if verify file C kind then some C else none

variable {rows file : ByteArray} {C : List Instr} {kind : Format}

theorem checked (h : check rows file kind = some C) :
    Wire.Fits (assemble C) ∧ Wire.encode C = rows.data ∧ rows.size = 32 * C.length ∧
    (∀ P, Wire.Fits (assemble P) → Wire.encode P = rows.data → P = C) ∧
    verify file C kind = true := by
  cases e : Wire.decode rows.data with
  | none => simp [check,e] at h
  | some P =>
    cases v : verify file P kind <;> simp [check,e,v] at h
    subst P
    obtain ⟨a,b⟩ := Wire.decode_iff.mp e
    exact ⟨a,b,Wire.decode_size e,fun _ d x => Wire.encode_injective d a (x.trans b.symm),v⟩

open Stage2 Backend.Rv64 Stage2.NativeBootstrap Stage2.NativePhysical Stage2.NativeFetch
open Stage2.NativeTrapRun Stage2.NativeDecode Stage2.NativeMapping

/-- From an actual reset image through the last payload instruction.
Initial target memory is a requirement on the chosen boot input and RAM;
device operations are not silently treated as ordinary loads or stores. -/
theorem rv64 {text m} (ok : check rows file .rv64 = some C)
    (small : ∀ x ∈ text, x < 2^64)
    (init : Corresponds (place file.data.toList m) (initialTarget text)) :
    (∀ {u n}, RVPhysical.Run C Resource.memoryEnd 0 (initialForm text) C.length u n →
      ∃ v b, Observes u v b ∧
        ∀ counter, RVScalar.Stops file text m counter (start C C.length) v b n) ∧
    (RVBack.Defined C 0 (initialForm text) → ∀ {counter q v b n},
      RVScalar.Stops file text m counter q v b n →
      q = (start C C.length : Int) ∧ ∃ u,
        RVPhysical.Run C Resource.memoryEnd 0 (initialForm text) C.length u n ∧ Observes u v b) := by
  have h : RVScalar.accept C file = true := (checked ok).2.2.2.2
  exact ⟨fun path => RVPhysical.forward h small init path,
    fun safe {_ _ _ _ _} done => RVBack.backward h small init safe done⟩

open Obj in
/-- Under the named SysV contract, both register and spilling lowerings
execute the word semantics of the canonical input. The reverse implication
excludes data accesses aliasing the live caller frame. -/
theorem sysv {name out} {c : Obj.Call} (ok : check rows file (.sysv name c.gp out) = some C) :
    let mode := ObjectMap.assign C out.regs
    ∃ code : Obj.Bytes, file = Backend.X64.elfObj name ⟨code⟩ ∧
      code = file.data.extract 64 (64+code.size) ∧
      (∀ {z k}, Path C mode c 0 (inputs mode c) C.length z k →
        ∃ r, Exit code 0 c.caller ((lead mode c.gp).length + k + (epilogue mode out).length) r ∧
          Returned c mode out z r) ∧
      (Defined C mode c 0 (inputs mode c) → ∀ {r n}, Exit code 0 c.caller n r →
        ∃ z k, Path C mode c 0 (inputs mode c) C.length z k ∧
          n = (lead mode c.gp).length + k + (epilogue mode out).length ∧ Returned c mode out z r) :=
  Obj.sysv (checked ok).2.2.2.2

/-- No constant base is supplied for the argument-base ABI. -/
theorem arena {name out} (ok : check rows file (.arena name out) = some C) :
    Arena.accept file name C out = true :=
  (checked ok).2.2.2.2

end FormLang.Machine.Target
