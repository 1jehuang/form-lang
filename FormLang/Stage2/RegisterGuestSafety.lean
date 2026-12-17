import FormLang.Stage2.RegisterGuestLinuxCall
import FormLang.Stage2.RegisterGuestSafeScan
import FormLang.Stage2.RegisterGuestSafeDecl
import FormLang.Stage2.RegisterGuestSafeBody
import FormLang.Stage2.RegisterGuestSafeFinish

/-!
# Safety of the assembler in verified Linux slot 8

The source guards cover every reachable instruction, including rejection
paths. Neither the contents of the input and scratch regions nor a return
from the assembler are premises of the native result.
-/
namespace FormLang.Stage2.RegisterGuest
namespace Safety

/-- The scanner establishes the tape bounds, declarations initialize the
statement loop, and its emitted rows suffice for patching and publication. -/
theorem entry (s : St) : Guard B.entry s :=
  scan (declaration (body finish)) s

/-- Only the 23 source registers and the addressed guest words need to be
represented. The lowerer is responsible for initializing its own scratch. -/
theorem reachable {s : Isa.MSt} {code : List Isa.Instr}
    (lower : NamedControl.lower B.entry = some code) (fit : Fits (NamedScalar.view 23 s)) :
    Backend.Rv64.ReachableSafe code LinuxSeed.guestWords 0 s := by
  obtain ⟨valid,rfl⟩ := NamedControl.lower_iff.mp lower
  have zero (p : Cursor) : NamedControl.offset p p = 0 := Nat.sub_self _
  have checked := @entry (NamedScalar.view 23 s) valid ⟨[],rfl⟩ s rfl fit
  rw [zero,Int.natCast_zero] at checked
  exact @checked

end Safety

/-- The verified slot identifies the lowering. The private call ABI supplies
word representation, not the absence of carry or the address bounds. -/
theorem safe_of_entry {bs : Artifact.Bytes} {w : LinuxExec.Window} {x : LinuxExec.State}
    (ok : LinuxSeed.verify bs = true) (entry : LinuxExec.Entry w x) : Safe w x := by
  have lower : NamedControl.lower B.entry = some program.code := (verified_code ok).1.lowered
  apply Safety.reachable lower
  exact ⟨fun i => entry.rel.word (r := i.val) (by omega),fun _ h => entry.rel.mword h⟩

end FormLang.Stage2.RegisterGuest
