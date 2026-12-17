import FormLang.Stage2.LinuxExecMachine
import FormLang.Stage2.LinuxSeedSource
import FormLang.Stage2.LinuxPort

/-!
# Shared dispatch from the CALL target, on the byte-addressed machine

The two CMP widths matter: only the first comparison reads *all* of RDX.
Use the very same decoder as LinuxPort on slices of this ELF, without
switching to its word-memory/cache projection. These register-only edges
need no environment or permission hypothesis. Intel SDM 253665-086US,
Vol. 2, CMP and Jcc, with the same flag projection as LinuxExec.
-/
namespace FormLang.Stage2.HostPort.Dispatch
open Artifact (Bytes)
open LinuxSeed (portImage verify)
open LinuxExec (State jump)
open LinuxPort (Op)

def fetch (bs : Bytes) (pc : Nat) := (portImage bs).bind (List.lookup pc)

def tick (fall : Nat) (x : State) : Op → Option (Nat × State)
  | .cmp bits 2 imm =>
    let v := (x.reg .rdx).toNat % 2^bits
    some (fall,x.setFlags (v < imm) (v = imm))
  | .jae d => if x.cf then some (fall,x) else jump fall d x
  | .je d => if x.zf then jump fall d x else some (fall,x)
  | _ => none

inductive Steps (bs : Bytes) : Nat → State → Nat → State → Nat → Prop where
  | refl {pc x} : Steps bs pc x pc x 0
  | step {pc x op len next y dst z n} : fetch bs pc = some (op,len) →
      tick (pc+len) x op = some (next,y) → Steps bs next y dst z n → Steps bs pc x dst z (n+1)

variable {bs : Bytes} {x y z : State} {pc next dst n m : Nat}

theorem Steps.trans (a : Steps bs pc x next y n) (b : Steps bs next y dst z m) :
    Steps bs pc x dst z (n+m) := by
  induction a with
  | refl => simpa using b
  | step f t _ ih => rw [Nat.add_right_comm]; exact .step f t (ih b)

theorem fetched {op len} (ok : verify bs = true) (code : LinuxPort.code.lookup pc = some (op,len)) :
    fetch bs pc = some (op,len) := by
  obtain ⟨_,_,file⟩ := LinuxSeed.verify_iff.mp ok
  rw [fetch,(LinuxSeed.sections file).port]; exact code

/-- A real unsigned comparison. In particular a high command with low
bits spelling reset cannot take the short-command path. -/
theorem invoke (ok : verify bs = true) (cmd : 7 ≤ (x.reg .rdx).toNat) :
    Steps bs 0x180 x 0x2f0 (x.setFlags false (decide ((x.reg .rdx).toNat = 7))) 2 := by
  let u := x.setFlags false (decide ((x.reg .rdx).toNat = 7))
  refine .step (op := .cmp 64 2 7) (len := 4) (next := 0x184) (y := u) (fetched ok rfl) ?_
    (.step (op := .jae 0x166) (len := 6) (fetched ok rfl) rfl .refl)
  rw [tick,Nat.mod_eq_of_lt (x.reg .rdx).toNat_lt,decide_eq_false (Nat.not_lt.mpr cmd)]

private theorem small (ok : verify bs = true) (cmd : (x.reg .rdx).toNat < 7) :
    Steps bs 0x180 x 0x18a (x.setFlags true false) 2 := by
  refine .step (op := .cmp 64 2 7) (len := 4) (next := 0x184) (y := x.setFlags true false)
    (fetched ok rfl) ?_ (.step (op := .jae 0x166) (len := 6) (fetched ok rfl) rfl .refl)
  rw [tick,Nat.mod_eq_of_lt (x.reg .rdx).toNat_lt,decide_eq_true cmd,decide_eq_false (Nat.ne_of_lt cmd)]

theorem reset (ok : verify bs = true) (cmd : (x.reg .rdx).toNat = 1) :
    Steps bs 0x180 x 0x2a9 (x.setFlags false true) 4 := by
  refine (small (x := x) ok (by omega)).trans (m := 2) ?_
  refine .step (op := .cmp 32 2 1) (len := 3) (next := 0x18d) (y := x.setFlags false true)
    (fetched ok rfl) ?_ (.step (op := .je 0x116) (len := 6) (fetched ok rfl) rfl .refl)
  rw [tick,show ((x.setFlags true false).reg .rdx).toNat = 1 from cmd]; rfl

private theorem not_reset (ok : verify bs = true) (cmd : 2 ≤ (x.reg .rdx).toNat)
    (hi : (x.reg .rdx).toNat < 7) : Steps bs 0x180 x 0x193 (x.setFlags false false) 4 := by
  refine (small ok hi).trans (m := 2) ?_
  refine .step (op := .cmp 32 2 1) (len := 3) (next := 0x18d) (y := x.setFlags false false)
    (fetched ok rfl) ?_ (.step (op := .je 0x116) (len := 6) (fetched ok rfl) rfl .refl)
  have lo : 1 < ((x.setFlags true false).reg .rdx).toNat % 2^32 := by
    change 1 < (x.reg .rdx).toNat % 2^32; omega
  rw [tick,decide_eq_false (Nat.not_lt.mpr (Nat.le_of_lt lo)),decide_eq_false (Nat.ne_of_gt lo)]; rfl

theorem system (ok : verify bs = true) (cmd : (x.reg .rdx).toNat = 4) :
    Steps bs 0x180 x 0x2c9 (x.setFlags false true) 6 := by
  refine (not_reset (x := x) ok (by omega) (by omega)).trans (m := 2) ?_
  refine .step (op := .cmp 32 2 4) (len := 3) (next := 0x196) (y := x.setFlags false true)
    (fetched ok rfl) ?_ (.step (op := .je 0x12d) (len := 6) (fetched ok rfl) rfl .refl)
  rw [tick,show ((x.setFlags false false).reg .rdx).toNat = 4 from cmd]; rfl

theorem log (ok : verify bs = true) (cmd : (x.reg .rdx).toNat = 2 ∨ (x.reg .rdx).toNat = 3) :
    Steps bs 0x180 x 0x19c (x.setFlags true false) 6 := by
  refine (not_reset (x := x) ok (by omega) (by omega)).trans (m := 2) ?_
  refine .step (op := .cmp 32 2 4) (len := 3) (next := 0x196) (y := x.setFlags true false)
    (fetched ok rfl) ?_ (.step (op := .je 0x12d) (len := 6) (fetched ok rfl) rfl .refl)
  have hi : ((x.setFlags false false).reg .rdx).toNat % 2^32 < 4 := by
    change (x.reg .rdx).toNat % 2^32 < 4; omega
  rw [tick,decide_eq_true hi,decide_eq_false (Nat.ne_of_lt hi)]; rfl

end FormLang.Stage2.HostPort.Dispatch
