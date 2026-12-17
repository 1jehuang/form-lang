import FormLang.Stage2.HostPortRel
import FormLang.Stage2.LinuxPort
import FormLang.Stage2.LinuxSeedSource

/-!
# Returning Linux x86-64 SYSCALL on the byte machine

`LinuxExec.tick` deliberately stops at SYSCALL. This edge consumes the
actual 0F 05 and a raw external reply, not the surrounding MOVs, checks
or RET. As in `LinuxPort.resume`, the Linux ABI preserves all GPRs except
RAX, RCX and R11. The reply supplies those registers, memory and flags.
The caller of this model must specify when the OS returns to the following
instruction and what its effects are. No success, framing or DF condition
is implicit in the edge.
-/
namespace FormLang.Stage2.HostPort.Raw
open Artifact (Bytes)
open LinuxExec (State Block)
open LinuxSeed
open Hardware.SysVLeaf (Gpr)

/-- Linux x86-64 syscall convention, including R10 rather than RCX. -/
def args (x : State) : LinuxPort.Call :=
  ⟨(x.reg .rax).toNat, (x.reg .rdi).toNat, (x.reg .rsi).toNat, (x.reg .rdx).toNat,
    (x.reg .r10).toNat, (x.reg .r8).toNat, (x.reg .r9).toNat⟩

def resume (x reply : State) : State :=
  { reply with reg := fun q => if q = .rax ∨ q = .rcx ∨ q = .r11 then reply.reg q else x.reg q }

theorem resume_keep (x reply : State) (q : Gpr) (a : q ≠ .rax) (c : q ≠ .rcx) (b : q ≠ .r11) :
    (resume x reply).reg q = x.reg q := by simp [resume,a,c,b]

theorem resume_live {q : Gpr} (x reply : State) (h : Live q) :
    (resume x reply).reg q = x.reg q := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

structure Syscall (bs : Bytes) (pc : Nat) (x : State) (call : LinuxPort.Call)
    (reply : State) (next : Nat) (y : State) : Prop where
  fetch : LinuxExec.fetch bs pc = some .syscall
  input : args x = call
  fall : next = pc + 2
  back : y = resume x reply

/-- Logger, reset and command 4 all cross the same decoded boundary. -/
theorem fetch_syscall {bs : Bytes} {pc : Nat} (ok : verify bs = true)
    (site : pc = 0x29a ∨ pc = 0x2bd ∨ pc = 0x2e9) : LinuxExec.fetch bs pc = some .syscall := by
  obtain ⟨_,_,file⟩ := verify_iff.mp ok
  have pin : slice (bytes launcher) (pc-0x100) 2 = [15,5] := by
    rcases site with rfl | rfl | rfl <;> decide +kernel
  rw [← (sections file).launcher,slice_slice _ _ _ _ _ (by omega),
    Nat.add_sub_of_le (show 0x100 ≤ pc by omega)] at pin
  exact (Block.of_slice (ops := [.syscall]) pin ⟨[],rfl⟩).head

end FormLang.Stage2.HostPort.Raw
