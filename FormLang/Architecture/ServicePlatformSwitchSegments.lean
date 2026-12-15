import FormLang.Architecture.BootRestore

namespace FormLang.Architecture.ServicePlatformSwitchSegments

abbrev St := Sys.X86Trap.St

/-- XOR EAX,EAX zero-extends into RAX. Its flag results (CF, ZF, PF, etc.)
are dead until IRETQ restores RFLAGS, so this projection leaves RFLAGS alone.
For MOV DS/ES/FS/GS,AX we model only successful null-selector loads. The slot
model omits those selectors and retains `gs` unchanged. This makes no claim
about physical load success or IA32_GS_BASE behavior. -/
def step (bs : List UInt8) (s : St) : Option (List UInt8 × St) :=
  match bs with
  | 0x31 :: 0xc0 :: tail => some (tail, {s with gpr := Sys.X86Trap.upd s.gpr 0 0})
  | 0x8e :: 0xd8 :: tail | 0x8e :: 0xc0 :: tail
  | 0x8e :: 0xe0 :: tail | 0x8e :: 0xe8 :: tail =>
    if s.gpr 0 % 65536 = 0 then some (tail, s) else none
  | _ => none

def run : Nat → List UInt8 → St → Option (List UInt8 × St)
  | 0, bs, s => some (bs, s)
  | n+1, bs, s => do
    let (tail, t) ← step bs s
    run n tail t

theorem pinned (s : St) (tail : List UInt8) :
    run 5 (PairedImage.restoreBytes.data.toList ++ tail) s =
      some (PairedImage.restoreBytes.data.toList.drop 10 ++ tail,
        {s with gpr := Sys.X86Trap.upd s.gpr 0 0}) := by
  rfl

end FormLang.Architecture.ServicePlatformSwitchSegments
