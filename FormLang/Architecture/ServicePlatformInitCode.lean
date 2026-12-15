import FormLang.Architecture.ServicePlatformSnapshot
import FormLang.Architecture.ServicePlatformLanding

/-! Exact encoding of start_service in lifecycle.inc. PCs are flat virtual
addresses, file offsets subtract 0xff000. No control-flow or execution claim. -/
namespace FormLang.Architecture.ServicePlatformInitCode
open Backend.X64ShippedAccept ServicePlatformSnapshot ServicePlatformLanding

def reservePC (i : Bool) : Nat := if i then 0x1004de else 0x10046b
def dispatchPC (i : Bool) : Nat := if i then 0x1004fc else 0x100489
def reserveTarget (i : Bool) : Nat := if i then 0x117930 else 0x117310
def dispatchTarget (i : Bool) : Nat := if i then 0x1009a0 else 0x100690

private def word (x : Nat) : List UInt8 :=
  [x.toUInt8, (x / 256).toUInt8, (x / 65536).toUInt8, (x / 16777216).toUInt8]

private def callBytes (ra target : Nat) : List UInt8 := 0xe8 :: word (target - ra)

/-- JA or JNE to failed, relative to the following instruction. -/
private def failIf (cc : UInt8) (next : Nat) : List UInt8 :=
  [0x0f, cc] ++ word (0x101050 - next)

private def store (addr imm : Nat) : List UInt8 :=
  [0x48, 0xc7, 4, 0x25] ++ word addr ++ word imm

private def decision (reservation ra target : Nat) : List UInt8 :=
  [0x31, 0xff, 0x48, 0x8b, 0x34, 0x25] ++ word reservation ++
  [0xba] ++ word 0x400000 ++ callBytes ra target ++
  [0x48, 0x83, 0xf8, 1] ++ failIf 0x85 (ra + 10)

def lane (i : Bool) : List UInt8 :=
  let reservation := 0x101000 + 8*i.toNat
  let gas := if i then 0x111010 else 0x107010
  store 0x4001e0 (64 + 4*i.toNat) ++ store (0x600200 + 56*i.toNat) 257 ++
  [0x48, 0x8b, 4, 0x25] ++ word gas ++ [0x48, 0x3d] ++ word 256 ++
  failIf 0x87 (reservePC i - 31) ++ [0x48, 0xff, 0xc0, 0x48, 0x89, 4, 0x25] ++
  word reservation ++ decision reservation (reservePC i) (reserveTarget i) ++
  decision reservation (dispatchPC i) (dispatchTarget i)

def caller : ByteArray :=
  ⟨([0x48, 0x83, 0xec, 8, 0xbf] ++ word (0x600200 / 8) ++ [0xbe] ++ word 14 ++
    callBytes 0x100420 0x100cb0 ++ lane false ++ lane true ++
    [0x48, 0x83, 0xc4, 8, 0xc3]).toArray⟩

def check (b : ByteArray) : Bool := b.extract 0x140d 0x150b == caller

theorem check_iff (b : ByteArray) : check b = true ↔ b.extract 0x140d 0x150b = caller := by
  simp [check]

def callAt (b : ByteArray) (ra : Nat) :=
  decodeCall (b.extract (ra - 0xff005) (ra - 0xff000)) (ra - 5)

structure Linked (b : ByteArray) : Prop where
  check : check b = true
  bytes : b.extract 0x140d 0x150b = caller
  reset : callAt b 0x100420 = some (0x100cb0, 0x100420)
  reserve : ∀ i, callAt b (reservePC i) = some (reserveTarget i, reservePC i)
  dispatch : ∀ i, callAt b (dispatchPC i) = some (dispatchTarget i, dispatchPC i)

theorem linked {initial ram} (h : ServicePlatform.Handoff initial ram) (pad : BootByteWalk.Bytes) :
    Linked (image ram pad) := by
  have exactBytes : (image ram pad).extract 0x140d 0x150b = caller := by
    rw [window h pad _ _ (by decide) (by decide), stagedView.extract]
    unfold caller
    apply congrArg ByteArray.mk
    apply congrArg List.toArray
    decide +kernel
  refine ⟨(check_iff _).mpr exactBytes, exactBytes, ?_, ?_, ?_⟩
  all_goals try intro i; cases i
  all_goals
    unfold callAt
    rw [window h pad _ _ (by decide) (by decide), stagedView.extract]
    decide +kernel

#print axioms linked
end FormLang.Architecture.ServicePlatformInitCode
