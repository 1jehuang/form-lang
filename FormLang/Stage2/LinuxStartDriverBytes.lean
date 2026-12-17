import FormLang.Stage2.HostPortCall

/-!
# The two MOV forms around the CLI call to `invoke`

Use LinuxExec's Intel 64 projection (Intel SDM 253665-086US, Vol. 2),
including its separate immutable RX bytes and ordinary translated data.
Only MOV EDX,imm32 and MOV EDI,[R15+disp32] are additional forms. CALL,
RET, JMP, MOV EAX and the SYSCALL boundary use the existing decoders.
Offsets are from `imageBase`. Neither a slot pointer nor an exit status
is supplied by this decoder.
-/
namespace FormLang.Stage2.LinuxStart.Driver
open Artifact (Bytes)
open Hardware MemoryAccess HostPort
open LinuxExec (State Block)
open LinuxSeed (verify slice launcher bytes)
open Backend.X64 (leN)

inductive Mov where
  | edx (imm : UInt32)
  | ediAtR15 (disp : UInt32)
  deriving DecidableEq, Repr

def fetchMov (bs : Bytes) (pc : Nat) : Option Mov :=
  match (slice bs pc 7).map UInt8.toNat with
  | 0xba :: a :: b :: c :: d :: _ => some (.edx (UInt32.ofNat (leN [a,b,c,d])))
  | 0x41 :: 0x8b :: 0xbf :: a :: b :: c :: d :: _ =>
    some (.ediAtR15 (UInt32.ofNat (leN [a,b,c,d])))
  | _ => none

/-- Both destinations are 32-bit and thus zero-extend. The address uses
sign-extended disp32, and a fault on any of the four bytes blocks the step. -/
def move (env : Env) (pc : Nat) (x : State) : Mov → Option (Nat × State)
  | .edx n => some (pc+5,x.set .rdx (UInt64.ofNat n.toNat))
  | .ediAtR15 d =>
    let a := (((x.reg .r15).toNat + LinuxExec.signed32 d) % (2^64 : Int)).toNat
    (load env x.mem a 4).toOption.map fun v => (pc+7,x.set .rdi (UInt64.ofNat v))

def Move (bs : Bytes) (env : Env) (pc : Nat) (x : State) (next : Nat) (y : State) : Prop :=
  ∃ op, fetchMov bs pc = some op ∧ move env pc x op = some (next,y)

structure Pins (bs : Bytes) : Prop where
  command : fetchMov bs 0x15a = some (.edx 22)
  call : fetchCall bs 0x15f = some 0x18c
  ret : Block bs 0x348 [.ret]
  read : fetchMov bs 0x164 = some (.ediAtR15 512)
  skip : Block bs 0x16b [.jmp8 5]
  exit : Block bs 0x172 [.movEax 60,.syscall]

variable {bs : Bytes}

/-- Pin each opcode, operand and branch displacement against the actual
verified image. In particular the CALL goes directly to 0x2f0, not 0x180. -/
theorem pins (ok : verify bs = true) : Pins bs := by
  obtain ⟨_,_,file⟩ := LinuxSeed.verify_iff.mp ok
  have part (i n : Nat) (h : i+n ≤ 624) :
      slice bs (0x100+i) n = slice (bytes launcher) i n := by
    rw [← (LinuxSeed.sections file).launcher,LinuxSeed.slice_slice _ _ _ _ _ h]
  constructor
  · rw [fetchMov,show 0x15a = 0x100 + 0x5a by decide,part _ _ (by decide)]
    decide +kernel
  · have wire : (bs.drop 0x15f).take 5 = [0xe8,0x8c,1,0,0] :=
      (part 0x5f 5 (by decide)).trans (by decide +kernel)
    rw [fetchCall,← List.take_append_drop 5 (bs.drop 0x15f),List.map_append,wire]
    rfl
  · exact Block.of_slice (part 0x248 1 (by decide)) ⟨[],by decide +kernel⟩
  · rw [fetchMov,show 0x164 = 0x100 + 0x64 by decide,part _ _ (by decide)]
    decide +kernel
  · exact Block.of_slice (part 0x6b 2 (by decide)) ⟨[],by decide +kernel⟩
  · exact Block.of_slice (part 0x72 7 (by decide)) ⟨[],by decide +kernel⟩

end FormLang.Stage2.LinuxStart.Driver
