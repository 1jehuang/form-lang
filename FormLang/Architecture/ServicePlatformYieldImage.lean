import FormLang.Architecture.ServicePlatformYieldCall
import FormLang.Architecture.ServicePlatformYieldSpill
import FormLang.Architecture.ServicePlatformIntDma

namespace FormLang.Architecture.ServicePlatformYieldImage
open Backend.X64
open BootByteWalk (word)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformYieldSpill (regs)
open ServicePlatformYieldCall (args)
open ServicePlatformInitBytes (byte readback)

structure Image (o : Output) (e : Event) (w : XSt) : Prop where
  slot : w.m.mem 0x109000 = 0x109000
  result : w.m.mem 0x101130 = 0x113000
  ra : w.m.mem 0x10cf48 = 0x100326
  spills : ∀ i (hi : i < regs.length), w.m.mem (0x10cf48-8*(i+1)) = (args o e).r regs[i]
  pushed : ∀ k (hk : k < BootInterrupt.regs.length),
    w.m.mem (0x10cfc8-8*(k+1)) = (e.kernel o.cpu).r BootInterrupt.regs[k]
  unchanged : ∀ a, a%8 = 0 → (a < 0x10cf18 ∨ 0x10cfc8 ≤ a) →
    a ≠ 0x109000 → a ≠ 0x101130 → w.m.mem a = word e.ram a

end FormLang.Architecture.ServicePlatformYieldImage
