import FormLang.Architecture.ServicePlatformResetStep
import FormLang.Architecture.ServicePlatformResetArgs

namespace FormLang.Architecture.ServicePlatformResetSetup
open Backend.X64 Backend.X64ShippedAccept ServicePlatformResetStep
open ServicePlatformFrontSave (flags)

private theorem prepare (t : BootSerialReturn.S) (x : XSt)
    (lo : 8 ≤ x.r RSP) (hi : x.r RSP < 2^64) :
    act .count 5 (act .shr 4 (act .load 4 (act .sub 4
      {t with x := flags x false true, pc := 0x10050b}))) =
    {t with x := Dispatch.Low.touch (ServicePlatformResetArgs.args x) (x.r 3+24), pc := 0x10051c} := by
  have sp : wr (((flags x false true).r RSP : Int) - 8) = x.r RSP - 8 := by
    change wr ((x.r RSP : Int) - 8) = x.r RSP - 8
    unfold wr
    omega
  let p := x.m.mem (x.r 3+24)
  let r := (x.set RSP (x.r RSP-8)).m.reg
  have reg : X86.upd (X86.upd r 7 p) 7 (p%2^64/8) = X86.upd r 7 (p%2^64/8) := by
    funext i
    by_cases h : i = 7 <;> simp [X86.upd,h]
  let y := Dispatch.Low.touch (ServicePlatformResetArgs.args x) (x.r 3+24)
  dsimp only [act]
  rw [sp]
  exact congrArg (fun u => {t with x := {y with m := {y.m with reg := X86.upd u 6 1024}}, pc := 0x10051c}) reg

theorem setup {m : BootByteWalk.Bytes}
    (code : ServiceLoader.block m 0x10050b 22 = BootSerialAccess.span staged 0x150b 22)
    (t : BootSerialReturn.S) (x : XSt) (hit : Dispatch.Low.Hit x.m (x.r 3+24) false)
    (lo : 8 ≤ x.r RSP) (hi : x.r RSP < 2^64) (small : x.m.mem (x.r 3+24) < 2^64) :
    Path m {t with x := flags x false true, pc := 0x10050b}
      {t with x := BootCallSite.call (BootExitToReset.arguments x) 0x100521, pc := 0x100cb0} 5 := by
  obtain ⟨a,b,c,d,e⟩ := ServicePlatformResetDecode.setup code
  refine .step a (.step b (.step c (.step d ?_)))
  rw [prepare t x lo hi, ServicePlatformResetArgs.eq hit small]
  exact .step e (.refl _)

#print axioms setup
end FormLang.Architecture.ServicePlatformResetSetup
