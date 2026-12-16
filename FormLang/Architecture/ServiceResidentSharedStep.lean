import FormLang.Architecture.ServiceResidentSharedSwitch
import FormLang.Architecture.ServiceResidentSharedStart
import FormLang.Architecture.ServiceResidentSharedPrime
import FormLang.Architecture.ServiceResidentSharedTX
import FormLang.Architecture.ServiceResidentSharedRX
import FormLang.Architecture.ServiceResidentSharedWipe

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open Backend.X64 (XSt)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes word)
open ServicePilotWirePoll (Status)

open ServicePilotLiveDecode (bytes)

/-- The next instruction, including a stopped or failed tick, commutes with
all changes to the walker and exterior slots. No continuity premise on the
device contents or the two UART streams is needed. -/
theorem tick {ram cpu plan x ie st d v} (boot : Startup.Run ram cpu plan x)
    (a : Reached x ie st d v) (m : Bytes) :
    stepAt x ie st d (install m v) = (stepAt x ie st d v).map (install m) := by
  cases a with
  | @setup n p path =>
    simp only [install, prior, stepAt, Hello.stepAt, prime_step boot path]
    cases Prime.step p <;> simp only [Option.map_none, Option.map_some, hello_enter, receive]
  | @serial n p u set path =>
    have eq := tx set path (m := (setup m p).mem) (fill_safe m _)
    simp only [install,prior,stepAt,Hello.stepAt,eq]
    cases Hello.step p.mem st u <;> simp only [Option.map_none, Option.map_some, hello_hand, receive]
  | @scrub p u w set h =>
    have eq := wipe_step h (m := bytes (Hello.returned x (setup m p) u)) (stable_image m p.mem)
    simp only [install,prior,stepAt,Hello.stepAt,eq,Option.map_map]
    rfl
  | @intake p s set a =>
    simp only [install,stepAt,rx a (attached boot set)]
    cases Nonce.step st d s <;> simp only [Option.map_none, Option.map_some, finish]
  | @refusal p s w set a pc h =>
    have eq := wipe_step h (m := bytes (returned x (setup m p) (input m s)))
      (stable_image m s.base.m.mem)
    simp only [install,stepAt,eq,Option.map_map]
    rfl

#print axioms tick
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
