import FormLang.Architecture.ServiceResidentPermit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)
/-- A live search boundary. The cursor, serial and account bank are the
values left by the previous batch. Nothing here sets the timer to zero,
assumes the first owner or reloads a header. -/
structure Start (ram : BootByteWalk.Bytes) (origin : XSt) (h : Header)
    (i count : Nat) (bank : Sys.KService.Bank) (s : S) : Prop where
  live : Controller.Live ram h.nonce count bank [] (machine s)
  ring : Scheduler.Table (machine s) (Sys.Kernel.rec i) 0
  cursor : i < 16
  clean : Controller.CleanStage (machine s)
  saved : Prologue.Saved origin (machine s)
  wipe : ServiceResidentWipe.Scrub.Text (bytes (machine s))
  code : Code s.base.m.mem
  text : Submit.Text s.base.m.mem
  pc : s.pc = 0x11e4c0
  zero : s.cx = 0
  status : s.bx = 0x3fd
  port : s.r12 = 0x3f8
  enabled : s.r15 = h.enabled
  nonempty : s.bp ≠ 0
  fit : s.bp < 2^16
  allow : s.bp &&& h.enabled = s.bp
  mask : s.base.r 13 = s.bp

/-- Every successful intake instruction, including loading the probe
arguments and the CALL store, uses the actual packet tape. -/
structure Scan (s : S) (u w : Status) (b : Batch) (j : Nat) (y v : S) : Prop where
  path : Submit.Window u w (Submit.price b s.reads j) s v
  front : Submit.Trail u w (Submit.price b s.reads j-3) s y
  back : Submit.Trail u w 3 y v
  link : ∃ c ax dx z f, c.sp = 0x11af90 ∧
    y = point (Submit.saved c) 0x11e541 j ax 0 dx z f ∧
    v = point (Submit.pushed c) 0x11ec40 j ax 0 dx z f
  entry : y.pc = 0x11e541 ∧ v.pc = 0x11ec40 ∧ v.sp = 0x11af88 ∧
    v.base.m.mem 0x11af88 = 0x11e550 ∧ v.si = 64 ∧ v.di = 16 ∧ v.base.r 14 = 0
  reads : v.reads = j ∧ v.rx = s.rx+(Submit.packets b.packets).length ∧ v.sent = s.sent
  image : y.base.m.mem = (Controller.intake (machine s) b).m.mem
  sp : y.sp = s.sp
  mask : (machine y).r 13 = b.mask

/-- The read and the pre-argument memory agree on all accounts and on the
cyclic scheduler origin. The wire parser checks outer framing only. -/
structure Loaded (ram : BootByteWalk.Bytes) (origin : XSt) (h : Header)
    (i count : Nat) (bank : Sys.KService.Bank) (s : S) (u w : Status)
    (b : Batch) (j : Nat) (y v : S) : Prop where
  start : Start ram origin h i count bank s
  input : Submit.ReadyRows h s.bp u w s.reads s.rx j b
  scan : Scan s u w b j y v
  rows : Controller.Live ram h.nonce count bank b.submitted (machine y)
  active : Scheduler.Active (machine y) (Sys.Kernel.rec i) b.mask
  timer : ServicePilotRecurring.counter (machine y) = ServicePilotRecurring.counter (machine s)

#print axioms Start
#print axioms Scan
#print axioms Loaded

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
