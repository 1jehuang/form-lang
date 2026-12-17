import FormLang.Architecture.ServiceResidentBurstRun
import FormLang.Architecture.ServiceResidentInterruptDecode
import FormLang.Architecture.ServiceResidentConformCheck
import FormLang.Architecture.ServiceResidentResumeDelivery
import FormLang.Architecture.ServiceResidentRepeatClock
import FormLang.Architecture.ServiceResidentRefillClock
import FormLang.Architecture.ServiceResidentNotifyClock
import FormLang.Architecture.ServiceResidentAdvanceClock
import FormLang.Architecture.ServiceResidentRefusalRun
import FormLang.Architecture.ServiceResidentEchoRun
import FormLang.Architecture.ServiceResidentTransmitRun
import FormLang.Architecture.ServiceResidentWitnessImage
import FormLang.Architecture.ServiceResidentIdle
import FormLang.Architecture.ServiceResidentWipeCode
import FormLang.Architecture.ServiceResidentAdmissionCode
import FormLang.Architecture.ServiceResidentPrologue
import FormLang.Architecture.ServiceResidentResetCode
import FormLang.Architecture.ServiceResidentReclaimDrive
import FormLang.Architecture.ServiceResidentScrubCached
import FormLang.Architecture.ServiceResidentBusRun
import FormLang.Architecture.ServiceResidentDma
import FormLang.Architecture.ServiceResidentPrimeRun
import FormLang.Architecture.ServiceResidentPrimeHandoff
import FormLang.Architecture.ServiceResidentHelloRun
import FormLang.Architecture.ServiceResidentFrontView
import FormLang.Architecture.ServiceResidentSharedRun
import FormLang.Architecture.ServiceResidentEnrollRun
import FormLang.Architecture.ServiceResidentFabricPrefix
import FormLang.Architecture.ServiceResidentMaskRun
import FormLang.Architecture.ServiceResidentSubmitMixed
import FormLang.Architecture.ServiceResidentSubmitNative
import FormLang.Architecture.ServiceResidentGateRun
import FormLang.Architecture.ServiceResidentPacketChain
import FormLang.Architecture.ServiceResidentIssueRun
import FormLang.Architecture.ServiceResidentTransferDrive
import FormLang.Architecture.ServiceResidentRelayDefs
import FormLang.Architecture.ServiceResidentRelayLatch
import FormLang.Architecture.ServiceResidentAnswerRun
import FormLang.Architecture.ServiceResidentRestart
import FormLang.Architecture.ServiceResidentChargeRead
open FormLang.Architecture
open FormLang.Architecture.ServiceResidentWitnessElf

private def require (name : String) (ok : Bool) : IO Unit :=
  unless ok do throw (IO.userError s!"resident ELF: {name} failed")

open ServiceResidentWipe ServiceResidentWipe.Scrub

-- Cache actual PT_LOAD bytes, including the decoder's lookahead.
@[macro_inline] private def cacheWindow (m : BootByteWalk.Bytes) (p n : Nat) : BootByteWalk.Bytes :=
  let xs := Array.ofFn (fun i : Fin n => m (p+i.val))
  fun a => if h : p ≤ a ∧ a < p+n then xs[a-p]'(by simp [xs]; omega) else m a

private theorem cacheWindow_eq (m : BootByteWalk.Bytes) (p n : Nat) : cacheWindow m p n = m := by
  funext a
  unfold cacheWindow
  split
  · simp [show p + (a-p) = a by omega]
  · rfl

@[macro_inline] private def share (m : BootByteWalk.Bytes) (ws : List Nat) : Reader :=
  let read := cached m ws
  fun _ => read

private theorem share_eq (m : BootByteWalk.Bytes) (ws : List Nat) : share m ws = frozen m ws := rfl

-- REP updates RCX and RDI but repeatedly reads RAX through the update chain.
private def blocks (code : Source) (rd : Reader) (rest : Nat) : Nat → S → Option S
  | 0, s => run code rd rest s
  | k+1, s => do
    let t ← run code rd 64 s
    blocks code rd rest k {t with r := put t.r 0 (t.r 0)}

private def chunks (code : Source) (rd : Reader) (n : Nat) := blocks code rd (n%64) (n/64)

private theorem chunks_eq (code : Source) (rd : Reader) (n : Nat) :
    chunks code rd n = run code rd n := by
  have keep (r : Regs) : put r 0 (r 0) = r := by
    funext q
    by_cases h : q = 0 <;> simp [put,h]
  have eq (k : Nat) (s : S) : blocks code rd (n%64) k s = run code rd (64*k+n%64) s := by
    induction k generalizing s with
    | zero => simp [blocks]
    | succ k ih =>
      rw [show 64*(k+1)+n%64 = 64+(64*k+n%64) by omega, run_add, blocks]
      simp only [keep, ih]
      rfl
  funext s
  unfold chunks
  rw [eq, show 64*(n/64)+n%64 = n by omega]

private def checkOut (code : Source) (rd : Reader) (s : S) (status : Nat) : IO Unit := do
  require "before OUT" (s.pc == 0x11e0ae && s.out.isNone)
  let some t := run code rd 1 s | throw (IO.userError "missing OUT")
  require "terminal OUT" (t.pc == 0x11e0b0 && t.out == some (0xf4, status) &&
    t.zf && !t.df && !t.ie && t.stores == s.stores && t.probes == s.probes)
  for q in [0:16] do
    require s!"terminal register {q}" (t.r q == if q == 0 then status else if q == 4 then 0x11b020 else 0)
  require "stop after OUT" (run code rd 1 t).isNone

private def checkFaults (code : Source) (rd : Reader) (mid : S) : IO Unit := do
  -- Each earlier span adds two MOVs and a JNE to the probe count.
  let probes := (three []).reverse
  for (i, span) in [(0,0), (5120,2), (10239,2)] do
    let some atProbe := chunks code rd (i + 3*span + 2) mid
      | throw (IO.userError s!"missing probe {i}")
    let addr := probes[i]!
    require s!"probe {i}" (atProbe.r 7 == addr && atProbe.probes.length == i)
    let fault := fun (v : Option Nat) => fun ws a => if a == addr then v else rd ws a
    require s!"missing read {i}" (run code (fault none) 1 atProbe).isNone
    -- SCAS, taken JNE, failure MOV, and 16 instructions before OUT.
    let bad := fault (some 1)
    let some failed := run code bad 19 atProbe | throw (IO.userError s!"mismatch {i}")
    require s!"short scan {i}" (failed.probes == addr :: atProbe.probes && failed.stores == mid.stores)
    checkOut code bad failed 0x12

/-- Execute the linked terminal projection, not the hardware or controller. -/
private def checkScrub (b : ByteArray) : IO Unit := do
  let dirty : BootByteWalk.Bytes := fun a => (1 + a % 255).toUInt8
  let loaded := ServicePilotLoadedRun.load b dirty
  let loaded := cacheWindow loaded 0x1003da 26
  let loaded := cacheWindow loaded 0x100629 32
  let loaded := cacheWindow loaded 0x11e000 191
  let code : Source := fun _ => loaded
  for (pc, eax, fuel, status) in [(0x1003da,1,10257,0x10), (0x1003da,2,10256,0x11),
      (0x100629,1,10254,0x11)] do
    let poison : Regs := fun q => 0xdeadbeef00000000 + (if q == 0 then eax else q)
    let init := start pc poison (eax != 1) true true
    let some mid := chunks code (live dirty) fuel init | throw (IO.userError s!"store path {fuel}")
    require s!"stores {fuel}" (mid.pc == 0x11e04f && mid.stores.length == 10243 &&
      mid.stores == three scalar && mid.probes.isEmpty && mid.out.isNone)
    let rd := share dirty mid.stores
    let some ready := chunks code rd 10266 mid | throw (IO.userError s!"scan path {fuel}")
    require s!"scan {fuel}" (ready.stores == mid.stores && ready.probes.length == 10240 &&
      ready.probes == three [])
    checkOut code rd ready status
    if status == 0x10 then
      checkFaults code rd mid
      -- Replace the linked OUT opcode with HLT, bypassing the file identity check.
      let mutated := ServicePilotLoadedRun.load (b.set! 0x180ae 0xf4) dirty
      require "mutated OUT" (run (fun _ => mutated) rd 1 ready).isNone

-- Evaluate the loader by segment bounds instead of walking a chain of
-- individual byte writes for each fetch, page walk and RAM sample.
open ServicePilotLoadedRun in
private def busLoad (b : ByteArray) (ram : BootByteWalk.Bytes) : BootByteWalk.Bytes :=
  (segments b).foldl (fun m s a =>
    if s.pa ≤ a ∧ a < s.pa + s.memsz then
      if a - s.pa < s.filesz then b[s.off + (a - s.pa)]?.getD 0 else 0
    else m a) ram

open ServicePilotLoadedRun in
private theorem busLoad_eq (b : ByteArray) (ram : BootByteWalk.Bytes) :
    busLoad b ram = load b ram := by
  have h : install b = fun m s a =>
      if s.pa ≤ a ∧ a < s.pa + s.memsz then
        if a - s.pa < s.filesz then b[s.off + (a - s.pa)]?.getD 0 else 0
      else m a := by
    funext m s a
    exact installed b m s a
  rw [load, h]
  rfl

-- The shared checkpoints cover both adjacent fuels without replaying the loops.
private theorem primeCuts {s a b c d e : Prime.S}
    (ha : Prime.run 5 s = some a) (hb : Prime.run 1280 a = some b)
    (hc : Prime.run 5 b = some c) (hd : Prime.run 128 c = some d)
    (he : Prime.run 1 d = some e) (hf : Prime.run 1 e = none) :
    Prime.run 1418 s = some d ∧ Prime.run 1419 s = some e ∧ Prime.run 1420 s = none := by
  have join {n k : Nat} {x y : Prime.S} {z : Option Prime.S}
      (l : Prime.run n x = some y) (r : Prime.run k y = z) : Prime.run (n+k) x = z := by
    rw [Prime.run_add, l]
    exact r
  have cut := join (join (join ha hb) hc) hd
  have last := join cut he
  exact ⟨cut, last, join last hf⟩

#print axioms primeCuts

-- Flip a bit in the current instruction stream, retaining every prior write.
private def primeMutation (s : Prime.S) (pc n : Nat) : IO Unit := do
  let m := fun a => if a == pc - pc%8 then s.mem a ^^^ (256^(pc%8)) else s.mem a
  require s!"prime mutation at {pc}" (Prime.run n {s with mem := m}).isNone

-- Share the actual aligned words across byte reconstruction and Outer cuts.
@[macro_inline] private def cacheOuter (m : Prime.Mem) : Prime.Mem :=
  let lo := m 0xffff8
  let hi := m 0x800000
  let a := m 0x103000
  let b := m 0x104000
  let c := m 0x105008
  let d := m 0x106008
  fun p => if p = 0xffff8 then lo else if p = 0x800000 then hi else
    if p = 0x103000 then a else if p = 0x104000 then b else
    if p = 0x105008 then c else if p = 0x106008 then d else m p

private theorem cacheOuter_eq (m : Prime.Mem) : cacheOuter m = m := by
  funext p
  unfold cacheOuter
  repeat' first | rfl | split | subst p

section
open ServiceResidentDma (Event)

private def cacheHeader : Enroll.State → Enroll.State
  | .header t => .header {t with base := {t.base with m :=
      {t.base.m with mem := cacheOuter t.base.m.mem}}}
  | v => v

private theorem cacheHeader_eq (v : Enroll.State) : cacheHeader v = v := by
  cases v <;> simp [cacheHeader, cacheOuter_eq]

variable (x : FormLang.Backend.X64.XSt) (st d : ServicePilotWirePoll.Status)

private def runOuter : List Event → Enroll.State → Option Enroll.Fabric.Outcome
  | [], v => some (v, [])
  | e :: es, v => do
    let (u, l) ← Enroll.Fabric.run x false st d [.io e] v
    let (w, k) ← runOuter es (cacheHeader u)
    pure (w, l ++ k)

-- Singleton IO join, including failure and reply order.
private theorem runOuter_eq (es : List Event) (v : Enroll.State) :
    runOuter x st d es v = Enroll.Fabric.run x false st d (es.map ServiceResidentBus.Pulse.io) v := by
  induction es generalizing v with
  | nil => rfl
  | cons e es ih =>
    simp only [runOuter, cacheHeader_eq, ih, List.map_cons, Enroll.Fabric.run,
      bind, Option.bind, pure, List.append_nil]

#print axioms cacheOuter_eq
#print axioms runOuter_eq
end

-- Project only the RAM cuts, not dispatch or execution of the controller loop.
open FormLang.Sys.KResident in
private def checkOuter (stopped : Enroll.S) (header : List UInt8) : IO Unit := do
  let some (h, []) := readHeader header | throw (IO.userError "outer header")
  let x := Enroll.machine stopped
  let packets := h.accounts.map fun (i, a) =>
    (i, FormLang.Sys.KService.Wire.encode ⟨i, a.epoch, i.toUInt8, [], true⟩)
  let offered : Batch := ⟨h.enabled, packets⟩
  let some (b, []) := readBatch h h.start offered.bytes | throw (IO.userError "outer batch")
  let intact := fun m : BootByteWalk.Bytes => m 0xfffff == 0x5a && m 0x800000 == 0xa5 &&
    [0x103000, 0x104000, 0x105008, 0x106008].all fun a => m a == 0x27
  let loaded := Controller.intake x b
  require "outer intake" (intact (Prime.image x.m.mem) && intact (Prime.image loaded.m.mem) &&
    loaded.r 13 == 0x8001 && loaded.m.mem 0x11b400 == 0)
  let mut y := loaded
  for (i, packet) in packets do
    let p := Admission.start i
    let record := ServiceResidentPacked.record packet
    require s!"outer placed {i}" (Admission.read x p record.length == List.replicate record.length 0 &&
      Admission.read y p record.length == record &&
      (match Admission.choose y i with | .cancel => true | _ => false))
    y := Controller.complete (y.set 5 i) i
    require s!"outer published {i}" (intact (Prime.image y.m.mem) &&
      Admission.read y p 271 == List.replicate 271 0 &&
      y.m.mem 0x11b400 == (if i == 0 then 1 else 2) && y.r 13 == (if i == 0 then 0x8000 else 0))
  let ret := Return.afterRet y
  let before := Prime.image ret.m.mem
  let after := wipe ServiceResidentWitnessElf.resident before
  require "outer return and wipe" (ret.r 4 == 0x11b020 && intact before && intact after &&
    before 0x11b400 == 2 && before 0x11b800 == 10 && before 0x11b8f0 == 26 &&
    after 0x11b400 == 0 && after 0x11b800 == 0 && after 0x11b8f0 == 0)

#print axioms checkOuter

private def checkDone (stopped : Enroll.S) (ready data : Nat → UInt8) : IO Unit := do
  let run := fun st => Done.drive st data (fun _ => none)
  let m := stopped.base.m
  let patch := fun (a v : Nat) =>
    let mem := fun b => if b == a then v else m.mem b
    { stopped with base := { stopped.base with m := { m with mem := mem } } }
  let banner := "DONE".toUTF8.toList
  let payload := banner ++ List.replicate 8 (0 : UInt8)
  let finish := fun (s : Enroll.S) (st : Nat → UInt8) (n polls ax : Nat) (out : List UInt8) => do
    let some t := run st (36+n) s | throw (IO.userError s!"DONE drive {n}")
    let ram := t.base.m.mem
    require s!"DONE return {n}" (t.pc == 0x1003da && t.ax == ax && t.sp == 0x11b020 &&
      t.reads == stopped.reads+2+polls && t.rx == stopped.rx+2 && t.sent == stopped.sent ++ out &&
      ram 0x11b400 == s.base.m.mem 0x11b400 && Prime.image ram 0xfffff == 0x5a)
    for (r,j) in [3,5,12,13,14,15].zipIdx do
      require s!"DONE restore {r}" ((Enroll.machine t).r r == Mask.slot s (0x58+8*j))
    require s!"DONE terminal {n}" (run st 1 t).isNone
  require "DONE initial count" (m.mem 0x11b400 == 0)
  finish stopped ready 181 12 1 payload
  let some early := run ready (36+180) stopped | throw (IO.userError "DONE short")
  require "DONE before RET" (early.pc == 0x11e47a && early.sp == 0x11b018)
  let tx := stopped.reads+2
  finish stopped (fun i => if i == tx then 0x01 else ready i) (181+8) 13 1 payload
  for (k,n) in [(0,17),(4,74),(5,88)] do
    finish stopped (fun i => if i == tx+k then 0x23 else ready i) n (k+1) 0 (payload.take k)
  -- Synthetic live word distinguishes all eight loads from a constant zero reply.
  finish (patch 0x11b400 0x0807060504030201) ready 181 12 1 (banner ++ [1,2,3,4,5,6,7,8])
  -- IN, load and OUT in each loop, success status, shared RET.
  for pc in [0x11e9ae,0x11eb6d,0x11eb71,0x11eba2,0x11ebfd,0x11ec01,0x11ec0f,0x11e47a] do
    let a := pc-pc%8
    let bad := patch a (m.mem a ^^^ (0xff * 256^(pc%8)))
    require s!"DONE mutation {pc}" (run ready (36+181) bad).isNone

  -- Stop at scrub entry on both paths. Cache only the existing exterior words.
  let [wr, walk, _, _, _, rd] := ServiceResidentDma.boundaryEvents
    | throw (IO.userError "DONE events")
  let stopped := { stopped with base := { stopped.base with m := { m with mem := cacheOuter m.mem } } }
  let bus := Done.Bus.run (Enroll.machine stopped) false ready data (fun _ => none)
  let ticks := fun n => List.replicate n ServiceResidentBus.Pulse.cpu
  -- Write between IN and MOV, walk between the final count load and OUT.
  let some (.active loaded, [.written]) := bus
      (ticks 9 ++ [.io wr] ++ ticks (203-9)) (.active stopped)
    | throw (IO.userError "DONE mixed mask and TX")
  require "DONE pending OUT" (loaded.pc == 0x11ec01 && loaded.ax.toUInt8 == 0 &&
    loaded.sent == stopped.sent ++ payload.take 11)
  let some (.scrub t w, [.read (.ok 0x5a)]) := bus
      ([.io walk] ++ ticks 13 ++ [.io rd, .cpu]) (.active loaded)
    | throw (IO.userError "DONE mixed RET")
  let ram := Done.Bus.memory (.scrub t w)
  require "DONE mixed handoff" (t.pc == 0x1003da && t.sp == 0x11b020 && t.ax == 1 &&
    t.sent == stopped.sent ++ payload && t.rx == stopped.rx+2 && t.reads == tx+12 &&
    ram 0xfffff == 0x5a && ram 0x800000 == 0xa5 &&
    [0x103000, 0x104000, 0x105008, 0x106008].all fun a => ram a == 0x27)
  let bad := patch 0x11e490 (m.mem 0x11e490 ^^^ (0xff * 256^7))
  require "DONE mixed MOV mutation" (bus (ticks 9 ++ [.io wr, .cpu]) (.active bad)).isNone
  let fail := Done.Bus.run (Enroll.machine stopped) false
    (fun i => if i == tx then 0x23 else ready i) data (fun _ => none)
  let some (.scrub u _, [.written, .read (.ok 0x5a)]) := fail
      (ticks 36 ++ [.io wr] ++ ticks 16 ++ [.io rd, .cpu]) (.active stopped)
    | throw (IO.userError "DONE mixed refusal")
  require "DONE mixed refusal handoff" (u.pc == 0x1003da && u.sp == 0x11b020 && u.ax == 0 &&
    u.sent == stopped.sent && u.reads == tx+1 && u.rx == stopped.rx+2)

#print axioms checkDone

private def relayPacket : Array UInt8 := #[0, 0, 3, 0, 0x73, 0x74, 0x75]

-- Continue the selected mask in place. Split one successful trace at live stores.
private def checkSubmit (t : Enroll.S) : IO Unit := do
  let last := 0x11c100 + 15*271
  let flag := 0x600400 + 15*32
  let byte := fun (s : Enroll.S) => Prime.image s.base.m.mem
  let st := fun i : Nat => if i == t.reads then (0 : UInt8) else 1
  let d := fun i : Nat => if i == t.rx+2 then (1 : UInt8) else if i == t.rx+4 then 0x73 else 0
  let cut := fun (s : Enroll.S) (n pc reads rx : Nat) => do
    let some u := Submit.run st d n s | throw (IO.userError s!"submit run to {pc}")
    require s!"submit cut {pc}" (u.pc == pc && u.reads == t.reads+reads &&
      u.rx == t.rx+rx && u.sent == t.sent)
    pure u
  let mutate := fun (s : Enroll.S) => do
    let bad := {s with base := ServiceResidentPacked.store s.base s.pc 0xff}
    require s!"submit mutation {s.pc}" ((Submit.run st d 1 bad).isNone)
  let clock := 119 + 34*2 + 2 + 15 + 8
  let mov ← cut t (clock-15) 0x11e50d 6 5
  require "submit before payload MOV" (mov.ax.toUInt8 == 0x73 && mov.r11 == last+4 &&
    byte mov (last+3) == byte t (last+3) && byte mov (last+3) != 0x73 &&
    byte mov last == 0 && mov.base.m.mem flag == 0)
  mutate mov
  let tag ← cut mov 4 0x11e51e 6 5
  require "submit payload stored" (byte tag (last+3) == 0x73 && byte tag last == 0)
  mutate tag
  let gp ← cut tag 1 0x11e522 6 5
  require "submit tag before flag" (byte gp last == 1 && gp.base.m.mem flag == 0)
  mutate gp
  let call ← cut gp 9 0x11e54b 6 5
  require "submit before CALL" (call.sp == t.sp && call.base.m.mem flag == 1)
  mutate call
  let u ← cut call 1 0x11ec40 6 5
  require "submit scheduler" (u.sp == 0x11af88 && u.base.m.mem u.sp == 0x11e550 &&
    u.di == 16 && u.si == 64 && u.base.r 14 == t.cx%2^32 && u.bp == 0x8001 &&
    u.r9 == 16 && u.r10 == 0x600600 && (Submit.run st d 1 u).isNone)
  require "submit rows" (u.base.m.mem 0x600400 == 1 && byte u 0x11c100 == 1 &&
    byte u 0x11c101 == 0 && byte u 0x11c102 == 0 && byte u last == 1 &&
    byte u (last+1) == 1 && byte u (last+2) == 0 && byte u (last+3) == 0x73 &&
    u.base.m.mem flag == 1)
  for j in [1:15] do
    require s!"submit skipped {j}" (byte u (0x11c100+j*271) == 0 && u.base.m.mem (0x600400+j*32) == 0)
  -- Move the same exterior write across the live payload store.
  let [wr, walk, _, _, _, rd] := ServiceResidentDma.boundaryEvents
    | throw (IO.userError "submit events")
  let mixed := Submit.mixed st d
  let cache := fun (v : Enroll.S) => {v with base := {v.base with m :=
    {v.base.m with mem := cacheOuter v.base.m.mem}}}
  let input := cache mov
  let some (pending, [.written]) := mixed [.io wr] input
    | throw (IO.userError "submit pending DMA")
  require "submit pending latch" (pending.pc == mov.pc && pending.ax == mov.ax &&
    Relay.latch (.active pending) == some 0x73 && pending.r11 == last+4 && byte pending (last+3) == byte mov (last+3) &&
    byte pending 0xfffff == 0x5a)
  for before in [true, false] do
    let q : List ServiceResidentBus.Pulse := if before then [.io wr, .cpu, .io rd]
      else [.cpu, .io wr, .io rd]
    let some (stored, [.written, .read (.ok 0x5a)]) := mixed q input
      | throw (IO.userError s!"submit MOV replies {before}")
    require s!"submit mixed payload {before}" (stored.pc == 0x11e511 && stored.ax == mov.ax &&
      byte stored (last+3) == 0x73 && byte stored last == 0 && stored.base.m.mem flag == 0)
    let some (probe, []) := mixed (.io walk :: List.replicate 14 .cpu) (cache stored)
      | throw (IO.userError s!"submit mixed accept {before}")
    require s!"submit mixed probe {before}" (probe.pc == 0x11ec40 && probe.sp == u.sp &&
      probe.base.m.mem probe.sp == 0x11e550 && probe.reads == u.reads && probe.rx == u.rx &&
      probe.sent == u.sent && byte probe 0x11c100 == 1 && probe.base.m.mem 0x600400 == 1 &&
      byte probe last == 1 && probe.base.m.mem flag == 1 && byte probe (last+3) == 0x73 &&
      byte probe 0xfffff == 0x5a && byte probe 0x800000 == 0xa5 &&
      [0x103000, 0x104000, 0x105008, 0x106008].all fun a => byte probe a == 0x27)
    let some (idle, [.read (.ok 0x5a)]) := mixed [.io rd] probe
      | throw (IO.userError "submit probe I/O suffix")
    require "submit probe dispatch" (idle.pc == probe.pc && (mixed [.cpu] idle).isNone)
  let refuse := fun (s : Enroll.S) (status data : Nat → UInt8) (n reads rx : Nat) => do
    let some v := Submit.run status data n s | throw (IO.userError "submit refusal")
    require s!"submit refusal {reads}" (v.pc == 0x11e450 && (Submit.run status data 1 v).isNone &&
      v.reads == t.reads+reads && v.rx == t.rx+rx && v.sent == t.sent && v.sp == t.sp &&
      byte v 0x11c100 == byte s 0x11c100 && byte v 0x11c103 == byte t 0x11c103 &&
      v.base.m.mem 0x600400 == 0 && byte v last == 0 && v.base.m.mem flag == 0)
    pure v
  let busy := {t with base := ServiceResidentPacked.store t.base 0x11c100 1}
  let _ ← refuse busy st d 7 0 0
  let _ ← refuse t (fun _ => 3) d 14 1 0
  let ready := fun _ : Nat => (1 : UInt8)
  let large := fun i => if i == t.rx then (13 : UInt8) else 1
  let some branch := Submit.run ready large 34 t | throw (IO.userError "submit length")
  require "submit oversized length" (branch.pc == 0x11e7c9 && branch.ax == 269 &&
    byte branch 0x11c101 == 13 && byte branch 0x11c102 == 1)
  mutate branch
  let _ ← refuse branch ready large 1 2 2

  -- Row 0 publishes an empty record. Row 15 loses the high length byte
  -- or the last of three payload bytes. Count from the same accepted mask.
  let packet := relayPacket
  let data := fun (i : Nat) => packet[i-t.rx]?.getD 0xff
  let high := 3 + (34+2+5) + 14*7 + 6 + 11
  for (rx, poll) in [(3, high), (6, high+6+13+2*15+2)] do
    let status := fun i => if i == t.reads+rx then (3 : UInt8) else 1
    let some v := Submit.run status data (poll+5) t
      | throw (IO.userError s!"submit partial {rx}")
    let retained := fun (s : Enroll.S) =>
      s.reads == t.reads+rx+1 && s.rx == t.rx+rx && s.sent == t.sent &&
      s.base.m.mem 0x600400 == 1 && byte s 0x11c100 == 1 &&
      byte s 0x11c101 == 0 && byte s 0x11c102 == 0 &&
      s.base.m.mem flag == 0 && byte s last == 0 &&
      (List.range 5).all fun j => byte s (last+1+j) ==
        (if j+2 < rx then data (t.rx+2+j) else byte t (last+1+j))
    require s!"submit partial stop {rx}" (v.pc == 0x11e450 && v.sp == t.sp &&
      (Submit.run status data 1 v).isNone && retained v && byte t (last+5) != 0x75)
    let some r := Mask.run status data 9 v | throw (IO.userError s!"submit RET {rx}")
    require s!"submit partial RET {rx}" (r.pc == 0x1003da && r.sp == 0x11b020 &&
      r.ax == 0 && retained r)
    if rx == 6 then
      let .scrub _ init := Done.hand false r | throw (IO.userError "submit scrub entry")
      let m := byte r
      let text := cacheWindow (cacheWindow m 0x1003da 26) 0x11e000 191
      let code : Source := fun _ => text
      let some mid := chunks code (live m) 10256 init | throw (IO.userError "submit wipe")
      require "submit wipe stores" (mid.pc == 0x11e04f && mid.stores == three scalar)
      let rd := share m mid.stores
      require "submit erased rows" ([0x600400, 0x11c100, flag, last].all fun a =>
        rd mid.stores a == some 0)
      let some out := chunks code rd 10266 mid | throw (IO.userError "submit scan")
      require "submit wipe probes" (out.stores == mid.stores && out.probes == three [])
      checkOut code rd out 0x11

#print axioms checkSubmit

-- Continue from the IO-marked READY cut, including both absolute UART cursors.
open ServicePilotWirePoll (Status) in
private def checkResponsive (stopped : Enroll.S) (d : Status) : IO Unit := do
  let first := stopped.reads
  let misses := fun i => i == first || i == first+1
  let status : Status := fun i => if misses i then 0x20 else 0x21
  let irq : FormLang.Hardware.DeviceBoundary.Irq := ⟨true, fun v => v == 32⟩
  let supply : Mask.Supply := fun i => if misses i then some irq else none
  let old := stopped.base.m.mem 0x11afc8
  -- First CALL at 11, wake at 12, second CALL seven instructions later.
  let some idle := Mask.follow status d supply 19 stopped
    | throw (IO.userError "responsive second CALL")
  require "responsive parked" (idle.pc == 0x1005f9 && idle.reads == first+2 &&
    idle.rx == stopped.rx && idle.sent == stopped.sent && idle.base.m.mem 0x11afc8 == old)
  for second in [none, some {irq with enabled := false}, some {irq with pending := fun v => v == 33}] do
    let bad : Mask.Supply := fun i => if i == first+1 then second else supply i
    require "responsive blocked at 19" ((Mask.follow status d bad 19 stopped).isSome &&
      (Mask.follow status d bad 20 stopped).isNone)
  let some retry := Mask.advance status d supply idle
    | throw (IO.userError "responsive second wake")
  require "responsive retry at 20" (retry.pc == 0x11e484 && retry.reads == first+2 &&
    retry.rx == stopped.rx && retry.sent == stopped.sent && retry.base.m.mem 0x11afc8 == old)
  for accept in [true, false] do
    let st : Status := fun i => if !accept && i == first+2 then 0x23 else status i
    let n := if accept then 36 else 15
    let some t := Mask.follow st d supply n retry
      | throw (IO.userError s!"responsive clock {20+n}")
    require s!"responsive exit {20+n}" ((Mask.advance st d supply t).isNone &&
      t.sent == stopped.sent && Prime.image t.base.m.mem 0xfffff == 0x5a)
    if accept then
      require "responsive selection" (t.pc == 0x11e4c0 && t.sp == stopped.sp &&
        t.reads == first+4 && t.rx == stopped.rx+2 && d t.rx == 0xa5 &&
        t.bp == 0x8001 && t.base.r 13 == 0x8001 && t.base.m.mem 0x11afc8 / 2^48 == 0x8001)
    else
      require "responsive error RET" (t.pc == 0x1003da && t.sp == 0x11b020 && t.ax == 0 &&
        t.reads == first+3 && t.rx == stopped.rx && t.base.m.mem 0x11afc8 == old)

#print axioms checkResponsive

private def checkMask (stopped : Enroll.S) : IO Unit := do
  let ready := fun i : Nat => if i >= stopped.reads then (0x21 : UInt8) else 0x23
  let bytes := fun (w i : Nat) => if i == stopped.rx then w.toUInt8
    else if i == stopped.rx+1 then (w/256).toUInt8 else 0xa5
  checkDone stopped ready (bytes 0)
  let d := bytes 0x8001
  checkResponsive stopped d
  let mem := stopped.base.m.mem
  let old := mem 0x11afc8
  let low := old % 2^48 + 2^48 + old / 2^56 * 2^56
  let full := fun w : Nat => old % 2^48 + w * 2^48
  let atCut := fun (st data : Nat → UInt8) (n reads rx scratch : Nat) => do
    let some t := Mask.run st data n stopped | throw (IO.userError s!"mask run {n}")
    let ram := t.base.m.mem
    require s!"mask cut {n}" (t.reads == stopped.reads+reads && t.rx == stopped.rx+rx &&
      (rx != 2 || data t.rx == 0xa5) && t.sent == stopped.sent &&
      ram 0x11afc8 == scratch && ram 0x11afd0 == mem 0x11afd0 && Prime.image ram 0xfffff == 0x5a)
    pure t
  let mutate := fun (t : Enroll.S) (pc : Nat) => do
    let m := t.base.m
    let badMem := fun a => if a == pc-pc%8 then m.mem a ^^^ (0xff * 256^(pc%8)) else m.mem a
    let bad := {t with base := {t.base with m := {m with mem := badMem}}}
    require s!"mask mutation {pc}" (t.pc == pc && (Mask.run ready d 1 t).isSome &&
      (Mask.run ready d 1 bad).isNone)
  let terminal := fun (t : Enroll.S) (pc : Nat) => do
    require s!"mask stop {pc}" (t.pc == pc && (Mask.run ready d 1 t).isNone)
    for j in [:7] do
      let a := stopped.sp+0x58+8*j
      require s!"mask slot {j}" (t.base.m.mem a == mem a)
  mutate (← atCut ready d 8 1 0 old) 0x11e496
  let lo ← atCut ready d 9 1 1 old
  require "mask low IN" (lo.ax.toUInt8 == 1 && lo.bp == 0x11afcf && d lo.rx == 0x80)
  mutate lo 0x11e497
  let stored ← atCut ready d 10 1 1 low
  require "mask low MOV" (stored.pc == 0x11e49a && d stored.rx == 0x80)
  let hi ← atCut ready d 23 2 2 low
  require "mask high IN" (hi.pc == 0x11e497 && hi.ax.toUInt8 == 0x80 && hi.bp == 0x11afd0)
  let packed ← atCut ready d 24 2 2 (full 0x8001)
  require "mask high MOV" (packed.pc == 0x11e49a)
  mutate (← atCut ready d 28 2 2 (full 0x8001)) 0x11e4a6
  -- The first quiet high takes the setup and decrement path. Each retry adds eight.
  for (w,q) in [(0,0),(0x8001,0),(0x8001,1),(0x8001,2)] do
    let st := fun i => if stopped.reads < i && i <= stopped.reads+q then 0x20 else ready i
    let n := 36 + (if q == 0 then 0 else 11+8*(q-1))
    let cut := fun k => atCut st (bytes w) k (2+q) 2 (full w)
    let early ← cut (n-1)
    require s!"mask short {q}" (early.pc == 0x11e4ba)
    let t ← cut n
    terminal t (if w == 0 then 0x11e989 else 0x11e4c0)
    require s!"mask accepted {w}/{q}" (t.bp == w && t.base.r 13 == w && t.sp == stopped.sp &&
      t.r15 == 0x8001 && (q == 0 || t.si == 1000000-q))
    if w == 0x8001 && q == 0 then checkSubmit t
  for (n,reads,rx,scratch) in [(15,1,0,old),(29,2,1,low),(45,2,2,full 2)] do
    let st := fun i => if rx < 2 && i == stopped.reads+rx then 0x23 else ready i
    let data := if rx == 2 then bytes 2 else d
    let t ← atCut st data n reads rx scratch
    terminal t 0x1003da
    require s!"mask refusal {n}" (t.sp == 0x11b020 && t.ax == 0)
    for (r,j) in [3,5,12,13,14,15].zipIdx do
      require s!"mask restore {r}" ((Enroll.machine t).r r == Mask.slot stopped (0x58+8*j))
  let quiet := fun i => if i == stopped.reads then 0x20 else ready i
  mutate (← atCut quiet d 10 1 0 old) 0x11e47f
  let idle ← atCut quiet d 11 1 0 old
  terminal idle 0x1005f9
  -- Reuse the reached first idle CALL instead of replaying startup a third time.
  require "relay unavailable IRQ"
    ((Relay.step stopped.base false quiet d (fun _ => none) (.active idle)).isNone)
  require "mask idle CALL" (idle.sp == 0x11af88 && idle.base.m.mem idle.sp == 0x11e484)

#print axioms checkMask

-- Continue the development guest projection on the accepted nonce's live RAM.
private def checkEnroll (x : FormLang.Backend.X64.XSt) (ok : Nonce.S) : IO Unit := do
  let start := Enroll.start ok
  let ready := fun _ : Nat => (0x21 : UInt8)
  let data := fun (mask i : Nat) => if i < 10 then (mask / 256^(i-8)).toUInt8 else i.toUInt8
  let returned := fun t : Enroll.S => t.pc == 0x1003da && t.sp == 0x11b020 &&
    t.ax == 0 && t.bp == start.bp && (Enroll.run ready (data 0) 1 t).isNone
  let some zero := Enroll.run ready (data 0) 44 start | throw (IO.userError "empty mask")
  require "empty mask RET" (returned zero && zero.rx == 10 && zero.sent == ok.sent)
  let nonce := (List.range 8).map fun i => Prime.image ok.base.m.mem (0x11b408+i)
  let mask := 0x8001
  let owners : List Nat := [0,15]
  let d := data mask
  let advance := fun (n : Nat) (t : Enroll.S) => do
    let some u := Enroll.run ready d n t | throw (IO.userError s!"enroll {t.pc}+{n}")
    pure u
  let [wr, walk, _, _, _, rd] := ServiceResidentDma.boundaryEvents
    | throw (IO.userError "enroll events")
  let run := Enroll.Fabric.run x false ready d
  let mutate := fun (t : Enroll.S) (a : Nat) => do
    let m := t.base.m
    let mem := fun p => if p == a - a%8 then m.mem p ^^^ (256^(a%8)) else m.mem p
    let bad := {t with base := {t.base with m := {m with mem}}}
    require s!"enroll mutation {a}" (t.pc == a && (Enroll.run ready d 1 bad).isNone)
    if a == 0x11e34f then
      require "fabric mutated MOV" (run [.io wr, .cpu] (.header bad)).isNone
  let failAt := fun (t : Enroll.S) (n : Nat) => do
    let some u := Enroll.run (fun _ => 0x23) d n t | throw (IO.userError "enroll error")
    require "enroll error RET" (returned u && u.rx == t.rx && u.reads == t.reads+1 &&
      u.sent == t.sent && u.base.m.mem 0x11b808 == t.base.m.mem 0x11b808)
  let key ← advance 52 start
  mutate key 0x11e34f
  let checkCut := fun (v : Enroll.S) (pending : Bool) => do
    let state := Enroll.State.header v
    let ram := Enroll.Fabric.memory state
    require s!"fabric key pending={pending}" (Enroll.cursor state == 11 && v.reads == key.reads &&
      v.pc == (if pending then 0x11e34f else 0x11e353) &&
      Enroll.Fabric.latch state == (if pending then some (d 10) else none) &&
      ram 0xfffff == 0x5a && ram 0x11b800 == (if pending then 0xbe else d 10))
    for a in [0x11b801, 0x11b807, 0x11b808, 0x11b810, 0x11b8ff] do
      require s!"fabric dirty bank {a}" (ram a == Prime.image ok.base.m.mem a)
  let some (.header pending, [.written]) := run [.io wr, .io walk] (.header key)
    | throw (IO.userError "fabric pending walk")
  checkCut pending true
  for a in [0x103000, 0x104000, 0x105008, 0x106008] do
    require s!"fabric accessed {a}" (Enroll.Fabric.memory (.header key) a == 7 &&
      Enroll.Fabric.memory (.header pending) a == 0x27)
  for before in [true, false] do
    let q : List ServiceResidentBus.Pulse := if before then [.io wr, .cpu, .io rd]
      else [.cpu, .io wr, .io rd]
    let some (.header v, [.written, .read (.ok 0x5a)]) := run q (.header key)
      | throw (IO.userError s!"fabric MOV replies {before}")
    checkCut v false
  let fuel ← advance (173-52) key
  mutate fuel 0x11e304
  -- Three fuel bytes committed. A line error must not consume a fourth.
  let partialRow ← advance (204-173) fuel
  require "partial fuel" (partialRow.rx == 21 && partialRow.pc == 0x11e363 &&
    partialRow.base.m.mem 0x11b800 == 0x11100f0e0d0c0b0a &&
    partialRow.base.m.mem 0x11b808 == ok.base.m.mem 0x11b808 / 2^24 * 2^24 + 0x141312)
  failAt partialRow 12
  let n := 328 + 234*owners.length
  let tx ← advance (n-193-204) partialRow
  failAt tx 13
  let out ← advance 11 tx
  mutate out 0x11e39f
  let echo ← advance 71 out
  mutate echo 0x11e3ea
  let early ← advance (193-11-71-1) echo
  require "enroll one short" (early.pc == 0x11e423 && early.cx == 1000000)
  let t ← advance 1 early
  let mem := t.base.m.mem
  require "enroll handoff" (t.pc == 0x11e428 && t.cx == 1 && t.sp == 0x11af90 &&
    t.r15 == mask && t.rx == 10+16*owners.length && t.reads == ok.reads+15+16*owners.length &&
    t.sent == ok.sent ++ "READY".toUTF8.toList ++ nonce && (Enroll.run ready d 1 t).isNone)
  let some (.header stopped, [.written, .read (.ok 0x5a)]) := runOuter x ready d [wr, walk, rd] (.header t)
    | throw (IO.userError "fabric handoff IO")
  require "fabric handoff stop" (stopped.pc == 0x11e428 && stopped.rx == t.rx &&
    Enroll.Fabric.memory (.header stopped) 0xfffff == 0x5a && (run [.cpu] (.header stopped)).isNone)
  checkMask stopped
  checkOuter stopped (nonce ++ (List.range (stopped.rx-8)).map fun i => d (8+i))
  for (i,r) in [3,5,12,13,14,15].zipIdx do
    require s!"enroll spill {i}" (mem (t.sp+0x58+8*r) == ok.base.r i % 2^64)
  for a in [0x11b7f8,0x11b900,0x11b408,0x11b018] do
    require s!"enroll preserved {a}" (mem a == ok.base.m.mem a)
  let mut cursor := 10
  for owner in [:16] do
    for j in [:2] do
      let a := 0x11b800+16*owner+8*j
      let expected := if owners.contains owner then
          (List.range 8).foldr (fun k w => (d (cursor+k)).toNat + 256*w) 0
        else ok.base.m.mem a
      require s!"enroll bank {a}" (mem a == expected)
      if owners.contains owner then cursor := cursor+8

#print axioms checkEnroll

private def checkNonce (x : FormLang.Backend.X64.XSt) (e : Prime.S) (done : Hello.S) : IO Unit := do
  let s := Nonce.start (Prime.arrive x e) done
  let ready := fun _ : Nat => (0x21 : UInt8)
  let data := fun i : Nat => UInt8.ofNat (i+1)
  let word := fun t : Nonce.S => t.base.m.mem 0x11b408
  let prior := word s
  let accepted := fun t : Nonce.S => t.pc == 0x11e265 && t.rx == 8 &&
    word t == 0x0807060504030201 && t.sp == 0x11b018 && t.base.m.mem t.sp == 0x1003da
  let returned := fun t : Nonce.S => t.pc == 0x1003da && t.sp == 0x11b020 && t.ax == 0
  require "dirty nonce seed" (prior == 0xdeadbeefcafebabe)
  let cut := fun (v : Nonce.S) (i : Nat) (pending : Bool) => do
    let view := Nonce.State.intake e v
    let n := if pending then i else i+1
    require s!"nonce cut {i} pending={pending}" (Nonce.cursor view == i+1 &&
      v.reads == 8+i && view.written == n &&
      view.latch == (if pending then some (data i) else none) &&
      v.pc == (if pending then 0x11e24f else 0x11e252))
    for j in [:8] do
      let expected := if j < n then data j else (prior / 256^j).toUInt8
      require s!"nonce byte {j} after {n} stores" (view.memory (0x11b408+j) == expected)
    for a in [0x6001e0, 0x600218, 0x6003f8, 0x11b018, 0x11b019, 0x11b01a] do
      require s!"nonce frame {a}" (view.memory a == Prime.image e.mem a)
  let mut current := s
  for i in [:8] do
    -- First IN at 12, then one 14-step iteration between successive INs.
    let some input := Nonce.run ready data (if i == 0 then 12 else 13) current
      | throw (IO.userError s!"nonce IN {i}")
    cut input i true
    let some stored := Nonce.run ready data 1 input | throw (IO.userError s!"nonce MOV {i}")
    cut stored i false
    if i == 0 then
      let [wr, _, _, _, _, rd] := ServiceResidentDma.boundaryEvents
        | throw (IO.userError "boundary events")
      let run := Nonce.Shared.run x false ready data
      -- Inspect the pending latch after DMA, then move the write across MOV.
      let some (.intake p pending, [.written]) := run [.io wr] (.intake e input)
        | throw (IO.userError "shared pending write")
      cut pending i true
      require "shared pending RAM" ((Nonce.State.intake p pending).memory 0xfffff == 0x5a)
      for before in [true, false] do
        let q : List ServiceResidentBus.Pulse := if before then [.io wr, .cpu, .io rd]
          else [.cpu, .io wr, .io rd]
        let some (.intake p v, [.written, .read (.ok 0x5a)]) := run q (.intake e input)
          | throw (IO.userError s!"shared MOV replies {before}")
        cut v i false
        require s!"shared MOV RAM {before}" ((Nonce.State.intake p v).memory 0xfffff == 0x5a)
      -- Independently corrupt the store displacement and the following CMP opcode.
      for (t,a) in [(input,0x11e251),(stored,0x11e252)] do
        let m := t.base.m
        let mem := fun p => if p == a - a%8 then m.mem p ^^^ (256^(a%8)) else m.mem p
        let bad := {t with base := {t.base with m := {m with mem}}}
        require s!"nonce mutation {a}" (Nonce.run ready data 1 bad).isNone
        if a == 0x11e251 then
          require "shared mutated MOV" (run [.io wr, .cpu] (.intake e bad)).isNone
    if i == 3 then
      -- Replay only the nonce prefix through MOV 4 with a different unread tail.
      let changed := fun j => if j < 4 then data j else 0xff
      let some alt := Nonce.run ready changed (13+3*14) s | throw (IO.userError "nonce tail")
      cut alt i false
      require "nonce unread tail" (word alt == word stored)
    current := stored
  let some early := Nonce.run ready data (114-111) current | throw (IO.userError "nonce 114")
  require "nonce before endpoint" (early.pc == 0x11e263 && !early.zf)
  let some ok := Nonce.run ready data 1 early | throw (IO.userError "nonce 115")
  require "nonce ready" (accepted ok && ok.reads == 15)
  checkEnroll x ok
  require "nonce 116" (Nonce.run ready data 1 ok).isNone
  let some zero := Nonce.run ready (fun _ => 0) 117 s | throw (IO.userError "nonce 117")
  require "nonce zero" (returned zero && zero.reads == 15 && zero.rx == 8 && word zero == 0)
  let some err := Nonce.run (fun i => if i == 10 then 0x23 else 0x21) data 52 s
    | throw (IO.userError "nonce 52")
  require "nonce partial" (returned err && err.reads == 11 && err.rx == 3 &&
    word err == prior - prior%0x1000000 + 0x030201)
  let some late := Nonce.run (fun i => if i == 7 then 0x20 else 0x21) data 123 s
    | throw (IO.userError "nonce 123")
  require "nonce delayed" (accepted late && late.reads == 16)

private def checkHello (x : FormLang.Backend.X64.XSt) (e : Prime.S) : IO Unit := do
  let s := Hello.start e
  let ready := fun _ : Nat => (0x21 : UInt8)
  let greeting := "FORM16\n".toUTF8.toList
  let some early := Hello.run e.mem ready 97 s | throw (IO.userError "hello 97")
  require "hello before endpoint" (!decide (Hello.stopped early.pc))
  let some done := Hello.run e.mem ready 98 s | throw (IO.userError "hello 98")
  require "hello ready" (done.pc == 0x11e21d && done.reads == 7 && done.sent == greeting)
  let [wr, _, _, _, _, _] := ServiceResidentDma.boundaryEvents
    | throw (IO.userError "greeting events")
  let some (.intake p v, [.written]) := Nonce.Shared.run x false ready ready
      [.io wr, .cpu] (.prior (.serial e early)) | throw (IO.userError "shared greeting")
  let view := Nonce.State.intake p v
  require "shared greeting handoff" (v.pc == done.pc && v.reads == 7 && v.rx == 0 &&
    view.latch == none && view.memory 0xfffff == 0x5a && view.memory 0x11b408 == 0xbe)
  checkNonce x e done
  require "hello 99" (Hello.run e.mem ready 99 s).isNone
  let some late := Hello.run e.mem (fun i => if i == 0 then 0 else 0x21) 106 s
    | throw (IO.userError "hello 106")
  require "hello delayed" (late.pc == 0x11e21d && late.reads == 8 && late.sent == greeting)
  let some err := Hello.run e.mem (fun i => if i == 2 then 0x23 else 0x21) 36 s
    | throw (IO.userError "hello 36")
  require "hello error overrides ready" (err.pc == 0x1003da && err.sp == 0x11b020 &&
    err.ax == 0 && err.reads == 3 && err.sent == greeting.take 2)
  -- Flip bit zero of IN at 0x11e1fe, then independently of the first data byte.
  let badCode := fun a => if a == 0x11e1f8 then e.mem a ^^^ (256^6) else e.mem a
  require "hello mutated IN" (Hello.run badCode ready 4 s).isNone
  let badData := fun a => if a == 0x1007c0 then e.mem a ^^^ 1 else e.mem a
  let some changed := Hello.run badData ready 98 s | throw (IO.userError "hello data")
  require "hello mutated greeting" (changed.pc == 0x11e21d && changed.reads == 7 &&
    changed.sent == "GORM16\n".toUTF8.toList)

open ServicePilotWirePoll (Status) in
private def checkConform (data ack : Status) (rx doneRx : Nat) (record : List UInt8) : IO Unit := do
  let nonce := (List.range 8).map fun i => (i+1).toUInt8
  let header := nonce ++ [1, 0x80] ++ (List.range 32).map fun i => (10+i).toUInt8
  -- Owners 0 and 15, with an empty packet followed by "stu".
  let batch : List UInt8 := [1, 0x80, 0, 0, 3, 0, 0x73, 0x74, 0x75]
  let some plan := FormLang.Sys.KResident.Stream.predict? header [batch] [0, 0]
    | throw (IO.userError "conform prediction")
  let input := plan.input
  require "conform publication" (plan.entries.length == 2 &&
    (plan.output.drop ("FORM16\nREADY".utf8ByteSize + nonce.length)).take 35 == record)
  require "conform prefixes" (rx == header.length + batch.length && doneRx == rx + 17 &&
    Conform.overlap data 0 rx input && Conform.overlap ack 0 doneRx input)
  let change := fun (i : Nat) => input.set i (input[i]?.getD 0 ^^^ 1)
  for i in [0, 10, 42, 44, 50] do
    require s!"conform mismatch {i}" (!Conform.overlap data 0 rx (change i))
  require "conform ACK boundary" (Conform.overlap data 0 rx (change rx) &&
    !Conform.overlap ack 0 doneRx (change rx) &&
    !Conform.overlap ack 0 doneRx (change (doneRx-1)) &&
    Conform.overlap ack 0 doneRx (change doneRx))
  require "conform shifted and truncated" (Conform.overlap ack rx doneRx (input.drop rx) &&
    !Conform.overlap ack (rx+1) doneRx (input.drop rx) &&
    Conform.overlap ack 0 doneRx (input.take rx))

#print axioms checkConform

private def checkResidentFence (stage : String) (handoff cpu : FormLang.Backend.X64.XSt) : IO Unit := do
  let before := Prime.image handoff.m.mem
  let live := Prime.image cpu.m.mem
  let exterior := fun (m : BootByteWalk.Bytes) =>
    [0, 0xff000, 0xffff7, 0xffff8, 0xffffe, 0xfffff, 0x800000, 0x800007, 0x801000].all
      fun p => m p == before p
  require s!"{stage} exterior" (live 0xfffff == 0x5a && exterior live)
  let [.write dev _ _ _ _, cross, denied, rd] :=
      ServiceResidentDma.requests ServiceResidentDma.boundaryEvents
    | throw (IO.userError "fence device requests")
  -- Read before writing so a missing handoff byte cannot be masked by the probe.
  let probe := FormLang.Hardware.ServiceDma.run
    [rd, cross, denied, rd, .write dev 0 0 1 0x39, rd]
  for m in [before, live] do
    let (changed, replies) := probe m
    require s!"{stage} checked DMA" (match replies with
      | [.read (.ok 0x5a), .writeFault (.fault .permission 1),
         .read (.error (.fault .permission 1)), .read (.ok 0x5a), .written, .read (.ok 0x39)] => true
      | _ => false)
    require s!"{stage} exterior control" (!exterior changed && changed 0xfffff == 0x39 &&
      changed 0x800000 == m 0x800000 &&
      [0x100000, 0x11b400, 0x11c100, 0x600400, 0x7fffff].all fun p => changed p == m p)

#print axioms checkResidentFence

open ServicePilotWirePoll (Status) in
private def checkBootstrap (x : FormLang.Backend.X64.XSt) (t : Enroll.S)
    (status data : Status) (absent : Mask.Supply) : IO Unit := do
  let drive := Resume.drive x false status data absent
  let same := fun (c : Repeat.Channels) => c.reads == t.reads && c.rx == t.rx && c.sent == t.sent
  let serial := t.base.m.mem 0x11b400
  let some (.answer c a) := drive (56+15+2) (Resume.latch (Repeat.enter t))
    | throw (IO.userError "bootstrap bypass")
  checkResidentFence "selection" t.base a.cpu
  let bad := {a with cpu := ServiceResidentPacked.store a.cpu a.pc 0xff}
  require "bootstrap malformed" (same c && a.pc == 0x11e80a && a.cpu.r 5 == 0 &&
    Packet.count a.cpu 0 == 0 && a.cpu.r 6 == 0 && a.cpu.r 8 == 0 &&
    a.cpu.m.mem 0x11b400 == serial && (drive 1 (.answer c bad)).isNone)
  let some (.answer e z) := drive 681 (.answer c a)
    | throw (IO.userError "bootstrap publication")
  let stable := fun (u : FormLang.Backend.X64.XSt) => u.m.mem 0x11b400 == serial+1 &&
    u.m.mem 0x600400 == 0 && u.m.mem 0x6005e0 == 1 &&
    (List.range 32).all fun i => u.m.mem (0x11b800+8*i) == t.base.m.mem (0x11b800+8*i)
  checkResidentFence "publication" t.base z.cpu
  require "bootstrap published" (same e && z.pc == 0x11e848 && stable z.cpu)
  let byte := Prime.image z.cpu.m.mem
  let last := ServiceResidentPacked.base 15
  for i in [:271] do
    require "bootstrap rows" (byte (0x11c100+i) == 0 &&
      byte (last+i) == Prime.image t.base.m.mem (last+i))
  let ticket := Answer.ticket z.cpu
  let ack : Status := fun i => if i < e.rx then data i else ticket[i-e.rx]?.getD 0xff
  let some (.ack done) := Resume.wire x false status ack absent 773 (.answer e z)
    | throw (IO.userError "bootstrap ACK")
  checkResidentFence "ACK" t.base (Echo.machine done)
  require "bootstrap reply" (ticket.length == 17 && done.reads == t.reads+52 &&
    done.rx == t.rx+17 && done.sent == t.sent ++ Answer.record z.cpu &&
    done.pc == 0x11e541 && stable (Echo.machine done))
  checkConform data ack t.rx done.rx (Answer.record z.cpu)

#print axioms checkBootstrap

-- One pulse stream per outcome. The exterior write precedes mask acceptance,
-- and the matching read follows the scheduler CALL or the refusal RET.
open ServiceResidentBus in
private def checkRelay (x : FormLang.Backend.X64.XSt) : IO Unit := do
  let [wr, _, _, _, _, rd] := ServiceResidentDma.boundaryEvents
    | throw (IO.userError "relay events")
  let nonce := (List.range 8).map fun i => (i+1).toUInt8
  let sent := "FORM16\nREADY".toUTF8.toList ++ nonce
  let data := fun i : Nat =>
    if i < 8 then nonce[i]!
    else if i == 8 || i == 42 then 1
    else if i == 9 || i == 43 then 0x80
    else if i < 42 then i.toUInt8 else relayPacket[i-44]?.getD 0xff
  let header := 1419 + 98 + 115 + (328 + 234*2)
  let mask := 36
  let packet := 119 + 34*2 + 2 + 15*3
  let finalPoll := 3 + (34+2+5) + 14*7 + 6 + 11 + 6 + 13 + 2*15 + 2
  let last := 0x11c100 + 15*271
  let flag := 0x600400 + 15*32
  let absent : Mask.Supply := fun _ => none
  for accept in [true, false] do
    let status := fun i : Nat => if !accept && i == 70 then (0x23 : UInt8) else 0x21
    let tail := if accept then packet else finalPoll + 5 + 9
    let q : List Pulse := List.replicate header .cpu ++ [.io wr] ++
      List.replicate (mask+tail) .cpu ++ [.io rd]
    require s!"relay ticks {accept}" (ticks q == if accept then 2698 else 2688)
    let some (v, [.written, .read (.ok 0x5a)]) := Relay.execute x false status data absent q
      | throw (IO.userError s!"relay execution {accept}")
    let t ← match v with
      | .active t => do
        require "relay probe" (accept && t.pc == 0x11ec40 && t.sp == 0x11af88 &&
          t.base.m.mem t.sp == 0x11e550 && (Relay.step x false status data absent v).isNone)
        checkBootstrap x t status data absent
        pure t
      | .scrub t w => do
        require "relay RET" (!accept && t.pc == 0x1003da && w.pc == t.pc &&
          t.sp == 0x11b020 && t.ax == 0 && w.stores.isEmpty && w.probes.isEmpty)
        pure t
      | _ => throw (IO.userError "relay before handoff")
    let m := t.base.m.mem
    let byte := Prime.image m
    require s!"relay UART {accept}" (t.reads == 71 && t.rx == (if accept then 51 else 50) &&
      t.sent == sent && (Relay.latch v).isNone)
    require s!"relay rows {accept}" (m 0x600400 == 1 && byte 0x11c100 == 1 &&
      m flag == (if accept then 1 else 0) && byte last == (if accept then 1 else 0) &&
      byte (last+1) == 3 && byte (last+2) == 0 && byte (last+3) == 0x73 &&
      byte (last+4) == 0x74 && byte (last+5) == (if accept then 0x75 else Prime.image x.m.mem (last+5)))

#print axioms checkRelay

open FormLang.Sys.KResident in
open ServiceResident.Grant.Restart in
private def checkFulfill : IO Unit := do
  -- test_review.py FIRST: owner zero, epoch zero, increment 8, one fuel.
  let word := putLE 8
  let account := word 0 ++ word 3
  let header := word 93 ++ [1, 0] ++ account
  let initial := account ++ [0]
  let some (h, book) := Review.start? header initial
    | throw (IO.userError "fulfill declaration")
  require "fulfill forged declaration" (Review.start? header (initial.set 8 4)).isNone
  let batch : List UInt8 := [1, 0, 13, 0] ++ word 0 ++ [0, 8, 1, 0, 1]
  let retained : List UInt8 := [1, 0, 13, 0] ++ List.replicate 8 0 ++ [0, 8, 1, 0, 1]
  let post := word 1 ++ word 2
  let row := post ++ [1] ++ word (2^63 - 9) ++ word 7000000000
  let confirm := Review.confirm? h h.start book batch
  let some (_, true) := confirm retained row | throw (IO.userError "fulfill payment")
  require "fulfill forged credit" (confirm retained (row.set 25 1)).isNone
  require "fulfill altered copy" (confirm (retained.set 13 9) row).isNone
  let some plan := Stream.predict? header [batch] [0, 0]
    | throw (IO.userError "fulfill prediction")
  let ack := word 93 ++ word 1 ++ [0]
  let input := header ++ batch ++ ack ++ [0, 0]
  let output := "FORM16\nREADY".toUTF8.toList ++ word 93 ++ ack ++ [3, 9] ++ post ++
    "NEXT".toUTF8.toList ++ word 1 ++ "DONE".toUTF8.toList ++ word 1
  require "fulfill ACK STOP DONE" (plan.entries.length == 1 && plan.input == input &&
    plan.output == output)
  -- Fresh forecasts repeat. Neither forecast witnesses an actual boot.
  let some fresh := Stream.predict? header [batch] [0, 0]
    | throw (IO.userError "fulfill fresh prediction")
  require "repeat forecast" (fresh.input == plan.input && fresh.output == plan.output)
  -- The supervisor supplies slot zero and the serialized starting snapshot.
  let seed : Rate.Snapshot := ⟨⟨0,3⟩,none⟩
  let spent : Rate.Snapshot := ⟨⟨1,2⟩,some ⟨-9,7000000000⟩⟩
  let v : Visit := ⟨0,header,initial,[⟨batch,retained,row⟩]⟩
  require "paid restart" ((replay 93 seed [.boot v]).any (same spent))
  require "restart rollback" ((replay 93 seed [.boot v,.boot v]).isNone &&
    (replay 93 spent [.boot v]).isNone)
  require "restart absent slot" (replay 93 seed [.boot {v with slot := 1}]).isNone
  let next : Visit := ⟨0,word 94 ++ [1,0] ++ post,row,[]⟩
  require "restart preserves paid snapshot" ((replay 93 seed [.boot v,.boot next]).any (same spent))
  -- Synthetic receive cuts: losing the ACK does not undo an issued charge.
  for rx in [input, header ++ batch] do
    require "paid receive ledger" ((ServiceResident.Charge.ledger rx).map
      (fun e => (e.frame.owner, e.charge, e.post.epoch, e.post.fuel)) == [(0,1,1,2)])
  let agrees := fun (tape : List UInt8) =>
    Conform.overlap (fun i => tape[i]?.getD 0xff) 0 input.length plan.input
  require "fulfill changed ACK" (!agrees (input.set (header.length + batch.length) 92))
  require "fulfill changed STOP" (!agrees (input.set (input.length - 1) 1))
  require "fulfill unread suffix" (agrees (input ++ [0xaa, 0xbb]))

#print axioms checkFulfill

-- Fixed 64-bit projection only. Keep the reached gate registers and cleared flag.
private def checkPacket (base : FormLang.Backend.X64.XSt) (owner : Nat) : IO Unit := do
  let p := 0x11c100 + 271*owner
  let store := ServiceResidentPacked.store
  let seed := store (store (base.setM 0x11b400 42) (p-1) 0xa5) (p+271) 0x5a
  let put16 := fun x a (v : Nat) => store (store x a v.toUInt8) (a+1) (v/256).toUInt8
  let packet := fun total body mode =>
    store (put16 (put16 (store seed p 1) (p+1) total) (p+13) body) (p+11) mode
  let cut := fun (x : FormLang.Backend.X64.XSt) (n pc : Nat) => do
    let some t := Packet.run n (Packet.entry x) | throw (IO.userError s!"packet run {n}")
    let y := t.cpu
    require s!"packet exit {owner} at {n}" (t.pc == pc && (Packet.step t).isNone)
    require s!"packet memory {owner} at {n}" (y.m.mem 0x11b400 == x.m.mem 0x11b400 &&
      y.m.mem (0x600400 + 32*owner) == 0 && Prime.image y.m.mem (p-1) == 0xa5 &&
      Prime.image y.m.mem (p+271) == 0x5a)
    for i in [(p-1)/8 : (p+14)/8+1] do
      require s!"packet header {i}" (y.m.mem (8*i) == x.m.mem (8*i))
    pure y
  let good := packet 268 256 1
  let _ ← cut (good.setM 0x11b400 (2^64-1)) 2 0x11e77c
  for (n, bad) in [(7, store good p 2), (15, packet 11 0 0), (15, packet 269 257 1),
      (24, packet 268 255 1), (27, packet 268 256 2)] do
    let _ ← cut bad n 0x11e805
  for body in [0, 256] do
    for mode in [0, 1] do
      let y ← cut (packet (12+body) body mode.toUInt8) 27 0x11e63a
      require s!"packet accepted {owner} {body} {mode}" (y.r 1 == p+3 &&
        y.r 10 == body && y.r 11 == body && y.r 8 == mode)
  for (n, pc) in [(1, 0x11e5ad), (5, 0x11e5c4), (8, 0x11e5d5), (17, 0x11e601),
      (25, 0x11e62b)] do
    let bad := store good pc 0xff
    require s!"packet mutation {pc}" (Packet.run n (Packet.entry bad)).isNone

#print axioms checkPacket

private def payload (k : Nat) := (0xff + 131*k) % 256

-- Fixed live-RAM projection, starting at the actual debit edge.
private def checkTransfer (gate s : Gate.S) (len : Nat) : IO Unit := do
  let total := if len == 0 then 12 else 13 + 5*len
  let k := len/2
  let cut := if len == 0 then 2 else 3 + 5*k
  -- Cross the debit boundary without injecting the expected next PC.
  let some mid := Transfer.drive (127+cut) gate | throw (IO.userError "transfer prefix")
  require s!"transfer cut {len}" (mid.pc == (if len == 0 then 0x11e6e8 else 0x11e6d2) &&
    mid.cpu.m.mem (0x11b900 + 8*k) == 0xdead)
  for i in [:k] do
    require s!"transfer prefix {i}" (mid.cpu.m.mem (0x11b900 + 8*i) == payload i)
  let some call := Transfer.run (total-cut-1) mid | throw (IO.userError "transfer suffix")
  let some t := Transfer.advance call | throw (IO.userError "transfer call")
  let y := t.cpu
  require s!"transfer entry {len}" (call.pc == 0x11e70e && t.pc == 0x10040f &&
    (Transfer.step t).isNone && (Transfer.advance t).isNone && y.r 4 == 0x11af88 && y.m.mem 0x11af88 == 0x11e713 &&
    y.r 7 == 0xe5 && y.r 6 == 0x11b900/8 && y.r 1 == len && y.r 2 == len &&
    y.m.mem 0x11afa8 == 0x11b900/8 && y.m.mem 0x11afb0 == 0x0011223344556677 &&
    y.m.mem 0x11afb8 == 0 && y.m.mem 0x11c100 == s.cpu.m.mem 0x11c100)
  for i in [:256] do
    require s!"transfer array {len}/{i}" (y.m.mem (0x11b900 + 8*i) ==
      (if i < len then payload i else 0xdead))
  if len == 3 then
    let some store := Transfer.step mid | throw (IO.userError "transfer load")
    for edge in [mid, store, call] do
      let bad := ServiceResidentPacked.store edge.cpu edge.pc 0xff
      require s!"transfer mutation {edge.pc}" ((Transfer.fetch bad.m.mem edge.pc).isNone &&
        (Transfer.step {edge with cpu := bad}).isNone)

#print axioms checkTransfer

-- All inputs, including the poisoned stack and destination, precede Gate.entry.
private def checkIssue (ready : FormLang.Backend.X64.XSt) (owner : Nat) : IO Unit := do
  let put := ServiceResidentPacked.store
  let p := 0x11c100 + 271*owner
  let bank := 0x11b800 + 16*owner
  let other := 0x11b800 + 16*(15-owner)
  let epoch := 0xfedcba9887e5c3a1
  let seed := ((ready.set 4 0x11af90).setM 0x11af98 0xaaaa).setM 0x11afa0 0xbbbb
  let seed := put (put (put seed (p+1) 15) (p+13) 3) (p+11) 0
  let ticket := fun (v : Nat) => (List.range 8).foldl (fun x i =>
    put x (p+3+i) (v >>> (8*i)).toUInt8) seed
  let paid := ticket epoch
  let low := paid.setM (bank+8) 2
  let check := fun (x : FormLang.Backend.X64.XSt) (len initial n next fuel status : Nat) => do
    let gate := Gate.entry (x.setM bank initial)
    let some s := Packet.drive 44 gate
      | throw (IO.userError s!"issue packet {owner}/{n}")
    let some r := Issue.run 69 s | throw (IO.userError "issue restore")
    let z := r.cpu
    require s!"issue restored {owner}/{n}" (s.pc == 0x11e63a && r.pc == 0x11e682 &&
      z.r 1 == p+3 && z.r 2 == owner && z.r 4 == 0x11af90 && z.r 6 == 1 &&
      z.r 8 == s.cpu.r 8 && z.r 9 == 0 && z.r 11 == len && z.r 13 == x.r 13 &&
      z.m.mem 0x11af98 == 0 && z.m.mem 0x11afa0 == owner)
    let some u := Issue.run ((min n 82)-69) r | throw (IO.userError s!"issue run {n}")
    let some t := Issue.run (n-82) u | throw (IO.userError "issue final store")
    let y := t.cpu
    require s!"issue result {owner}/{n}" (t.pc == (if n == 83 then 0x11e6cb else 0x11e80a) &&
      (Issue.step t).isNone && y.r 6 == status && y.r 8 == 0 &&
      y.m.mem bank == next && y.m.mem (bank+8) == fuel &&
      y.m.mem other == x.m.mem other && y.m.mem (other+8) == x.m.mem (other+8))
    if n == 83 then
      require "issue epoch before debit" (u.pc == 0x11e6c4 && u.cpu.m.mem bank == next &&
        u.cpu.m.mem (bank+8) == len+14 && y.r 0 == next)
      checkTransfer gate t len
    else
      let some early := Transfer.drive (44+n) gate | throw (IO.userError "transfer early")
      require s!"transfer skip {owner}/{n}" (early.pc == 0x11e80a &&
        (Transfer.advance early).isNone && early.cpu.m.mem bank == next &&
        early.cpu.m.mem (bank+8) == fuel && early.cpu.r 6 == status)
  for len in [3, 0, 256] do
    let put16 := fun x a (v : Nat) => put (put x a v.toUInt8) (a+1) (v/256).toUInt8
    let x := put (put16 (put16 paid (p+1) (12+len)) (p+13) len) (p+12) 0xe5
    let x := ((x.setM 0x11afa8 1).setM 0x11afb0 0xff11223344556677).setM 0x11afb8 2
    -- Pack only intersecting qwords on demand, preserving partial header cells.
    let mem : Prime.Mem := fun a =>
      if 0x11b900 ≤ a && a < 0x11c100 then 0xdead
      else if p+15 < a+8 && a < p+15+len then
        (List.range 8).foldl (fun acc j =>
          let b := if p+15 ≤ a+j && a+j < p+15+len then payload (a+j-(p+15))
            else (Prime.image x.m.mem (a+j)).toNat
          acc + b * 256^j) 0
      else x.m.mem a
    let input := {x with m := {x.m with mem}}
    check (input.setM (bank+8) (len+14)) len epoch 83 (epoch+1) 14 14
  check (put low (p+11) 1) 3 epoch 80 (epoch+1) 2 1
  check low 3 (epoch+1) 76 (epoch+1) 2 0
  check ((ticket (2^64-1)).setM (bank+8) 17) 3 (2^64-1) 73 (2^64-1) 17 0
  check low 3 epoch 81 epoch 2 0
  -- Corrupt the OR opcode, loop displacement, bank compare and final store.
  for (pc, offset) in [(0x11e663,1), (0x11e66a,1), (0x11e690,1), (0x11e6c4,1)] do
    let bad := put paid (pc+offset) 0xff
    require s!"issue mutation {pc}" (Issue.fetch bad.m.mem pc).isNone

#print axioms checkIssue

-- Development guest projection only. Prepare post-RET inputs over loaded text,
-- without assuming that the native scheduler can produce these returns.
private def checkGate (base : FormLang.Backend.X64.XSt) : IO Unit := do
  let cut := fun (x : FormLang.Backend.X64.XSt) (n pc : Nat) => do
    let some t := Gate.run n (Gate.entry x) | throw (IO.userError s!"gate run {n}")
    require s!"gate cut {n}" (t.pc == pc && t.cpu.r 13 == x.r 13)
    if pc != 0x11e5a1 then
      require s!"gate exit {pc}" (Gate.step t).isNone
    -- Compare the full ready table plus one word on either side.
    for i in [0:66] do
      let a := 0x6003f8 + 8*i
      let expected := if n == 17 && a == 0x600200 + 8*x.m.mem 0x6001e0 then 0 else x.m.mem a
      require s!"gate memory {n} at {a}" (t.cpu.m.mem a == expected)
    pure t.cpu
  for owner in [0, 15] do
    let row := 64 + 4*owner
    let flag := 0x600400 + 32*owner
    let mask := 0xdeadbeef0000 + 2^owner
    let x := (((base.set 0 1).set 13 mask).setM 0x6001e0 row).setM flag 1
    for (n, pc) in [(16, 0x11e5a1), (17, 0x11e5ad)] do
      let y ← cut x n pc
      require s!"gate owner {owner} at {n}" (y.r 5 == owner && y.r 0 == row &&
        y.r 2 == row+64 && y.r 9 == 0 && y.m.mem flag == 17-n)
      if n == 17 then checkPacket y owner
    -- Load the packet *before* the scheduler return and drive solely by PC.
    -- Tick 17 must commit the clear and immediately enable the packet fetch.
    let put := ServiceResidentPacked.store
    let p := 0x11c100 + 271*owner
    let ready := put (put (put (put (put (put (x.setM 0x11b400 42) p 1) (p+1) 12)
      (p+2) 0) (p+11) 1) (p+13) 0) (p+14) 0
    checkIssue ready owner
    for (n, pc) in [(16, 0x11e5a1), (17, 0x11e5ad), (19, 0x11e5bb), (44, 0x11e63a)] do
      let some t := Packet.drive n (Gate.entry ready) | throw (IO.userError s!"linked packet {n}")
      require s!"linked packet {n} at {owner}" (t.pc == pc && t.cpu.r 5 == owner &&
        t.cpu.m.mem flag == (if n < 17 then 1 else 0) && t.cpu.m.mem 0x11b400 == 42 &&
        (n != 44 || (t.cpu.r 1 == p+3 && t.cpu.r 8 == 1 && t.cpu.r 11 == 0)))
    require "linked packet end" (Packet.drive 45 (Gate.entry ready)).isNone
    let short := put ready (p+1) 11
    let some bad := Packet.drive 32 (Gate.entry short) | throw (IO.userError "short packet")
    require "linked packet rejection" (bad.pc == 0x11e805 && bad.cpu.m.mem flag == 0 &&
      (Packet.advance bad).isNone)
    let changed := put ready 0x11e5ad 0xff
    require "linked packet mutation at handoff" ((Packet.drive 17 (Gate.entry changed)).isSome &&
      (Packet.drive 18 (Gate.entry changed)).isNone)
    for (n, bad) in [(2, x.set 0 0), (6, x.setM 0x6001e0 63), (6, x.setM 0x6001e0 128),
        (9, x.setM 0x6001e0 (row+1)), (13, x.set 13 (mask - 2^owner + 2^(15-owner))),
        (16, x.setM flag 2)] do
      let _ ← cut bad n 0x11e77c
    for (n, pc) in [(2, 0x11e554), (3, 0x11e55a), (15, 0x11e592), (17, 0x11e5a1)] do
      let bad := ServiceResidentPacked.store x pc 0xff
      require s!"gate mutation {pc}" (Gate.run n (Gate.entry bad)).isNone

#print axioms checkGate

-- Compute the two snapshots in the IO block, not inside a partially
-- applied reader. Live writes (including mutations) shadow these words.
private def cachedWords (m : Prime.Mem) (p : Nat) (ws : Array Nat) (a : Nat) : Nat :=
  if p ≤ a ∧ a < p+128 ∧ (a-p)%8 = 0 then ws[(a-p)/8]! else m a

private theorem cachedWords_eq (m : Prime.Mem) (p : Nat) :
    cachedWords m p (Array.ofFn fun i : Fin 16 => m (p+8*i.val)) = m := by
  funext a
  unfold cachedWords
  split
  · rw [getElem!_pos _ _ (by simp; omega), Array.getElem_ofFn]
    change m (p+8*((a-p)/8)) = m a
    rw [show p+8*((a-p)/8) = a by omega]
  · rfl

#print axioms cachedWords_eq

-- Synthetic post-guest state in the fixed 64-bit projection.
private def checkReclaim (base : FormLang.Backend.X64.XSt) : IO Unit := do
  let sp := 0x11af90
  let data := 0x11b900
  let poison := 0xdeadbeefcafebabe
  let left := Array.ofFn (fun i : Fin 16 => base.m.mem (0x1006c0+8*i.val))
  let withLeft := cachedWords base.m.mem 0x1006c0 left
  let right := Array.ofFn (fun i : Fin 16 => withLeft (0x11e710+8*i.val))
  let code := cachedWords withLeft 0x11e710 right
  let mem := fun a => if data ≤ a && a < data+2048 then poison else code a
  let x := {base with m := {base.m with
    mem := ServicePilotIretReady.view mem
    cr3 := base.m.mem 0x109008}}
  let x := (((x.set 4 sp).set 0 1).set 2 0x42).set 14 0x1234000000ab
  let x := ((x.setM (sp+24) (data/8)).setM (sp+40) 0).set 9 17
  let x := ServiceResidentPacked.store x (sp+39) 0x5a
  let x := (x.setM (data-8) 0xfeed).setM (data+2048) 0xbeef
  -- Synthetic post-call cut only, with a dirty last owner byte.
  let owner := ServiceResidentPacked.base 15
  let x := ServiceResidentPacked.store (x.set 5 15) (owner+270) 0xa5
  let [wr, cross, _, rd] := ServiceResidentDma.requests ServiceResidentDma.boundaryEvents
    | throw (IO.userError "reclaim boundary requests")
  let some (pc, live, replies) := Burst.run [.io wr, .io cross, .io rd] 0x11e713 x
    | throw (IO.userError "reclaim burst")
  require "reclaim replies" (match replies with
    | [.written, .writeFault (.fault .permission 1), .read (.ok 0x5a)] => true
    | _ => false)
  let fresh := fun (y : FormLang.Backend.X64.XSt) => ServicePilotLiveDecode.bytes y 0xfffff == 0x5a
  let regs := fun (y : FormLang.Backend.X64.XSt) => (List.range 16).map y.m.reg
  let slots := [sp+24,sp+32,sp+40,data,data+2040,0x100000,0x103001,0x11b400]
  require "reclaim live not stale" (!fresh x && fresh live && pc == 0x11e713 &&
    live.m.cpl == x.m.cpl && live.m.cr3 == x.m.cr3 && regs live == regs x &&
    slots.map live.m.mem == slots.map x.m.mem)
  let start : Gate.S := ⟨pc, ServiceResidentReset.prime live⟩
  let cut := fun (s : Gate.S) (n pc : Nat) => do
    let some t := Reclaim.drive n s | throw (IO.userError s!"reclaim {s.pc} + {n}")
    require s!"reclaim exterior {t.pc}" (fresh t.cpu)
    require s!"reclaim expected {pc}, got {t.pc}" (t.pc == pc)
    pure t
  let mutate := fun (s : Gate.S) (next : Nat) => do
    let bad := {s with cpu := ServiceResidentPacked.store s.cpu s.pc 0xff}
    require s!"reclaim mutation {s.pc}" ((Reclaim.advance bad).map (·.pc) != some next)
  let call ← cut start 4 0x11e727
  mutate call 0x1006c0
  let entry ← cut call 1 0x1006c0
  require "reclaim CALL" (entry.cpu.r 4 == sp-8 && entry.cpu.m.mem (sp-8) == 0x11e72c &&
    entry.cpu.r 7 == data/8 && entry.cpu.r 6 == 256)
  -- Fourteen instructions precede the first store. Each iteration costs eleven.
  let first ← cut entry 14 0x1006fd
  require "reclaim first pending" (first.cpu.m.mem data == poison &&
    (Reclaim.bodyFetch first).map Prod.snd == some 3)
  mutate first 0x100700
  let one ← cut first 1 0x100700
  require "reclaim first written" (one.cpu.m.mem data == 0 && one.cpu.m.mem (data+8) == poison)
  let last ← cut one (255*11-1) 0x1006fd
  require "reclaim last pending" (last.cpu.m.mem (data+2040) == poison)
  let cleared ← cut last 1 0x100700
  require "reclaim last written" (cleared.cpu.m.mem (data+2040) == 0)
  let ret ← cut cleared 15 0x100723 -- tick 2840
  require "reclaim RET pending" (ret.cpu.r 4 == sp-8 && ret.cpu.m.mem (sp-8) == 0x11e72c)
  mutate ret 0x11e72c
  let _ ← cut {ret with cpu := ret.cpu.setM (sp-8) 0x11e450} 1 0x11e450
  let back ← cut ret 1 0x11e72c
  require "reclaim popped" (back.cpu.r 4 == sp)
  let scan ← cut back 5 0x11e771
  require "reclaim reload" (scan.cpu.r 0 == 1 && scan.cpu.r 2 == 0x42 &&
    scan.cpu.r 8 == 0x5a && scan.cpu.r 9 == 0)
  mutate scan 0x11e77a
  let pending ← cut scan 1279 0x11e76b
  let done ← cut pending 1 0x11ea01
  require "reclaim clean exit" (done.cpu.r 9 == 256 && (Reclaim.advance done).isNone &&
    done.cpu.m.mem (data-8) == 0xfeed && done.cpu.m.mem (data+2048) == 0xbeef)
  for i in [0:256] do
    require s!"reclaim word {i}" (done.cpu.m.mem (data+8*i) == 0)
  -- Use the reset's actual reloaded pair, including the nonzero scratch byte.
  let some join := Answer.run 9 done | throw (IO.userError "reset to answer")
  require "reloaded answer" (join.pc == 0x11e80a && join.cpu.r 6 == 3 &&
    join.cpu.r 8 == 0x42 && join.cpu.r 5 == done.cpu.r 5)
  -- Synthetic caller sentinel at an unaligned table key, not a guest trace.
  let old := (base.setM 0x103001 poison).m.mem
  let drive := Resume.drive base false (fun _ => 0) (fun _ => 0) (fun _ => none)
  let some (.answer c entry) := drive 1 (.reset ⟨7,23,[0xaa]⟩ old pending)
    | throw (IO.userError "resume reset exit")
  require "resume stale caller rejected" (!fresh {entry.cpu with m := {entry.cpu.m with mem := old}})
  require "resume raw caller" (entry.pc == 0x11ea01 && fresh entry.cpu &&
    old 0xffff8 != entry.cpu.m.mem 0xffff8 && regs entry.cpu == regs done.cpu && done.cpu.m.mem 0x103001 != poison &&
    entry.cpu.m.mem 0x103001 == poison && entry.cpu.m.mem 0x103008 == done.cpu.m.mem 0x103001 &&
    entry.cpu.m.mem (data+2040) == 0)
  let some (.answer io next) := drive 9 (.answer c entry)
    | throw (IO.userError "resume reset response")
  require "resume reset answer" (next.pc == join.pc && next.cpu.r 6 == 3 && next.cpu.r 8 == 0x42 &&
    next.cpu.m.mem 0x103001 == poison && io.reads == 7 && io.rx == 23 && io.sent == [0xaa])
  require "resume live join" (fresh next.cpu && regs next.cpu == regs join.cpu && next.cpu.r 5 == 15)
  let some (.answer d pre) := drive 680 (.answer io next)
    | throw (IO.userError "resume reset scrub")
  let serial := x.m.mem 0x11b400
  require "resume reset pending" (pre.pc == 0x11e840 && fresh pre.cpu && pre.cpu.m.mem 0x11b400 == serial &&
    ServicePilotLiveDecode.bytes next.cpu (owner+270) == 0xa5)
  let some (.answer e pub) := drive 1 (.answer d pre)
    | throw (IO.userError "resume reset publication")
  require "resume reset published" (pub.pc == 0x11e848 && fresh pub.cpu &&
    pub.cpu.m.mem 0x11b400 == (serial+1)%2^64 && pub.cpu.r 5 == 15 &&
    pub.cpu.r 6 == 3 && pub.cpu.r 8 == 0x42 && pub.cpu.m.mem 0x103001 == poison &&
    e.reads == 7 && e.rx == 23 && e.sent == [0xaa] && (drive 1 (.answer e pub)).isNone)
  for i in [:271] do
    require "resume reset owner" (ServicePilotLiveDecode.bytes pub.cpu (owner+i) == 0)
  -- Fault injections at scan entry only, not claimed reachable from the guest.
  for i in [0, 127, 255] do
    let dirty := {scan with cpu := scan.cpu.setM (data+8*i) (2^63)}
    let before ← cut dirty (5*i+3) 0x11e77f
    let refused ← cut before 1 0x11e450
    require s!"reclaim refusal {i}" (refused.cpu.r 9 == i && refused.cpu.r 1 == 0xab &&
      (Reclaim.advance refused).isNone)

#print axioms checkReclaim

-- Fixed 64-bit sequential projection only, not hardware timing or C reachability.
open ServicePilotWirePoll (Status) in
private def checkEcho (t : Transmit.S) : IO Unit := do
  let rx := 23
  let start := Echo.initial (Transmit.machine t) t.reads rx t.sent
  let owner := start.bp
  let ack := (t.sent.drop 2).take 17
  let data : Status := fun i => if i < rx then 0xff else ack[i-rx]?.getD 0xff
  let ready : Status := fun i => if i < t.reads then 3 else 1
  let cut := fun st d n (s : Echo.S) => do
    let some u := Echo.run st d n s | throw (IO.userError s!"ACK stopped from {s.pc} +{n}")
    pure u
  let terminal := fun (s : Echo.S) pc polls bytes => do
    require s!"ACK {pc}/{polls}/{bytes} got {s.pc}/{s.reads}/{s.rx}" (s.pc == pc &&
      s.reads == t.reads + polls && s.rx == rx + bytes && s.sent == t.sent &&
      (pc != 0x11e77c || s.mask == start.mask) &&
      s.sp == 0x11af90 && s.bp == owner && s.r12 == 0x3f8 && (Echo.step ready data s).isNone)
  let success := fun (s : Echo.S) quiet => do
    terminal s (if owner == 0 then 0x11eb05 else 0x11e541) (17+quiet) 17
    let m := s.base.m.mem
    require "ACK mask and spills" (s.mask == (if owner == 0 then 0 else 2) &&
      m 0x11af88 == 0x11eadd && m 0x11af70 == owner && m 0x11af78 == 0x3f8)
    require "ACK packed fields" (m 0x11afd0 == start.base.m.mem 0x11b408 &&
      m 0x11afd8 == start.base.m.mem 0x11b400 &&
      m 0x11afc8 == 0xa5a5a5a500a5a5a5 + owner*2^24)
  -- Resume inside the first call with its actual return address on the stack.
  let called ← cut ready data 120 start
  require "ACK call" (called.pc == 0x11e0c0 && called.sp == 0x11af88 &&
    called.base.m.mem 0x11af88 == 0x11eab2)
  success (← cut ready data 164 called) 0
  -- One quiet inline poll, two on the first helper byte and one on the owner.
  let delayed : Status := fun i => if [0,9,10,19].contains (i-t.reads) then 0 else ready i
  success (← cut delayed data (284+4*8+2*3) start) 4
  for (offset,n,bytes) in [(0,117,8),(8,243,16),(16,278,17)] do
    let wrong := fun i => if i == rx+offset then data i ^^^ 1 else data i
    terminal (← cut ready wrong n start) 0x11e77c bytes bytes
  for (bytes,n) in [(0,5),(8,129),(16,256)] do
    let poll ← cut ready data n start
    for err in [2,0x11] do
      terminal (← cut (fun _ => err) data (if bytes == 0 then 4 else 10) poll)
        0x11e77c (bytes+1) bytes
    -- Reach DEC through the quiet path, then substitute the last remaining try.
    let dec ← cut (fun _ => 0) data (if bytes == 0 then 5 else 8) poll
    terminal (← cut ready data (if bytes == 0 then 2 else 9) {dec with cx := 1})
      0x11e77c (bytes+1) bytes
  let mut s := start
  for n in [0:284] do
    require s!"ACK permit at {n}" (s.mask ==
      (if n < 283 then start.mask else if owner == 0 then 0 else 2))
    if [0,5,15,115,119,120,129,137,237,241,246,276,282,283].contains n then
      let bad := ServiceResidentPacked.store s.base s.pc 0xff
      require s!"ACK mutation {s.pc}" (Echo.step ready data {s with base := bad}).isNone
    s ← cut ready data 1 s
  success s 0

#print axioms checkEcho

-- Fixed 64-bit synthetic projection from the drained caller, not C or hardware reachability.
private def checkNotify (u : FormLang.Backend.X64.XSt) (reads rx : Nat) (sent : List UInt8) : IO Unit := do
  let s := Notify.entry u reads rx sent
  let count := u.m.mem 0x11b400
  let bytes := "NEXT".toUTF8.toList ++ FormLang.Sys.KResident.putLE 8 count
  let ready : ServicePilotWirePoll.Status := fun _ => 0x21
  let cut := fun st n (v : Enroll.S) => do
    let some t := Notify.run st n v | throw (IO.userError s!"NEXT stopped {v.pc}+{n}")
    pure t
  let finish := fun st n polls (v : Enroll.S) (out : List UInt8) => do
    let t ← cut st n v
    require s!"NEXT success {n}" (t.pc == 0x11e428 && t.cx == 1 && t.bp == 0x11afce &&
      t.reads == reads+polls && t.rx == rx && t.sent == sent ++ out && (Notify.step st t).isNone)
    pure t
  let t ← finish ready 173 12 s bytes
  let some low := Mask.run ready (fun i => if i == rx then 1 else 0xff) 9 t
    | throw (IO.userError "NEXT mask resume")
  require "NEXT mask IN" (low.pc == 0x11e497 && low.ax.toUInt8 == 1 && low.rx == rx+1 &&
    low.reads == reads+13 && low.sent == t.sent)
  for i in [0,7] do
    let inject := fun b j => if j == reads+i then b else ready j
    let _ ← finish (inject 0) 181 13 s bytes
    let poll ← cut ready (3+14*i+(if i == 0 then 0 else 1)) s
    require "NEXT poll" (poll.pc == (if i == 0 then 0x11eb45 else 0x11ebe5) && poll.di == 1000000)
    let refused ← cut (inject 0x23) 5 poll
    let exhausted ← cut (fun _ => 0) 8 {poll with di := 1}
    for v in [refused,exhausted] do
      require s!"NEXT refusal {i}" (v.pc == 0x11e450 && v.cx == 0 && v.reads == reads+i+1 &&
        v.rx == rx && v.sent == sent ++ bytes.take i && (Notify.step ready v).isNone)
  for bad in [{s with bx := 0}, {s with r12 := 0},
      {s with base := ServiceResidentPacked.store u 0x11ebe5 0xff}] do
    require "NEXT opcode/port" (Notify.run ready 173 bad).isNone
  let changed := ServiceResidentPacked.store u 0x1007d3 0x21
  let _ ← finish ready 173 12 {s with base := changed} (0x21 :: bytes.drop 1)

#print axioms checkNotify

private def checkAdvance (z : Echo.S) (start : Advance.State)
    (drive : Nat → Advance.Phase → Option Advance.Phase) : IO Unit := do
  let idle := z.bp == 0
  let calls := if idle then 4 else 3
  let ret := if idle then 0x11eb19 else 0x11e550
  let probes := if idle then 16 else 2
  let cut := fun n (s : Advance.State) => do
    let some (.scan a t) := drive n (.scan z s) | throw (IO.userError s!"advance stopped +{n}")
    require "advance retained ACK" (a.reads == z.reads && a.rx == z.rx && a.sent == z.sent)
    pure t
  let entry ← cut calls start
  let .native 0 x := entry | throw (IO.userError "advance CALL")
  require "advance frame" (x.r 4 == 0x11af88 && x.m.mem (x.r 4) == ret &&
    x.r 13 == z.mask && x.r 14 == 0 && x.r 6 == 64 && x.r 7 == 16)
  let pending ← cut (22+16*probes) entry
  let .native _ y := pending | throw (IO.userError "advance RET pending")
  require "advance stack" (y.r 4 == x.r 4 && y.m.mem (y.r 4) == ret)
  let resumed ← cut 1 pending
  require "advance RET" (resumed.cpu.r 4 == z.sp && match resumed with
    | .caller s => idle && s.pc == ret
    | .gate s => !idle && s.pc == ret && s.cpu.m.mem 0x600420 == 1
    | _ => false)
  let elapsed := 773 + calls + (22+16*probes) + 1
  let total := if idle then 1059 else 848
  let mut before := resumed
  for _ in [elapsed:total-1] do
    before ← cut 1 before
    require "advance not final" (match before with
      | .caller s => idle && s.pc != 0x11eb26
      | .gate s => !idle && s.pc != 0x11e5ad && s.cpu.m.mem 0x600420 == 1
      | _ => false)
  let done ← cut 1 before
  let u := done.cpu
  require "advance terminal" ((drive 1 (.scan z done)).isNone && (Advance.run 1 done).isNone && u.r 4 == z.sp &&
    u.r 13 == z.mask && u.m.mem 0x11af98 == (if idle then 0xabcdef1200000000 else 0xabcdef12ffffffff) &&
    u.m.mem 0x11b400 == start.cpu.m.mem 0x11b400 && match done with
    | .caller s => idle && s.pc == 0x11eb26 && u.r 1 == 0 && u.r 0 == 0 && u.zf
    | .gate s => !idle && s.pc == 0x11e5ad && u.r 5 == 1 && u.m.mem 0x6001e0 == 68 &&
        u.m.mem 0x600420 == 0
    | _ => false)
  if idle then checkNotify u z.reads z.rx z.sent
  for pc in [z.pc, ret-5, 0x11ec40, if idle then ret+4 else ret] do
    let bad := ServiceResidentPacked.store z.base pc 0xff
    require s!"advance mutation {pc}" (Advance.run (if idle then 286 else 75)
      (Advance.start {z with base := bad})).isNone

#print axioms checkAdvance

-- Synthetic fixed 64-bit projection. Continue the live reader without resetting its frame.
open ServicePilotWirePoll (Status) in
private def checkRenew (v : FormLang.Backend.X64.XSt) (ready data : Status) (t : Enroll.S) : IO Unit := do
  let bytes := fun (mask i : Nat) => if i == 40 then mask.toUInt8 else
    if i == 41 then (mask/256).toUInt8 else data i
  let run := fun st mask => Renew.drive v false st (bytes mask) (fun _ => none)
  let start := Notify.post (.active t)
  let count := v.m.mem 0x11b400
  let some (.shared (.wire (.post (.active pre)))) := run ready 0 216 start
    | throw (IO.userError "renew DONE")
  require "renew before RET" (count != 0 && pre.pc == 0x11e47a && pre.sp == 0x11b018)
  let finish := fun st mask n s reads rx ax out => do
    let some (.shared (.wire (.post (.scrub r w)))) := run st mask n s
      | throw (IO.userError "renew RET")
    require "renew result" (r.pc == 0x1003da && w.pc == r.pc && r.sp == 0x11b020 &&
      r.ax == ax && r.reads == reads && r.rx == rx && r.sent == t.sent ++ out &&
      r.base.m.mem 0x11b400 == count)
  finish ready 0 1 (Notify.post (.active pre)) 85 42 1 (FormLang.Sys.KResident.done count)
  -- Authorization uses the original enabled mask, not just the low byte.
  require "renew live permissions" (t.r15 == v.r 15 && t.r15 == 0x8001)
  let late := fun i => if i == 72 then 0x20 else ready i
  for (mask,delay) in [(1,false),(0x8001,false),(0x8001,true)] do
    let take := run (if delay then late else ready) mask
    let some (.shared (.wire (.post (.active pre)))) := take (if delay then 46 else 35) start
      | throw (IO.userError "renew permit cut")
    let some (.shared (.wire (.post (.active q)))) := take 1 (Notify.post (.active pre))
      | throw (IO.userError "renew permit resume")
    require s!"renew permit {mask}/{delay}" (pre.pc == 0x11e4ba && q.pc == 0x11e4c0 &&
      q.cx == 0 && q.bx == 0x3fd && q.r12 == 0x3f8 && q.sp == t.sp && q.r15 == t.r15 &&
      q.bp == mask && q.base.r 13 == mask && q.base.m.mem 0x11b400 == count &&
      q.reads == (if delay then 74 else 73) && q.rx == 42 && q.sent == t.sent &&
      (take 1 (Notify.post (.active q))).isNone)
  -- One forbidden owner refuses the entire set, even after a retry.
  for mask in [2,0x8003,0xc001,0xffff] do
    finish ready mask 45 start 73 42 0 []
  finish late 0xc001 56 start 74 42 0 []
  finish (fun i => if i == 72 then 0x23 else ready i) 0 29 start 73 41 0 []
  let quiet := run (fun i => if i == 71 then 0x20 else ready i) 0
  require "renew missing IRQ" ((quiet 11 start).isSome && (quiet 12 start).isNone)
  let bad := {t with base := ServiceResidentPacked.store t.base t.pc 0xff}
  require "renew fetch" (run ready 0 1 (Notify.post (.active bad))).isNone
  let some (.shared (.wire (.post (.active u)))) := run ready 0x8000 36 start
    | throw (IO.userError "renew selection")
  let some z := Submit.run ready (bytes 0x8000) (3+15*7) u | throw (IO.userError "renew search")
  require "renew row 15" (u.pc == 0x11e4c0 && u.bp == 0x8000 && z.pc == 0x11e4ce &&
    z.r9 == 15 && z.reads == 73 && z.rx == 42 && z.sent == t.sent)

#print axioms checkRenew

private def checkJoined (call v : Enroll.S)
    (drive : Nat → Repeat.Phase → Option Repeat.Phase) : IO Unit := do
  let same := fun (c : Repeat.Channels) => c.reads == v.reads && c.rx == v.rx && c.sent == v.sent
  let some (.scan c (.native 0 x)) := drive 1 (Repeat.latch (.read (.active call)))
    | throw (IO.userError "joined CALL")
  require "joined entry" (same c && x.r 4 == v.sp && x.m.mem v.sp == 0x11e550)
  let bad := {call with base := ServiceResidentPacked.store call.base call.pc 0xff}
  require "joined CALL fetch" (drive 1 (Repeat.latch (.read (.active bad)))).isNone
  let charge := Packet.charge ⟨15,[0x73]⟩
  let some (.issue io t) := drive (280 + charge + 2) (Repeat.enter v)
    | throw (IO.userError "joined issue")
  require "joined short packet" (charge == 15 && same io && t.pc == 0x11e80a &&
    t.cpu.r 5 == 15 && t.cpu.r 6 == 0 && t.cpu.r 8 == 0 &&
    (drive 1 (.issue io t)).isNone)
  -- Synthetic exhaustion: change only the serial before the scan.
  let full := {v with base := v.base.setM 0x11b400 (2^64-1)}
  let some (.failed (.fault i r out g)) := drive 282 (Repeat.enter full)
    | throw (IO.userError "joined fault")
  require "joined no guest" (same ⟨i,r,out⟩ && g.pc == 0x11e77c && g.cpu.r 5 == 15 &&
    g.cpu.m.mem 0x11b400 == 2^64-1 &&
    [0x11b8f0,0x11b8f8].all fun a => g.cpu.m.mem a == v.base.m.mem a)
  let broken := {g with cpu := ServiceResidentPacked.store g.cpu g.pc 0xff}
  require "joined fault target fetch" (drive 1 (.failed (.fault i r out broken))).isNone
  let some (.failed (.post (.scrub s w))) := drive 11 (.failed (.fault i r out g))
    | throw (IO.userError "joined RET")
  require "joined failure return" (s.pc == 0x1003da && w.pc == s.pc && s.ax == 0 &&
    s.sp == 0x11b020 && same ⟨s.reads,s.rx,s.sent⟩)

#print axioms checkJoined

-- Fixed projection from the actual refill CALL, not a new scheduler installation.
private def checkRepeat (y v : Enroll.S) : IO Unit := do
  let x := Submit.translated (Enroll.machine y) (Enroll.machine v)
  let flag := 0x600400 + 32*15
  let probes := 15
  let ticks := 40 + 16*probes
  require "repeat input" (x.m.mem 0x6001e0 == 64 && x.m.mem flag == 1 && x.m.mem 0x600400 == 1)
  let some (.gate pre) := Advance.run (ticks-1) (.native 0 x)
    | throw (IO.userError "repeat before clear")
  require "repeat pending" (pre.pc == 0x11e5a1 && pre.cpu.m.mem flag == 1)
  let some (.gate guardState) := Advance.run 1 (.gate pre)
    | throw (IO.userError "repeat clear")
  let u := guardState.cpu
  require "repeat selection" (guardState.pc == 0x11e5ad && u.r 5 == 15 && u.r 4 == y.sp &&
    u.m.mem 0x6001e0 == 124 && u.m.mem flag == 0 && u.m.mem 0x600400 == 1 &&
    (Advance.run 1 (.gate guardState)).isNone)
  -- Native fetch uses the fixed program. Its byte check is at the CALL boundary.
  let unlinked := ServiceResidentPacked.store (Enroll.machine y) 0x11ec40 0xff
  require "repeat link mutation" (Advance.run 3 (.caller ⟨y.pc,unlinked⟩)).isNone
  let badClear := ServiceResidentPacked.store x 0x11e5a1 0xff
  require "repeat clear mutation" (Advance.run ticks (.native 0 badClear)).isNone
  for exhausted in [false,true] do
    let start := if exhausted then u.setM 0x11b400 (2^64-1) else u
    let some t := Packet.run 2 (Packet.entry start) | throw (IO.userError "repeat sequence")
    require "repeat branch" (t.pc == (if exhausted then 0x11e77c else 0x11e5bb) &&
      t.cpu.m.mem 0x11b400 == start.m.mem 0x11b400 && t.cpu.r 4 == y.sp)
    for pc in [0x11e5ad,0x11e5b5] do
      let bad := ServiceResidentPacked.store start pc 0xff
      require s!"repeat guard mutation {pc}" (Packet.run 2 (Packet.entry bad)).isNone
    for a in [0x11b400,0x11b408,0x117018,0x11af88,0x11af90,0x11b018] ++
        (List.range 32).map (fun i => 0x11b800+8*i) ++
        (List.range 542).map (fun i => 0x11c100+8*i) do
      require s!"repeat RAM {a}" (u.m.mem a == x.m.mem a && t.cpu.m.mem a == start.m.mem a)

#print axioms checkRepeat

-- Synthetic continuation only. Fork the reached reader, not the writer or the ACK.
open ServicePilotWirePoll (Status) in
private def checkRoundtrip (origin cpu : FormLang.Backend.X64.XSt) (ready data : Status)
    (reads rx : Nat) (sent : List UInt8) : IO Unit := do
  let count := cpu.m.mem 0x11b400
  let out := sent ++ Notify.payload count
  let retained := fun (s : Enroll.S) => s.base.m.mem 0x11b400 == count &&
    (List.range 32).all fun i => s.base.m.mem (0x11b800+8*i) == cpu.m.mem (0x11b800+8*i)
  let tape := fun (tail : List UInt8) (i : Nat) =>
    if i < rx then data i else tail[i-rx]?.getD 0xff
  let stop := Renew.drive origin false ready (tape [0,0]) (fun _ => none)
  let b := Notify.entry cpu reads rx sent
  let bad := {b with base := ServiceResidentPacked.store b.base b.pc 0xff}
  require "roundtrip NEXT fetch" (stop 1 (.send bad)).isNone
  let some (.shared (.wire (.post (.active t)))) := stop 173 (.send b)
    | throw (IO.userError "roundtrip NEXT")
  require "roundtrip reader" (t.pc == 0x11e428 && t.reads == reads+12 && t.rx == rx &&
    t.sent == out && t.r15 == 0x8001 && retained t)
  let start := Notify.post (.active t)
  let some (.shared (.wire (.post (.active pre)))) := stop 216 start
    | throw (IO.userError "roundtrip DONE")
  require "roundtrip before RET" (pre.pc == 0x11e47a && pre.sp == 0x11b018)
  let some (.shared (.wire (.post (.scrub r w)))) := stop 1 (Notify.post (.active pre))
    | throw (IO.userError "roundtrip RET")
  require "roundtrip STOP" (r.pc == 0x1003da && w.pc == r.pc && r.sp == 0x11b020 &&
    r.ax == 1 && r.reads == reads+26 && r.rx == rx+2 && retained r &&
    r.sent == out ++ FormLang.Sys.KResident.done count)
  let refill := Refill.drive origin false ready (tape [1,128,0,0,1,0,0x73]) (fun _ => none)
  let some (.read (.active q)) := refill 36 (Refill.latch start)
    | throw (IO.userError "roundtrip permission")
  require "roundtrip enabled" (q.pc == 0x11e4c0 && q.bp == t.r15 && q.rx == rx+2 &&
    q.reads == reads+14 && q.sent == out)
  let some (.read (.active u)) := refill 204 (.read (.active q))
    | throw (IO.userError "roundtrip packet")
  let byte := Prime.image u.base.m.mem
  let last := ServiceResidentPacked.base 15
  require "roundtrip CALL" (u.pc == 0x11ec40 && u.sp == 0x11af88 &&
    u.base.m.mem u.sp == 0x11e550 && u.di == 16 && u.si == 64 && u.bp == t.r15 &&
    u.reads == reads+19 && u.rx == rx+7 && u.sent == out && retained u &&
    byte 0x11c100 == 1 && u.base.m.mem 0x600400 == 1 && u.base.m.mem 0x6005e0 == 1 &&
    byte last == 1 && byte (last+1) == 1 && byte (last+2) == 0 && byte (last+3) == 0x73)

#print axioms checkRoundtrip

-- Fixed two-owner projection. Continue the accepted machine, including its live stack.
open ServicePilotWirePoll (Status) in
private def checkCirculate (origin : FormLang.Backend.X64.XSt) (v : Enroll.S)
    (accepted : Echo.S) (ready ack : Status) : IO Unit := do
  let some (.gate g) := Advance.run 59 (Advance.start accepted)
    | throw (IO.userError "circulate scan")
  let io : Repeat.Channels := ⟨accepted.reads,accepted.rx,accepted.sent⟩
  let drive := Resume.drive origin false ready ack (fun _ => none)
  let bad := {g with cpu := ServiceResidentPacked.store g.cpu g.pc 0xff}
  require "circulate owner" (g.pc == 0x11e5ad && g.cpu.r 5 == 0 && Packet.count g.cpu 0 == 0 &&
    (drive 1 (.prior (.issue io bad))).isNone)
  let some (.answer c a) := drive 17 (.prior (.issue io g))
    | throw (IO.userError "circulate bypass")
  let serial := v.base.m.mem 0x11b400
  require "circulate reject" (a.pc == 0x11e80a && a.cpu.r 5 == 0 && a.cpu.m.mem 0x11b400 == serial+1)
  let some (.answer e z) := drive 681 (.answer c a)
    | throw (IO.userError "circulate publish")
  let stable := fun (x : FormLang.Backend.X64.XSt) => x.m.mem 0x11b400 == serial+2 &&
    x.m.mem 0x600400 == 0 && x.m.mem 0x6005e0 == 0 &&
    (List.range 32).all fun i => x.m.mem (0x11b800+8*i) == v.base.m.mem (0x11b800+8*i)
  require "circulate published" (z.pc == 0x11e848 && stable z.cpu && e.reads == io.reads &&
    e.rx == io.rx && e.sent == io.sent)
  for owner in [0,15] do
    let p := ServiceResidentPacked.base owner
    for i in [:271] do
      require "circulate sanitized" (Prime.image z.cpu.m.mem (p+i) == 0)
  let ticket := Answer.ticket z.cpu
  let data : Status := fun i => if i < e.rx then ack i else ticket[i-e.rx]?.getD 0xff
  let wire := fun d n => Resume.wire origin false ready d (fun _ => none) n (.answer e z)
  let out := io.sent ++ Answer.record z.cpu
  let some (.ack done) := wire data 773 | throw (IO.userError "circulate ACK")
  require "circulate reply" (done.pc == 0x11eb05 && done.reads == io.reads+52 &&
    done.rx == io.rx+17 && done.sent == out)
  let some (.caller next) := Advance.run 286 (Advance.start done)
    | throw (IO.userError "circulate miss")
  require "circulate NEXT" (next.pc == 0x11eb26 && next.cpu.zf && stable next.cpu)
  checkRoundtrip origin next.cpu ready data done.reads done.rx done.sent
  let wrong := fun i => if i == e.rx+16 then data i ^^^ 1 else data i
  let some (.fault reads rx sent f) := wire wrong (489+278)
    | throw (IO.userError "circulate wrong ACK")
  require "circulate refusal without NEXT" (f.pc == 0x11e77c && reads == done.reads &&
    rx == done.rx && sent == out && stable f.cpu)

#print axioms checkCirculate

open ServicePilotWirePoll (Status) in
private def checkResume (origin : FormLang.Backend.X64.XSt) (v : Enroll.S)
    (drive : Nat → Resume.Phase → Option Resume.Phase) : IO Unit := do
  let same := fun (c : Repeat.Channels) => c.reads == v.reads && c.rx == v.rx && c.sent == v.sent
  let put := ServiceResidentPacked.store
  let corrupt := fun (s : Gate.S) => {s with cpu := put s.cpu s.pc 0xff}
  let p := ServiceResidentPacked.base 15
  let serial := v.base.m.mem 0x11b400
  let some (.answer c a) := drive (280+15+2) (Resume.latch (Repeat.enter v))
    | throw (IO.userError "resume short")
  require "resume reject" (same c && a.pc == 0x11e80a && a.cpu.r 5 == 15 &&
    a.cpu.r 6 == 0 && a.cpu.r 8 == 0 && a.cpu.m.mem 0x11b400 == serial &&
    (drive 1 (.answer c (corrupt a))).isNone)
  let some (.answer d b) := drive 680 (.answer c a) | throw (IO.userError "resume scrub")
  require "resume before publish" (same d && b.cpu.m.mem 0x11b400 == serial &&
    (drive 1 (.answer d (corrupt b))).isNone)
  let some (.answer e z) := drive 1 (.answer d b) | throw (IO.userError "resume publish")
  let byte := Prime.image z.cpu.m.mem
  require "resume published" (same e && z.pc == 0x11e848 && z.cpu.m.mem 0x11b400 == serial+1 &&
    (drive 1 (.answer e z)).isNone && z.cpu.m.mem 0x600400 == 1 && z.cpu.m.mem 0x6005e0 == 0 &&
    [p-1,p+271,0x11c100,0x11c101,0x11c102].all fun i => byte i == Prime.image v.base.m.mem i)
  for i in [:271] do
    require "resume owner clear" (byte (p+i) == 0)
  let ticket := Answer.ticket z.cpu
  let ready : Status := fun i => if i < e.reads then 0x22 else 0x21
  let ack : Status := fun i => if i < e.rx then 0xff else ticket[i-e.rx]?.getD 0xff
  let wire := fun st => Resume.wire origin false st ack (fun _ => none)
  require "resume not published" ((wire ready 0 (.answer d b)).isNone)
  let some (.ack accepted) := wire ready 773 (.answer e z)
    | throw (IO.userError "resume ACK")
  require "resume reply" (ticket.length == 17 && accepted.reads == e.reads+52 &&
    accepted.rx == e.rx+17 && accepted.sent == e.sent ++ Answer.record z.cpu &&
    (accepted.pc == 0x11eb05 || accepted.pc == 0x11e541))
  if v.reads == 78 then checkCirculate origin v accepted ready ack
  let some (.fault reads rx sent g) := wire (fun _ => 0x22) 8 (.answer e z)
    | throw (IO.userError "resume line error")
  require "resume TX fault" (g.pc == 0x11e77c && reads == e.reads+1 && rx == e.rx && sent == e.sent)
  -- Synthetic ticket, three-byte body and credit before the same scan. Stop at guest entry.
  let frame : List UInt8 := [15,0,7,0,0,0,0,0,0,0,0,0xe5,3,0,0xff,0x82,5]
  let mut x := (v.base.setM 0x11b8f0 7).setM 0x11b8f8 17
  for i in [:frame.length] do
    x := put x (p+1+i) frame[i]!
  let enter := fun base => Resume.latch (Repeat.enter {v with base})
  let some (.answer h cancel) := drive (280+27+80) (enter (put x (p+11) 1))
    | throw (IO.userError "resume cancel")
  require "resume cancelled" (same h && cancel.pc == 0x11e80a && cancel.cpu.r 6 == 1 &&
    cancel.cpu.m.mem 0x11b8f0 == 8 && cancel.cpu.m.mem 0x11b8f8 == 17)
  let some (.stage f call) := drive (280+27+83+27) (enter x)
    | throw (IO.userError "resume paid")
  require "resume CALL" (same f && call.pc == 0x11e70e && (drive 1 (.stage f (corrupt call))).isNone)
  let some (.stage g t) := drive 1 (.stage f call) | throw (IO.userError "resume guest")
  let y := t.cpu
  require "resume guest entry" (same g && t.pc == 0x10040f && (drive 1 (.stage g t)).isNone &&
    y.r 4 == 0x11af88 && y.m.mem 0x11af88 == 0x11e713 && y.r 7 == 0xe5 &&
    y.r 6 == 0x11b900/8 && y.r 1 == 3 && y.r 2 == 3 && y.m.mem 0x11afa8 == 0x11b900/8 &&
    y.m.mem 0x11afb0 == x.m.mem 0x11afb0 % 2^56 && y.m.mem 0x11afb8 == 0 &&
    y.m.mem 0x11b8f0 == 8 && y.m.mem 0x11b8f8 == 14 && y.m.mem 0x11b400 == serial &&
    y.m.mem 0x11c100 == x.m.mem 0x11c100)
  for i in [:3] do
    require "resume staged payload" (y.m.mem (0x11b900+8*i) == payload i)

#print axioms checkResume

-- Synthetic linked frame only. Row 15 still has the dirty fixture sentinel.
open ServicePilotWirePoll (Status) in
private def checkRefill (v : FormLang.Backend.X64.XSt) (ready data : Status) (prior : List UInt8) : IO Unit := do
  -- Answer cleared only row 0. Mark row 15 free before starting the reply clock.
  let v := ServiceResidentPacked.store v (0x11c100 + 15*271) 0
  let tail : List UInt8 := [1,128,0,0,1,0,0x73]
  let d : Status := fun i => if i < 40 then data i else tail[i-40]?.getD 0xff
  let drive := fun st => Refill.drive v false st d (fun _ => none)
  let some (.read (.active t)) := drive ready 1268 (Refill.latch (Notify.beginAt v 7 23 prior))
    | throw (IO.userError "refill latch")
  let sent := prior ++ (List.range 35).map (fun i => data (23+i)) ++ Notify.payload (v.m.mem 0x11b400)
  let retained := fun (s : Enroll.S) => s.sent == sent && s.r15 == v.r 15 &&
    [0x11b800,0x11b808,0x11b400,0x6001e0,0x117018].all fun a => s.base.m.mem a == v.m.mem a
  require "refill permission" (t.pc == 0x11e4c0 && t.bp == 0x8001 && t.r15 == 0x8001 &&
    t.reads == 73 && t.rx == 42 && retained t)
  let last := 0x11c100 + 15*271
  let flag := 0x600400 + 15*32
  let byte := fun (s : Enroll.S) => Prime.image s.base.m.mem
  let empty := fun (s : Enroll.S) => byte s 0x11c100 == 1 && byte s 0x11c101 == 0 &&
    byte s 0x11c102 == 0 && s.base.m.mem 0x600400 == 1
  let pending := fun (s : Enroll.S) => byte s last == 0 && s.base.m.mem flag == 0
  for delay in [0,1] do
    let st : Status := fun i => if delay == 1 && i == t.reads then 0x20 else ready i
    let run := drive st
    let cut := fun (s : Enroll.S) (n pc : Nat) => do
      let some (.read (.active u)) := run n (.read (.active s)) | throw (IO.userError s!"refill to {pc}")
      require s!"refill cut {pc}/{delay}" (u.pc == pc && retained u && empty u &&
        u.reads == 78+delay && u.rx == 47)
      pure u
    let mov ← cut t (189+8*delay) 0x11e50d
    require "refill before MOV" (pending mov && mov.ax.toUInt8 == 0x73 && byte mov (last+3) == 0xa5)
    let bad := {mov with base := ServiceResidentPacked.store mov.base mov.pc 0xff}
    require "refill fetch" (run 1 (.read (.active bad))).isNone
    let tag ← cut mov 4 0x11e51e
    require "refill payload" (pending tag && byte tag (last+3) == 0x73)
    let gp ← cut tag 1 0x11e522
    require "refill tag" (byte gp last == 1 && gp.base.m.mem flag == 0)
    let y ← cut gp 7 0x11e541
    let call ← cut y 2 0x11e54b
    require "refill flag" (call.sp == t.sp && call.base.m.mem flag == 1)
    let u ← cut call 1 0x11ec40
    require "refill CALL" (u.sp == 0x11af88 && u.base.m.mem u.sp == 0x11e550 &&
      u.di == 16 && u.si == 64 && u.base.r 14 == 0 && u.bp == 0x8001 &&
      byte u last == 1 && byte u (last+1) == 1 && byte u (last+2) == 0 &&
      byte u (last+3) == 0x73 && u.base.m.mem flag == 1 && (run 1 (.read (.active u))).isNone)
    checkResume v u (Resume.drive v false st d (fun _ => none))
    checkRepeat y u
    checkJoined call u (Repeat.drive v false st d (fun _ => none))
  -- Error polling the high length byte of row 15, after publishing row 0.
  let fail := drive (fun i => if i == 76 then 0x23 else ready i)
  let intact := fun (s : Enroll.S) => empty s && pending s && s.reads == 77 && s.rx == 45 &&
    s.sent == sent && byte s (last+1) == 1 && byte s (last+2) == 0xa5
  let some (.read (.active r)) := fail (3+41+14*7+6+11+5) (.read (.active t))
    | throw (IO.userError "refill late error")
  require "refill failed read" (r.pc == 0x11e450 && retained r && intact r)
  let some (.read (.scrub z w)) := fail 9 (.read (.active r)) | throw (IO.userError "refill return")
  require "refill scrub entry" (z.pc == 0x1003da && w.pc == z.pc && z.sp == 0x11b020 &&
    z.ax == 0 && intact z)

#print axioms checkRefill

-- Synthetic caller frame, fixed 64-bit sequential projection only. No reachability claim.
open ServicePilotWirePoll (Status) in
private def checkRefusal (v : FormLang.Backend.X64.XSt) (prior reply : List UInt8) : IO Unit := do
  let v := (v.set 14 0).setM 0x11b018 0x1003da
  let owner := v.r 5
  let v := if owner == 0 then v.set 15 0x8001 else v
  let mut v := (v.setM 0x6001e0 (64+4*owner)).setM 0x11af98 0xabcdef12ffffffff
  for i in [0:16] do
    v := v.setM (0x600218+32*i) (64+4*((i+1)%16))
    v := v.setM (0x600400+32*i) (if owner == 15 && i == 1 then 1 else 0)
  let start := Advance.beginAt v 7 23 prior
  let ready : Status := fun _ => 0x21
  let data : Status := fun i => if i < 23 then 0xff else reply[i-23]?.getD 0xff
  let run := fun st d => Refusal.run v false st d (fun _ => none)
  let drive := fun st d => Advance.drive v false st d (fun _ => none)
  let some (.wire pre) := drive ready data 772 start | throw (IO.userError "early scan")
  let some (.scan a entry) := drive ready data 1 (.wire pre) | throw (IO.userError "refusal ACK")
  require "refusal ACK terminal" (a.pc == (if owner == 0 then 0x11eb05 else 0x11e541) &&
    a.mask == (if owner == 0 then 0 else 2) && a.reads == 59 && a.rx == 40 &&
    a.sent == prior ++ reply && (run ready data 1 (.ack a)).isNone)
  checkAdvance a entry (drive ready data)
  -- One clock starting before the reply. No reinstallation of the ACK
  -- CPU, selector arguments or poll cursors at the writer boundary.
  let cycle := fun st => Notify.drive v false st data (fun _ => none)
  let beginAt := Notify.beginAt v 7 23 prior
  if owner == 0 then
    let renew := Renew.drive v false ready data (fun _ => none)
    let some (.send b) := renew 1059 beginAt | throw (IO.userError "NEXT handoff")
    require "NEXT cursor" (b.pc == 0x11eb26 && b.reads == 59 && b.rx == 40 && b.sent == prior ++ reply)
    let some (.shared (.wire (.post (.active t)))) := renew 173 (.send b) | throw (IO.userError "NEXT joined")
    require "NEXT reader" (t.pc == 0x11e428 && t.reads == 71 && t.rx == b.rx &&
      t.sent == b.sent ++ Notify.payload (v.m.mem 0x11b400) && (cycle ready 1 (.send t)).isNone)
    checkRenew v ready data t
    checkRefill v ready data prior
    for i in [0,11] do
      let fail : Status := fun q => if q == 59+i then 0x23 else ready q
      let steps := 8 + 14*i + (if i < 4 then 0 else 1)
      let some (.shared (.wire (.post (.active r)))) := cycle fail steps (.send b)
        | throw (IO.userError "NEXT error edge")
      require "NEXT direct return" (r.pc == 0x11e450 && r.cx == 0 && r.reads == 60+i &&
        r.rx == 40 && r.sent == b.sent ++ (Notify.payload (v.m.mem 0x11b400)).take i)
      let some (.shared (.wire (.post (.scrub s w)))) := cycle ready 9 (Notify.post (.active r))
        | throw (IO.userError "NEXT recovery")
      require "NEXT retained through RET" (s.pc == 0x1003da && s.pc == w.pc && s.ax == 0 &&
        s.sp == 0x11b020 && s.reads == r.reads && s.rx == r.rx && s.sent == r.sent)
  else
    let some (.shared (.scan z (.gate g))) := cycle ready 848 beginAt
      | throw (IO.userError "NEXT must skip a pending batch")
    require "NEXT skipped" (g.pc == 0x11e5ad && z.reads == 59 && z.rx == 40 && z.sent == prior ++ reply)
  for late in [false,true] do
    let st := fun i => if !late && i == 7 then 0x22 else ready i
    let d := fun i => if late && i == 39 then data i ^^^ 1 else data i
    let cut := fun n s => drive st d n (.wire s)
    let some (.wire (.fault i r out g)) := drive st d (if late then 489+278 else 8) start
      | throw (IO.userError "refusal fault")
    require "refusal prefix" (g.pc == 0x11e77c && g.cpu.r 13 == v.r 13 &&
      i == (if late then 59 else 8) && r == (if late then 40 else 23) &&
      out == (if late then prior ++ reply else prior))
    let some (.wire (.fault j q sent h)) := cut 1 (.fault i r out g)
      | throw (IO.userError "refusal MOV")
    require "refusal MOV" (h.pc == 0x11e77f && h.cpu.r 1 == 0 && j == i && q == r && sent == out)
    for t in [g,h] do
      let bad := ServiceResidentPacked.store t.cpu t.pc 0xff
      require s!"refusal mutation {t.pc}" (cut 1 (.fault i r out {t with cpu := bad})).isNone
    let some (.wire (.post (.active b))) := cut 1 (.fault j q sent h)
      | throw (IO.userError "refusal JMP")
    require "refusal JMP" (b.pc == 0x11e450 && b.sp == 0x11af90 && b.cx == 0)
    let some (.wire (.post (.active t))) := cut 8 (.post (.active b))
      | throw (IO.userError "refusal epilogue")
    require "refusal RET pending" (t.pc == 0x11e47a && t.sp == 0x11b018)
    for u in [b,t] do
      let bad := ServiceResidentPacked.store u.base u.pc 0xff
      require s!"refusal mutation {u.pc}" (cut 1 (.post (.active {u with base := bad}))).isNone
    let some (.wire (.post (.scrub s w))) := cut 1 (.post (.active t))
      | throw (IO.userError "refusal RET")
    require "refusal RET" (s.pc == 0x1003da && w.pc == s.pc && s.ax == 0 &&
      s.sp == 0x11b020 && s.reads == i && s.rx == r && s.sent == out)
    for addr in [0x11b018,0x11b400,0x11b408,0x11b800+16*owner,0x11b808+16*owner] do
      require s!"refusal RAM {addr}" (s.base.m.mem addr == v.m.mem addr)

#print axioms checkRefusal

open Transmit in
private def checkTransmit (v : FormLang.Backend.X64.XSt) : IO Unit := do
  let prior : List UInt8 := [0xaa,0xbb]
  let owner := v.r 5
  let reply : List UInt8 := [1,2,3,4,5,6,7,8, if owner == 0 then 38 else 0,
    0,0,0,0,0,0,0,owner.toUInt8,3,255,17,18,19,20,21,22,23,24,33,34,35,36,37,38,39,40]
  let v := ((v.set 4 0x11af90).set 13 (if owner == 0 then 1 else 0x8002)).setM
    0x11afc8 0xa5a5a5a5a5a5a5a5
  checkRefusal v prior reply
  let start := initial v 7 prior
  let ready : ServicePilotWirePoll.Status := fun i => if i < 7 then 0x22 else 0x20
  let cut := fun st n (s : Transmit.S) => do
    let some t := Transmit.run st n s | throw (IO.userError s!"TX stopped from {s.pc} +{n}")
    pure t
  let terminal := fun (s : Transmit.S) pc reads count => do
    require s!"TX terminal {pc}/{count}" (s.pc == pc && s.reads == reads &&
      s.sent == prior ++ reply.take count && (Transmit.step ready s).isNone)
    for a in [0x11b400,0x11b408,0x11b800+16*owner,0x11b808+16*owner] do
      require s!"TX RAM {a}" (s.base.m.mem a == v.m.mem a)
  let done ← cut ready 489 start
  terminal done 0x11ea31 42 35
  checkEcho done
  let mid ← cut ready 13 start
  require "TX resume" (mid.reads == 8 && mid.sent == prior ++ [1])
  terminal (← cut ready 476 mid) 0x11ea31 42 35
  terminal (← cut (fun i => if i == 7 then 0 else ready i) 497 start) 0x11ea31 43 35
  let mut s := start
  for _ in [0:489] do
    if s.pc == 0x11e867 then
      terminal (← cut (fun _ => 0) 7 {s with cx := 1}) 0x11e77c (s.reads+1) (s.reads-7)
    if s.pc == 0x11e97f then
      terminal (← cut (fun _ => 0) 7 {s with di := 1}) 0x11e77c (s.reads+1) (s.reads-7)
    if [0x11e86a,0x11e878,0x11e87c].contains s.pc then
      let bad := ServiceResidentPacked.store s.base s.pc 0
      require s!"TX mutation {s.pc}" (Transmit.step ready {s with base := bad}).isNone
    let t ← cut ready 1 s
    if t.reads != s.reads then
      let k := s.reads-7
      if [0,8,16,19,27,34].contains k then
        terminal (← cut (fun i => if i == 7+k then 0x22 else ready i) 4 s) 0x11e77c (8+k) k
    s := t
  for (r,n) in [(3,4),(12,12)] do
    let bad ← cut ready n (initial (v.set r 0) 7 prior)
    require s!"TX port {r}" (Transmit.step ready bad).isNone

#print axioms checkTransmit

-- Synthetic register cuts on loaded text, not a reachability check.
private def checkAnswer (base : FormLang.Backend.X64.XSt) : IO Unit := do
  let hot := Array.ofFn (fun i : Fin 16 => base.m.mem (0x11e808+8*i.val))
  let code := cachedWords base.m.mem 0x11e808 hot
  let mem := fun a => if 0x11c0f8 ≤ a && a ≤ 0x11d1f0 then 0xa5a5a5a5a5a5a5a5 else code a
  let loaded := {base with m := {base.m with mem}}
  let cut := fun n (s : Gate.S) => do
    let some t := Answer.run n s | throw (IO.userError s!"answer stopped from {s.pc} +{n}")
    pure t
  let mutate := fun (s : Gate.S) d => do
    let a := s.pc+d
    let bad := ServiceResidentPacked.store s.cpu a ((FormLang.Backend.X64.Scrub.Low.byte s.cpu a).toUInt8 ^^^ 1)
    require s!"answer mutation {a}" (Answer.run 1 ⟨s.pc,bad⟩).isNone
  for owner in [0,15] do
    let first := ServiceResidentPacked.base owner
    let serial := if owner == 0 then 37 else 2^64-1
    let x := ((loaded.set 5 owner).setM 0x11b400 serial).set 8 0
    let x := ((x.set 3 0x3fd).set 12 0x3f8).setM 0x11b408 0x0807060504030201
    let x := (x.setM (0x11b800+16*owner) 0x1817161514131211).setM
      (0x11b808+16*owner) 0x2827262524232221
    let paid := fun ax dx => Gate.S.mk 0x11ea01 (((x.set 0 ax).set 2 dx).set 6 99)
    for (ax,dx,n) in [(0,1,4),(2,0,4),(1,256,6)] do
      let refused ← cut n (paid ax dx)
      require s!"answer refusal {owner}/{ax}/{dx}" (refused.pc == 0x11e77c &&
        (Answer.run 1 refused).isNone && refused.cpu.m.mem 0x11b400 == serial)
      for j in [0:544] do
        let a := 0x11c0f8+8*j
        require s!"answer refusal RAM {a}" (refused.cpu.m.mem a == x.m.mem a)
    for (tag,value,n) in [(0,0,0),(1,0,0),(2,0,6),(3,255,9)] do
      let start : Gate.S := if n == 0 then ⟨0x11e80a,x.set 6 tag⟩ else paid (tag-2) value
      let join ← cut n start
      let label := s!"answer {owner}/{tag}"
      require label (join.pc == 0x11e80a && join.cpu.r 6 == tag && join.cpu.r 8 == value &&
        join.cpu.m.mem 0x11b400 == serial)
      if owner == 0 && tag == 3 then
        mutate start 0                         -- test AX
        mutate (← cut 4 start) 3              -- bound immediate
      let mut s := join
      for tick in [1:682] do
        if owner == 0 && tag == 3 then
          match tick with
          | 2 => mutate s 2                   -- tag displacement
          | 8 => mutate s 2                   -- right store displacement
          | 10 => mutate s 1                  -- loop back edge
          | 681 => mutate s 3                 -- RIP-relative sequence displacement
          | _ => pure ()
        s ← cut 1 s
        let byte := FormLang.Backend.X64.Scrub.Low.byte s.cpu
        require s!"{label} tick {tick}" (
          byte first == (if tick < 2 then 0xa5 else 0) &&
          byte (first+270) == (if tick < 678 then 0xa5 else 0) &&
          byte (first-1) == 0xa5 && byte (first+271) == 0xa5 &&
          s.cpu.m.mem 0x11b400 == (if tick < 681 then serial else (serial+1)%2^64))
      require label (s.pc == 0x11e848 && (Answer.run 1 s).isNone)
      for d in [0:4336] do
        let a := 0x11c100+d
        require s!"{label} packed byte {d}" (FormLang.Backend.X64.Scrub.Low.byte s.cpu a ==
          (if first ≤ a && a < first+271 then 0 else 0xa5))
      if tag == 3 then checkTransmit s.cpu

#print axioms checkAnswer

private def checkPrime (b : ByteArray) : IO Unit := do
  let ram := busLoad b (fun _ => 0xa5)
  let mem := fun a =>
    if a == 0x11b408 || (0x11b800 ≤ a && a < 0x11b900) then 0xdeadbeefcafebabe
    else if (0x5ffff8 ≤ a ∧ a ≤ 0x601000) ∨ (0x11b010 ≤ a ∧ a ≤ 0x11b020) then
      0xdeadbeef00000000 + a
    else BootByteWalk.readLE ram a 8
  let reg := fun q : Nat => match q with
    | 0 => 37 | 1 => 41 | 2 => 43 | 4 => 0x11b020 | 7 => 47 | _ => 0
  let x : FormLang.Backend.X64.XSt := {m := {
    reg, mem, cr3 := 0,
    tlb := fun _ _ => none, btb := fun _ => none, specCtrl := 0}}
  checkGate x
  checkReclaim x
  checkAnswer x
  checkRelay x
  checkFulfill
  let s := Prime.start x
  let [_, walk, _, _, _, _] := ServiceResidentDma.boundaryEvents
    | throw (IO.userError "CALL events")
  let some (.prior (.setup called), []) := Nonce.Shared.execute x false (fun _ => 0x21)
      (fun _ => 0) [.io walk, .cpu] | throw (IO.userError "shared CALL")
  let live := (Nonce.State.prior (.setup called)).memory
  require "shared CALL" (called.pc == 0x11e160 && called.sp == 0x11b018 &&
    called.mem called.sp == 0x1003da && live 0x11b018 == 0xda)
  for a in [0x103000, 0x104000, 0x105008, 0x106008] do
    require s!"shared accessed {a}" (ram a == 7 && live a == 0x27)
  primeMutation s 0x1003d5 1
  let some a := Prime.run 5 s | throw (IO.userError "prime CALL")
  require "prime entry" (a.pc == 0x11e180 && a.ax == 0x600000 && !a.zf &&
    a.sp == 0x11b018 && a.mem a.sp == 0x1003da)
  primeMutation a 0x11e199 5
  let some cleared := Prime.run 1280 a | throw (IO.userError "prime clear")
  require "prime cleared" (cleared.pc == 0x11e19b && cleared.ax == 0x601000 && cleared.zf)
  let some c := Prime.run 5 cleared | throw (IO.userError "prime cursor")
  require "prime cursor" (c.pc == 0x11e1c0 && c.ax == 0 && c.dx == 0x600218 &&
    c.zf && c.mem 0x6001e0 == 124)
  primeMutation c 0x11e1d4 6
  let some d := Prime.run 128 c | throw (IO.userError "prime links")
  require "prime 1418" (d.pc == 0x11e1dd && d.di == s.di && d.zf)
  let some e := Prime.run 1 d | throw (IO.userError "prime greeting")
  require "prime 1419" (e.pc == 0x11e1e2 && e.di == 0x1007c0 && e.ax == 16 &&
    e.cx == 64 && e.dx == 0x600418 && e.zf && e.sp == 0x11b018 && e.mem e.sp == 0x1003da)
  require "prime 1420" (Prime.run 1 e).isNone
  for p in [0x5ffff8, 0x601000, 0x11b010, 0x11b020] do
    require s!"prime sentinel {p}" (e.mem p == mem p)
  for i in [:512] do
    let p := 0x600000 + 8*i
    let expected := if i == 60 then 124 else if 64 ≤ i ∧ i < 128 ∧ i%4 = 3 then
        if i == 127 then 64 else i+1
      else 0
    require s!"prime GP {i}" (cleared.mem p == 0 && e.mem p == expected)
  checkHello x e

-- Gaps count CPU instructions (one iteration per REP pulse). Shift each
-- request and walk one pulse later without changing the 22-pulse cut.
private def busSchedule (shift : Nat) : List ServiceResidentBus.Pulse :=
  let cpu := fun n => List.replicate n ServiceResidentBus.Pulse.cpu
  let gaps := [5 + shift, 1, 1, 4, 4, 5]
  (gaps.zip ServiceResidentDma.boundaryEvents).flatMap (fun (n,e) => cpu n ++ [.io e]) ++
    cpu (2 - shift)

private def checkBus (b : ByteArray) : IO Unit := do
  let init := start 0x100629 (fun q => 0xdeadbeef00000001 + q) false true true
  let load := fun image => busLoad image (fun _ => 0xa5)
  let loaded := load b
  let stores := spanRev 0x600000 12 scalar
  let word := BootByteWalk.word
  let next := word loaded 0x600060
  require "bus dirty REP range" (next != 0 && (stores.take 12).all (fun a => word loaded a != 0))
  let execute := ServiceResidentBus.run b ServiceResidentBus.faithful
  let some (s,m,rs) := execute (busSchedule 0) init loaded
    | throw (IO.userError "missing bus cut")
  require "bus cut" (s.pc == 0x11e032 && s.r 1 == 500 && s.r 7 == 0x600060 &&
    s.stores == stores && s.probes.isEmpty && s.out.isNone)
  for shift in [0,1] do
    let some (t,n,replies) := (if shift == 0 then some (s,m,rs) else execute (busSchedule shift) init loaded)
      | throw (IO.userError "missing shifted bus cut")
    require s!"bus replies {shift}" (match replies with
      | [.written, .writeFault (.fault .permission 1), .read (.error (.fault .permission 1)),
         .read (.ok 0x5a)] => true
      | _ => false)
    require s!"bus RAM {shift}" (n 0xfffff == 0x5a && word n 0x600060 == next &&
      stores.all (fun a => word n a == 0))
    require s!"bus CPU {shift}" (t.pc == s.pc && t.zf == s.zf && t.df == s.df && t.ie == s.ie &&
      t.stores == s.stores && t.probes == s.probes && t.out == s.out &&
      (List.range 16).all (fun q => t.r q == s.r q))
  -- Replace the REP STOS prefix with HLT in the linked image only for this run.
  let bad := b.set! 0x18032 0xf4
  require "bus mutated STOS" (ServiceResidentBus.run bad ServiceResidentBus.faithful
    (busSchedule 0) init (load bad)).isNone

#print axioms busLoad_eq
#print axioms checkBus
#print axioms checkNonce
#print axioms checkHello
#print axioms checkPrime
#print axioms cacheWindow_eq
#print axioms chunks_eq
#print axioms share_eq
#print axioms checkScrub

-- Synthetic post-shim registers, zero length (RDX). No handler or admission modeled.
private def checkInterrupt (b : ByteArray) : IO Unit := do
  let start := fun image =>
    let ram := busLoad image (fun _ => 0xa5)
    let text := Array.ofFn (fun i : Fin 53 => BootByteWalk.word ram (0x200000 + 8*i.val))
    let mem := fun a =>
      if a == 0x300000 then 0xfeed
      else if 0x200000 ≤ a ∧ a < 0x2001a8 ∧ a % 8 = 0 then text[(a-0x200000)/8]!
      else BootByteWalk.word ram a
    let reg := fun i : Nat => if i == 4 then 0x204ff8 else if i == 2 then 0 else i+100
    -- Warm writable stack translation for the six PUSHes and POPs.
    let tlb := fun (_ v : Nat) => if v == 0x204 then some 0x108067 else none
    ({m := {reg, mem, cr3 := 0, cpl := 3, tlb, btb := fun _ => none,
            specCtrl := 0}} : FormLang.Backend.X64.XSt)
  let x := start b
  let some (pc, cut) := Interrupt.drive 6 0x200030 x | throw (IO.userError "Invoke pushes")
  let slots := [0x108ff0,0x108fe8,0x108fe0,0x108fd8,0x108fd0,0x108fc8]
  require "Invoke saved stack" (pc == 0x20003a && cut.m.reg 4 == 0x204fc8 &&
    slots.map cut.m.mem == [103,105,112,113,114,115] && cut.m.mem 0x300000 == 0xfeed)
  let view := fun (s : FormLang.Backend.X64.XSt) =>
    ((List.range 16).map s.m.reg, slots.map s.m.mem, s.m.mem 0x300000)
  let some (q, still) := Interrupt.drive 0 pc cut | throw (IO.userError "Invoke zero")
  require "Invoke zero cut" (q == pc && view still == view cut)
  let some (r, resumed) := Interrupt.drive 16 q still | throw (IO.userError "Invoke resume")
  let some (p, whole) := Interrupt.drive 22 0x200030 x | throw (IO.userError "Invoke direct")
  require "Invoke composition" (r == p && p == 0x2001a1 && view resumed == view whole &&
    whole.m.reg 4 == 0x204ff8 && whole.m.mem 0x300000 == 0xfeed)
  require "Invoke pending RET" ((Interrupt.drive 1 p whole).isNone)
  let bad := start (b.set! 0x19031 0xcc)
  require "Invoke second opcode" ((Interrupt.drive 1 0x200030 bad).isSome &&
    (Interrupt.drive 2 0x200030 bad).isNone)
  let [wr, cross, _, rd] := ServiceResidentDma.requests ServiceResidentDma.boundaryEvents
    | throw (IO.userError "Invoke boundary requests")
  let pushes : List Burst.Action := [.cpu, .io rd] ++ List.replicate 5 .cpu
  let mixed := pushes ++ [.io wr, .cpu, .io cross, .cpu, .io rd] ++ List.replicate 14 .cpu
  let some (endPC, live, replies) := Burst.run mixed 0x200030 x
    | throw (IO.userError "Invoke mixed")
  require "Invoke checked replies" (match replies with
    | [.read (.ok 0xa5), .written, .writeFault (.fault .permission 1), .read (.ok 0x5a)] => true
    | _ => false)
  require "Invoke mixed state" (endPC == p && view live == view whole &&
    ServicePilotLiveDecode.bytes live 0xfffff == 0x5a)
  require "Invoke mixed pending RET" (Burst.run [.cpu] endPC live).isNone
  require "Invoke mixed second opcode" (Burst.run pushes 0x200030 bad).isNone

#print axioms checkInterrupt

-- Synthetic supervisor entries only. No IDT entry or handler reachability claimed.
private def checkExpiration (b : ByteArray) : IO Unit := do
  let incoming := fun (credits : Nat) =>
    let job := BootPair.token false
    let mem := fun a => if a == job+8 then 0x102000 else if a == job+16 then
      BootPair.token true else if a == job+40 then credits else 0
    let tlb := fun (_ v : Nat) => if [0x101,0x109,0x10c,0x113].contains v then
      some (4096*v + 0x63) else none
    let reg := fun i : Nat => i+100
    let s : FormLang.Backend.X64.XSt :=
      {m := {reg, mem, cr3 := 0x102000, cpl := 0,
             tlb, btb := fun _ => none, specCtrl := 0}}
    BootInterrupt.install s false ⟨32,0,0x200030,0x202,0x204ff8,0x1b,reg,false⟩
  let [wr, cross, _, rd] := ServiceResidentDma.requests ServiceResidentDma.boundaryEvents
    | throw (IO.userError "timer boundary requests")
  for n in [3,2,1] do
    let start := incoming n
    let some (pc, x, replies) := Burst.run [.io wr, .io cross, .io rd] 0x101246 start
      | throw (IO.userError s!"timer burst {n}")
    require s!"timer replies {n}" (match replies with
      | [.written, .writeFault (.fault .permission 1), .read (.ok 0x5a)] => true
      | _ => false)
    let job := BootPair.token false
    require s!"timer state {n}" (pc == 0x101246 &&
      ServicePilotLiveDecode.bytes start 0xfffff != 0x5a &&
      ServicePilotLiveDecode.bytes x 0xfffff == 0x5a &&
      x.m.mem BootInterrupt.current == job && x.m.cr3 == 0x102000 &&
      x.m.mem (job+8) == x.m.cr3 && x.m.mem (job+40) == n)
    let some r := ServicePilotHandler.handle b x | throw (IO.userError s!"timer {n}")
    require s!"timer {n}" (r.eoi && r.remaining == n-1 &&
      decide (r.dest = if n == 1 then .retire else .dispatch))
    if n == 1 then
      let badCS := {x with m := {x.m with mem := fun a =>
        if a == (x.m.reg 4 + 24) then 8 else x.m.mem a}}
      require "timer saved CS" (ServicePilotHandler.handle b badCS).isNone
      require "timer root" (ServicePilotHandler.handle b {x with m := {x.m with cr3 := 0x103000}}).isNone
      require "timer opcode" (ServicePilotHandler.handle (b.set! 0x1246 0xcc) x).isNone

#print axioms checkExpiration

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: Check.lean resident.elf")
  let b ← IO.FS.readBinFile path
  require "whole file identity" (b == ServiceResidentWitnessElf.resident)
  require "ELF layout" (ServiceResidentImage.layout b)
  require "page tables and user mappings" (ServiceResidentPages.check b)
  require "startup" (ServiceResidentImage.startup b)
  require "native guest and retirement" (ServiceResidentImage.guest b)
  require "controller calls and generated scheduler" (ServiceResidentImage.linked b)
  require "aggregate" (ServiceResidentImage.check b)
  -- Exercise each sub-check independently of the full-file identity guard.
  for off in [0x1010,0x10c9,0x1383] do
    require "startup mutation" (!ServiceResidentImage.startup (b.set! off (b[off]! ^^^ 1)))
  for off in [0x18,0x40,0x4000,0x7008,0xa008,0xe000,0x10000,0x14008] do
    require "layout mutation" (!ServiceResidentPages.check (b.set! off (b[off]! ^^^ 1)))
  for off in [0x1239,0x1310,0x1337,0x140f,0x151d,0x15a4,0x1670,0x16c0,0x19030] do
    require "guest mutation" (!ServiceResidentImage.guest (b.set! off (b[off]! ^^^ 1)))
  for (pc,_) in ServiceResidentImage.calls do
    let off := ServiceResidentImage.offset pc
    for i in [off:off+5] do
      require "call mutation" (!ServiceResidentImage.linked (b.set! i (b[i]! ^^^ 1)))
  for i in [0x18c40:0x18cef] do
    require "scheduler mutation" (!ServiceResidentImage.linked (b.set! i (b[i]! ^^^ 1)))
  for (name, test, ranges) in [
      ("stack setup", Prologue.code, [(0x182bb,0x182c0),(0x183f4,0x1841b)]),
      ("scheduler caller", Scheduler.windows, [(0x18180,0x181ae),(0x181c0,0x181dd),
        (0x184a6,0x184c0),(0x184c5,0x184d4),(0x1851e,0x185ad),(0x18af0,0x18b26)]),
      ("admission", Admission.templates, [(0x184c0,0x184ce),(0x1851e,0x1853e),
        (0x185bb,0x186f2),(0x18805,0x1880a),(0x189b8,0x189bf),(0x18b51,0x18b64)]),
      ("staging readback", ServiceResidentReset.check, [(0x18713,0x18784)]),
      ("controller return", Return.code, [(0x13d5,0x13da),(0x18b90,0x18bac),
        (0x18bf4,0x18c19),(0x18450,0x1847b),(0x1848b,0x1848f)]),
      ("idle IRQ and restore", ServiceResidentIdle.check, [(0x15f9,0x1624),(0x163d,0x1643),
        (0x18124,0x18129),(0x1847f,0x18484)]),
      ("terminal erasure", ServiceResidentWipe.check, [(0x13da,0x13e8),(0x1629,0x163d),(0x18000,0x180b3)])] do
    require name (test b)
    for (a,z) in ranges do
      for i in [a:z] do
        require s!"{name} mutation at offset {i}" (!test (b.set! i (b[i]! ^^^ 1)))
  checkInterrupt b
  checkExpiration b
  checkPrime b
  checkBus b
  checkScrub b
  IO.println s!"PASS: all {b.size} resident bytes match Lean, checked roots, guest, scheduler, idle and terminal controls"
