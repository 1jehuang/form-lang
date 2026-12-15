import FormLang.Architecture.ServicePlatformDoneFrame
import FormLang.Architecture.ServicePlatformDoneLoop
import FormLang.Architecture.ServicePlatformDoneExit
import FormLang.Architecture.ServicePlatformDoneCuts
import FormLang.Architecture.ServicePlatformDoneStop
import FormLang.Architecture.ServicePlatformDoneCursor

/-! Execute the final message from the actual post-dispatch word image.
The stop criterion is the debug OUT. HLT is a separate projected fallthrough. -/
namespace FormLang.Architecture.ServicePlatformDone
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Backend.X64StagedRun (wire)
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open BootSerialReturn (S Within Uart)
open ServicePlatformDma (Schedule Batch requests)
open ServicePlatformInitBytes (byte)
open ServicePlatformRun (Started)
open ServicePlatformFinalRun (End)
open ServicePlatformFinal (Complete total)
open ServicePlatformDoneLive (start Off)
open ServicePlatformDoneStep (Path step)
open ServicePortLog (writes)

variable {initial ram : Bytes} {x : XSt} {B k j : Nat} {lsr gf : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch : St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {s : Schedule} {last : Batch} {t : Tenant} {r : End}

/-- The budget through OUT uses the same read indices as the two rows.
It does not depend on the choice of DMA schedule or warm root. -/
def fuel (p : ServiceRun.Pair staged B lsr) (j : Nat) :=
  173 + 3 * (j - (p.a.t.reads + p.d.t.reads))

structure Report (p : ServiceRun.Pair staged B lsr) (j : Nat) (r : End) (u : S) : Prop where
  trace : Path lsr (start r) u (fuel p j)
  pc : u.pc = 0x10106a
  event : u.log.getLast? = some (.wr 0xf4 16)
  reads : u.reads = j
  written : writes u.log = wire
  eax : u.x.r 0 = 16
  released : ServiceCertificate.released staged (2 * u.x.r 0 + 1) (writes u.log) =
    some (some 42,some 255)
  before : ∀ i, i < fuel p j → ∀ v, Path lsr (start r) v i →
    Uart v ∧ ∃ tail, wire = writes v.log ++ tail
  frame : Off (start r) u
  price : fuel p j + 3 * (r.first.reads+r.second.reads) = 173 + 3*j
  bounds : 218 ≤ fuel p j ∧ fuel p j ≤ 173 + 45 * B
  fallthrough : ∃ z, step lsr u = some z ∧ z.pc = 0x10106b ∧ z.log = u.log ∧
    z.reads = u.reads ∧ z.x = u.x

private theorem earlier {a m : S} {n : Nat} (pre : Path lsr a m n)
    (live : ServicePlatformDoneLive.Live m) (pc : m.pc = 0x101066)
    (wr : writes m.log = wire) (i : Nat) (lt : i < n+2) (v : S) (cut : Path lsr a v i) :
    Uart v ∧ ∃ tail, wire = writes v.log ++ tail := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,mov,_,_⟩ := ServicePlatformDoneDecode.sites live.text
  have next := pre.append (Path.one (ServicePlatformDoneStep.site lsr pc (by decide) mov))
  rw [← wr]
  exact ServicePlatformDoneMonotone.segment (t := ServicePlatformDoneStep.act m 2 .copy) next cut (show i ≤ n+1 by omega) live.uart

theorem execute_at {B lsr j} {r : End} (p : ServiceRun.Pair staged B lsr) (w : Within B lsr)
    (live : ServicePlatformDoneLive.Live (start r)) (pc : (start r).pc = 0x101044)
    (ok : ServicePlatformFinalConsole.Checked lsr B r.first r.second j)
    (cursor : ServicePlatformQueue.cursor lsr B 0 (ServicePlatformFinalReply.rows r) =
      some (r.first.reads + r.second.reads))
    (reads : r.first.reads + r.second.reads = p.a.t.reads + p.d.t.reads) :
    ∃ u, Report p j r u := by
  have logs : writes (start r).log = ServicePlatformFinalReply.rows r := by
    simp [ServicePlatformDoneLive.start, writes, ServicePlatformFinalReply.rows]
  obtain ⟨m,n,pre,ip,bx,liveM,off,cur,bytes,price⟩ := ServicePlatformDoneLoop.banner w live pc
  obtain ⟨u,z,path,stop,log,rd,eax,keep,halt,next,sameLog,sameRd,sameX⟩ :=
    ServicePlatformDoneExit.exit lsr liveM ip bx
  obtain ⟨eq,lo,hi⟩ := ServicePlatformDoneCursor.agree_at ok cursor cur
  change n + 3 * (r.first.reads+r.second.reads) = 171 + 3*m.reads at price
  have len : fuel p j = n+2 := by
    rw [fuel, ← reads]; omega
  have livebytes : writes m.log = wire := by rw [bytes,logs]; exact ok.wire
  have finalbytes : writes u.log = wire := by
    rw [log, ← livebytes]; simp [writes]
  refine ⟨u,?_,stop,?_,rd.trans eq,finalbytes,eax,?_,?_,off.trans keep,?_,?_,
    z,halt,next,sameLog,sameRd,sameX⟩
  · rw [len]; exact pre.append path
  · rw [log]; simp
  · rw [eax,finalbytes]; exact ServicePlatformRun.release.mpr ⟨rfl,rfl,rfl,rfl⟩
  · rw [len]; exact earlier pre liveM ip livebytes
  · omega
  · omega

theorem execute (h : Complete ram x scratch gf retire p k j s last t r) (w : Within B lsr) :
    ∃ u, Report p j r u := by
  obtain ⟨live,pc,_⟩ := ServicePlatformDoneLive.initial h
  exact execute_at p w live pc h.checked (ServicePlatformFinalReply.cursor h)
    (ServicePlatformDoneCursor.reads h)

theorem Report.exact {u : S} (d : Report p j r u) (i : Nat) :
    ServicePlatformDoneStop.attempt lsr i (start r) =
      if i = fuel p j then some u else none := by
  obtain ⟨z,next,pc,_⟩ := d.fallthrough
  exact ServicePlatformDoneStop.exact_run d.trace d.pc d.event
    (fun k hk v cut => (d.before k hk v cut).1) next pc i

theorem Report.hlt {u : S} (d : Report p j r u) :
    ∃ z : S, z.pc = 0x10106b ∧ z.log = u.log ∧ z.reads = u.reads ∧ z.x = u.x ∧
      ∀ i, ServicePlatformDoneCuts.attempt lsr i (start r) =
        if i = fuel p j + 1 then some z else none := by
  obtain ⟨z,next,pc,log,reads,cpu⟩ := d.fallthrough
  exact ⟨z,pc,log,reads,cpu,ServicePlatformDoneCuts.exact_run (d.trace.append (.one next)) pc⟩

#print axioms execute_at
#print axioms execute
#print axioms Report.exact
#print axioms Report.hlt
end FormLang.Architecture.ServicePlatformDone
