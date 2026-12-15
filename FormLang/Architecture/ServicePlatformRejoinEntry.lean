import FormLang.Architecture.ServicePlatformRejoinFrame
import FormLang.Architecture.ServicePlatformRejoinData
import FormLang.Architecture.ServicePlatformRejoinGuest

/-! Restore A after both yields. The reference frame is the one saved by A,
not the initial PT_LOAD frame. Use B's actual dispatcher bytes as the baseline
for the three supervisor walks. No register or stack is reinitialized. -/
namespace FormLang.Architecture.ServicePlatformRejoinEntry
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.X86Trap (St)
open BootCallSite (reload service)
open ServicePlatformInitBytes (byte)
open ServicePlatformFirstFrame (observed)
open ServicePlatformFirstData (replace)
open ServicePlatformFirstGDT (Allowed)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformPeerSetup (Setup setup_at)
open ServicePlatformPeerSwitch (Switched preparedAt)
open ServicePlatformPeerEffect (finalRamAt)
open ServicePlatformPeerEntry (Linked restored_at result_at allowed_view)
open ServicePlatformSnapshot (image)
open ServicePlatformBack (Selected)
open ServiceStart (Initial)

variable {initial ram m : Bytes} {x w v : XSt} {u scratch : St} {o q : Output} {e d : Event}
  {B : Nat} {lsr gf : Nat → Nat} {retire : BootInterrupt.Hook} {p : ServiceRun.Pair staged B lsr}

/-- Read the saved frame through the memory in which the restore runs. -/
private theorem retained {z : XSt}
    (r : BootRestore.Retained false z (replace v (byte v))) :
    BootRestore.Retained false z (replace (preparedAt false v) (finalRamAt false (byte v))) := by
  intro j hj
  refine Eq.trans ?_ (r j hj)
  change word (finalRamAt false (byte v)) (0x10cf50 + 8*j) = word (byte v) _
  apply ServicePlatformYieldState.agree
  intro k lo hi
  apply ServicePlatformPeerEffect.frame_at false _ _ _ (by omega) (by omega)
  intro t l hl
  cases t <;> simp only [Sys.KBootPages.root] <;> omega

private theorem gdt (a : Setup (byte v) v false) (f : ServicePlatformRejoinData.Data ram (byte v))
    (addr : Nat) (lo : 0x101070 ≤ addr)
    (hi : addr+8 ≤ 0x1010b0 ∧ (addr+8 ≤ 0x10109a ∨ 0x1010a0 ≤ addr)) :
    word (finalRamAt false (byte v)) addr = word ram addr :=
  (a.live.kept.gdt addr lo hi).trans (f.gdt addr lo hi)

private theorem shim (h : ServicePlatform.Handoff initial ram) (a : Setup (byte v) v false)
    (f : ServicePlatformRejoinData.Data ram (byte v)) :
    ServiceLoader.block (finalRamAt false (byte v)) 0x200000 80 = Guest.Shim.expected := by
  have guest := (ServiceLoader.code staged_receipt ram).2
  rw [ServicePlatform.reload h] at guest
  exact a.live.kept.shim.trans (f.shim.trans (guest.trans
    (eq_of_beq Backend.X64StagedPolicy.staged_shim)))

private theorem user_view {i : Bool} (init : Initial i {u with rip := 0x200000}) (n : Bytes) :
    Initial i {(observed n u) with rip := 0x200000} :=
  ⟨init.regs,rfl,init.cs,init.flags,init.sp,init.ss,init.user⟩

private theorem top_view (i : Bool) (h : word m 0x1010c4 = BootPair.token i + 16384) (u : St) :
    8 * (observed m u).rsp0 = BootPair.token i + 16384 := by
  change 8 * (word m 0x1010c4 / 8) = _
  rw [h]; cases i <;> rfl

structure Returned (v : XSt) (scratch : St) (out : Output) (i : Bool := false) : Prop where
  execute : ServicePlatformPeerResume.runAt i v scratch = some out
  switched : Switched v out.cpu i
  bytes : out.ram = finalRamAt i (byte v)
  words : out.cpu.m.mem = word out.ram
  current : word out.ram 0x101128 = BootPair.token i
  tss : word out.ram 0x1010c4 = BootPair.token i + 16384
  top : 8 * out.user.rsp0 = BootPair.token i + 16384
  allowed : Allowed out.ram out.user
  pc : out.user.rip = 0x200002
  fields : Initial i {out.user with rip := 0x200000}
  shim : ServiceLoader.block out.ram 0x200000 80 = Guest.Shim.expected
  tables : ServicePlatformUserTables.Tables out.ram

/-- Both delayed returns consume the saved frame of the job that yielded.
Only its memory is rebased onto the selected machine. -/
theorem restore (i : Bool) {code : ByteArray} {target : XSt} {r : St}
    (h : ServicePlatform.Handoff initial ram) (cert : PairedImage.accept code = true)
    (a : Setup (byte v) v i)
    (gd : ∀ j, 0x101070 ≤ j → (j+8 ≤ 0x1010b0 ∧ (j+8 ≤ 0x10109a ∨ 0x1010a0 ≤ j)) →
      word (finalRamAt i (byte v)) j = word ram j)
    (text : ServiceLoader.block (finalRamAt i (byte v)) 0x200000 80 = Guest.Shim.expected)
    (keep : BootRestore.Retained i target (replace (preparedAt i v) (finalRamAt i (byte v))))
    (done : BootRestore.execute code (BootRestore.view target i scratch) = some r)
    (ip : r.rip = 0x200002) (init : Initial i {r with rip := 0x200000}) :
    ∃ out, Returned v scratch out i ∧
      out.user = observed out.ram {r with mem := (BootRestore.view out.cpu i scratch).mem} := by
  have exec := BootRestore.transfer cert keep done
  rw [BootRestore.execute, PairedImage.restore_site cert] at exec
  let n := finalRamAt i (byte v)
  let cpu := replace (preparedAt i v) n
  let u := {r with mem := (BootRestore.view cpu i scratch).mem}
  have iu : Initial i {u with rip := 0x200000} :=
    ⟨init.regs,rfl,init.cs,init.flags,init.sp,init.ss,init.user⟩
  have ok := ServicePlatformFirstGDT.returned_at i (u := u) h gd iu ip
  obtain ⟨current,tss⟩ := ServicePlatformPeerEffect.readback_at i (byte v)
  exact ⟨⟨cpu,n,observed n u⟩,⟨result_at i a (restored_at i a.code exec ok),
    a.switched.replace n,rfl,rfl,current,tss,top_view i tss u,allowed_view ok,ip,
    user_view (u := u) iu n,text,a.live.tables⟩,rfl⟩

/-- Keep the same paired continuation. Rebasing changes memory, not the
projected guest's registers. This is not equality of physical cache states. -/
def Joined (p : ServiceRun.Pair staged B lsr) (code : ByteArray) (x : XSt) (scratch : St)
    (gf : Nat → Nat) (retire : BootInterrupt.Hook) (o : Output) (e : Event) (w : XSt) (q : Output)
    (d : Event) (v : XSt) (out : Output) :=
  ∃ irq y z b x' y' z' r t,
    Linked p code x scratch gf retire o e w q irq y z b x' y' z' r t ∧
    ServicePlatformIntObserve.MatchAt true (d.kernel q.cpu) x' ∧
    ServicePlatformBackAgreement.Compared v z' ∧
    out.user = observed out.ram {r with mem := (BootRestore.view out.cpu false scratch).mem} ∧
    ∀ mem, Guest.Shim.resume (ServiceRun.firstUser staged mem) out.user =
      {p.a.guest.x with m := {p.a.guest.x.m with mem := mem}}

theorem enter (h : ServicePlatform.Handoff initial ram)
    (s : Selected ram x scratch gf retire p o e w q d v) (pad : Bytes) :
    ∃ out, Returned v scratch out ∧ Joined p (image ram pad) x scratch gf retire o e w q d v out := by
  have previous := s.delivered.resumed.selected
  have f := ServicePlatformRejoinData.data s previous.root
  have a : Setup (byte v) v false := setup_at false ⟨f.tables,f.code,fun _ _ => rfl⟩ f.root s.live
  obtain ⟨irq,y,z,b,x',y',z',r,t,l,obs,cmp⟩ := s.agree pad
  have cert := (ServicePlatformSnapshot.admitted h pad).1
  have tail := l.2.2.2.1
  have done := tail.2.2.2.2.1
  obtain ⟨ip,init⟩ := ServicePlatformRejoinFrame.resumed cert previous.initial l.2.2.1
    tail.2.2.2.1.peer done
  obtain ⟨out,ret,eq⟩ := restore false h cert a (gdt a f) (shim h a f) (retained cmp.retained)
    done ip init
  refine ⟨out,ret,irq,y,z,b,x',y',z',r,t,l,obs,cmp,eq,?_⟩
  rw [eq]
  exact ServicePlatformRejoinGuest.rebase l out.ram (BootRestore.view out.cpu false scratch).mem

#print axioms restore
#print axioms enter
end FormLang.Architecture.ServicePlatformRejoinEntry
