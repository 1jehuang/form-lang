import FormLang.Architecture.ServicePlatformSecondBytes
import FormLang.Architecture.ServicePlatformSecondPaid

/-! B's INT consumes the user fetch following the A-to-B handoff. The
interrupt input and its seven saved words come from that RAM, not a
fresh copy of the pair image. As for A, delivery assumes a working TR,
legal flat data accesses and no interference between the modeled stages.
The live gate endpoint precedes CLD. -/
namespace FormLang.Architecture.ServicePlatformSecond
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformRun (Started)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformInitBytes (byte)
open ServicePlatformPeerPaid renaming post → afterFetch
open ServicePlatformPeer (Resumed)
open ServicePlatformIntDelivery (Normal event)
open ServicePlatformSnapshot (image)

variable {initial ram : Bytes} {x w : XSt} {mode : ServiceModeSwitch.Input}
  {B k : Nat} {lsr gf : Nat → Nat} {retire : BootInterrupt.Hook} {scratch : St}
  {p : ServiceRun.Pair staged B lsr} {o q : Output} {e d : Event}

/-- B's low supervisor walk is marked by its own restore. In particular
this does not require B's entries to be warm on entry to A. -/
theorem live (r : Resumed ram x scratch gf retire p o e w q) :
    ServicePlatformIntLive.Live ram q (afterFetch (byte w)) true := by
  obtain ⟨reg,desc,gate,code⟩ := ServicePlatformSecondBytes.lookup r
  have read (a : Nat) (hi : a+8 ≤ 0x103000) : word (afterFetch (byte w)) a = word q.ram a := by
    rw [r.returned.bytes]
    apply ServicePlatformYieldState.agree
    intro j lo hi'
    have eq (m : Bytes) : ServicePlatformUserTextWalk.post m .b j = m j :=
      ServicePlatformPeerFetch.off m .b j (.inl (by change j < 0x10d000; omega))
    rw [afterFetch,eq,eq]
  refine ⟨reg,desc,gate,(read _ (by decide)).trans r.returned.current,
    (read _ (by decide)).trans r.returned.tss,code,?_,r.tables,r.fetch⟩
  exact ServicePlatformIntMarks.marked .b (ServicePlatformPeerEffect.armed
    (ServicePlatformPeerEffect.published (byte w)))

/-- Compare exactly the interrupt used in the second yield of this pair. -/
def Agrees (p : ServiceRun.Pair staged B lsr) (code : ByteArray) (x : XSt) (scratch : St)
    (gf : Nat → Nat) (retire : BootInterrupt.Hook) (o : Output) (e : Event) (w : XSt)
    (q : Output) (d : Event) :=
  ∃ irq y z v x' y' z' w' u,
    ServicePlatformPeerEntry.Linked p code x scratch gf retire o e w q irq y z v x' y' z' w' u ∧
    ServicePlatformIntObserve.MatchAt true (d.kernel q.cpu) x'

private theorem agrees (h : ServicePlatform.Handoff initial ram)
    (r : Resumed ram x scratch gf retire p o e w q)
    (norm : Normal q gf (afterFetch (byte w)) d true) (pad : Bytes) :
    Agrees p (image ram pad) x scratch gf retire o e w q d := by
  obtain ⟨irq,y,z,v,x',y',z',w',u,link⟩ := r.joined pad
  refine ⟨irq,y,z,v,x',y',z',w',u,link,?_⟩
  have cert := (ServicePlatformSnapshot.admitted h pad).1
  have actual := ServicePlatformIntDelivery.invoke_at true cert r.returned.first r.returned.top
    gf (afterFetch (byte w))
  exact ServicePlatformIntObserve.compare_at true (w := d.kernel q.cpu) r.returned.first
    r.returned.top cert norm.regs norm.df norm.aligned link.2.2.2.2.2.2 actual

structure Delivered (ram : Bytes) (x : XSt) (scratch : St) (gf : Nat → Nat)
    (retire : BootInterrupt.Hook) (p : ServiceRun.Pair staged B lsr)
    (o : Output) (e : Event) (w : XSt) (q : Output) (d : Event) : Prop where
  resumed : Resumed ram x scratch gf retire p o e w q
  live : ServicePlatformIntLive.Live ram q (afterFetch (byte w)) true
  applyGate : ServicePlatformIntRun.deliverAt true q gf 128 2 (afterFetch (byte w)) = some d
  run : ServicePlatformIntRun.runAt true q gf = some d
  normal : Normal q gf (afterFetch (byte w)) d true
  bytes : d.ram = ServicePlatformIntFrame.saved (afterFetch (byte w)) q.user
  outside : ∀ a, a < 0x116fc8 ∨ 0x117000 ≤ a → d.ram a = afterFetch (byte w) a
  tables : ServicePlatformUserTables.Tables d.ram
  quota : ∀ a, ServiceLoaderTrace.QuotaKey a → a%8 = 0 → word d.ram a = x.m.mem a
  held : ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view d.ram) i 1 false
  saved : ∀ j, j < 22 → word d.ram (0x10cf50+8*j) = word (byte w) (0x10cf50+8*j)
  agree : ∀ pad, Agrees p (image ram pad) x scratch gf retire o e w q d

private theorem assemble (h : ServicePlatform.Handoff initial ram)
    (r : Resumed ram x scratch gf retire p o e w q)
    (l : ServicePlatformIntLive.Live ram q (afterFetch (byte w)) true)
    (gate : ServicePlatformIntRun.deliverAt true q gf 128 2 (afterFetch (byte w)) = some d)
    (run : ServicePlatformIntRun.runAt true q gf = some d)
    (norm : Normal q gf (afterFetch (byte w)) d true)
    (bytes : d.ram = ServicePlatformIntFrame.saved (afterFetch (byte w)) q.user) :
    Delivered ram x scratch gf retire p o e w q d := by
  have off (a : Nat) (sep : a < 0x116fc8 ∨ 0x117000 ≤ a) : d.ram a = afterFetch (byte w) a := by
    rw [bytes]
    exact ServicePlatformIntFrame.off_at true _ r.returned.top a sep
  have paid := ServicePlatformSecondPaid.paid r off
  refine ⟨r,l,gate,run,norm,bytes,off,?_,paid.1,paid.2.1,paid.2.2,agrees h r norm⟩
  rw [bytes]
  exact ServicePlatformIntFrame.tables_at true r.tables r.returned.top

theorem deliver (h : ServicePlatform.Handoff initial ram)
    (r : Resumed ram x scratch gf retire p o e w q) :
    ∃ d, Delivered ram x scratch gf retire p o e w q d := by
  have l := live r
  have init := r.returned.first
  have top := r.returned.top
  have root := r.returned.switched.root
  have norm := ServicePlatformIntDelivery.normalized_at true init top l gf
  exact ⟨event q gf (afterFetch (byte w)) true,assemble h r l
    (ServicePlatformIntDelivery.deliver_at true h root init.user top l gf)
    (ServicePlatformIntDelivery.execute_at true h root init.user top l gf) norm rfl⟩

def execute (ram : Bytes) (scratch : St) (gf : Nat → Nat) (ts : List Tenant) (t : Tenant) :=
  (ServicePlatformPeer.execute ram scratch gf ts t).bind fun q => ServicePlatformIntRun.runAt true q gf

theorem first (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (ts : List Tenant) (t : Tenant)
    (len : ts.length = k+49) :
    ∃ o e w q d, ServicePlatformFirst.Entry ram x scratch gf retire p ts t o ∧
      ServicePlatformYield.execute ram scratch gf ts t = some w ∧
      ServicePlatformPeer.execute ram scratch gf ts t = some q ∧
      ServicePlatformPeer.instruction ram scratch gf ts t = some (.int 128,2,afterFetch (byte w)) ∧
      Delivered ram x scratch gf retire p o e w q d ∧ execute ram scratch gf ts t = some d := by
  obtain ⟨o,e,w,q,entry,selected,r,run,read⟩ := ServicePlatformPeer.first h start ts t len
  obtain ⟨d,done⟩ := deliver h r
  exact ⟨o,e,w,q,d,entry,selected,run,read,done,by rw [execute,run,Option.bind_some,done.run]⟩

theorem exact_length (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (ts : List Tenant) (t : Tenant) :
    (execute ram scratch gf ts t).isSome ↔ ts.length = k+49 := by
  constructor
  · intro ok
    apply (ServicePlatformYield.exact_length h start ts t).mp
    cases eq : ServicePlatformYield.execute ram scratch gf ts t with
    | none => simp [execute,ServicePlatformPeer.execute,eq] at ok
    | some => rfl
  · intro len
    obtain ⟨_,_,_,_,_,_,_,_,_,_,run⟩ := first h start ts t len
    exact Option.isSome_iff_exists.mpr ⟨_,run⟩

#print axioms live
#print axioms deliver
#print axioms first
#print axioms exact_length
end FormLang.Architecture.ServicePlatformSecond
