import FormLang.Architecture.ServiceResidentResetRun
import FormLang.Architecture.ServiceResidentStage

/-!
Compose the paid staging loop, normal guest and caller's staging reset.
The temporary normalized page-table representation is restored only after
the readback, retaining the access and dirty bits from the additional walks.
The fill schedule represents sequential translation, not extra instructions.
Assume stable translations until the uses, no asynchronous changes, successful
supervisor accesses and the normal guest path's projected INT delivery.
-/
namespace FormLang.Architecture.ServiceResidentReset
open Backend.X64 Sys.KService ServiceResidentWitnessElf
open ServicePilotNormal (Execution)
open ServicePilotExitBridge (Supervisor)
open ServicePilotResetHits (fills fills_hit fills_preserved Preserved)
open ServicePilotRestoreRaw (raw off)
open ServicePilotRecurring (Cleared counter)
open Scrub.Low (byte)
open X86 (vpn)
open BootPair (token)

variable {x c out y z : XSt} {q : Request} {i n : Nat}
  {scratch u : Sys.X86Trap.St} {mem : BootByteWalk.Bytes} {gf : Nat → Nat}

private theorem supervisor {b t} (s : Supervisor b t)
    (r : ServicePilotResetRetention.Retained b t out) : Supervisor b out := by
  refine ⟨⟨s.live.certified,r.tables,?_⟩,r.psc,r.cpl.trans s.cpl⟩
  rw [X86.root,r.cr3]; exact s.live.activeRoot

/-- The stack may straddle a page. So does the 2 KiB staging area. -/
def pages (sp : Nat) :=
  [vpn (sp-56), vpn (sp+47), vpn 0x11b900, vpn 0x11c0ff].eraseDups

def prime (out : XSt) := fills out (pages (out.r RSP))

private theorem translations (s : Supervisor resident out) (room : Stack out) :
    Warm (prime out) := by
  have p := fills_preserved s.live s.psc (pages (out.r RSP))
  have lo := room.lo
  have hi := room.hi
  constructor
  · intro a low high w
    change (fills out (pages (out.r RSP))).r RSP - 56 ≤ a at low
    change a < (fills out (pages (out.r RSP))).r RSP + 48 at high
    rw [p.regs] at low high
    refine fills_hit s.live s.psc s.cpl _ (by omega) w (.inl ?_)
    simp only [pages,List.mem_eraseDups,List.mem_cons,List.not_mem_nil,or_false,vpn]
    omega
  · intro a low high w
    refine fills_hit s.live s.psc s.cpl _ (by omega) w (.inl ?_)
    simp only [pages,List.mem_eraseDups,List.mem_cons,List.not_mem_nil,or_false,vpn]
    omega

private theorem prepare (r : ServiceResidentStage.Ready x)
    (h : ServiceResidentStage.Handoff q x c) (start : x.r 9 = 0)
    (sup : Supervisor resident out) (result : ServicePilotNormal.Result q c out) :
    Ready (prime out) ∧ Preserved resident out (prime out) ∧ (prime out).r RSP = x.r RSP := by
  have p : Preserved resident out (prime out) := fills_preserved sup.live sup.psc _
  have lo := r.lo
  have hi := r.hi
  have ret : out.r RSP = x.r RSP := by rw [result.sp,h.sp]; omega
  have sp : (prime out).r RSP = x.r RSP := by rw [p.regs,ret]
  have st : Stack out := by constructor <;> rw [ret] <;> first | exact r.align | omega
  have stack : Stack (prime out) := by constructor <;> rw [sp] <;> first | exact r.align | omega
  have slot (d : Nat) : (prime out).m.mem ((prime out).r RSP + d) = c.m.mem (x.r RSP + d) := by
    rw [sp,p.stack _ (by omega),result.above _ (by rw [h.sp]; omega)]
  refine ⟨⟨⟨stack,translations sup st,(slot 24).trans h.save10⟩,?_⟩,p,sp⟩
  rw [slot,h.save9,start]; rfl

/-- Complete retains the actual reset trace and the guest-to-caller
handoff. The new input condition is available without reloading the ELF. -/
structure Complete (q : Request) (x c out y : XSt) : Prop where
  trace : Trace resident (prime out) 0x11ea01 y 4126
  pre : Ready (prime out)
  post : Post (prime out) y
  returnPC : c.m.mem (c.r RSP) = 0x11e713
  sp : y.r RSP = x.r RSP
  extra : y.r 8 = x.r 8 % 256
  pair : y.r 0 = out.r 0 ∧ y.r 2 = out.r 2
  answer : Guest.Low.Wrapper.response y = ServiceResidentCalls.expected q
  canonical : (y.r 0 = 0 ∧ y.r 2 = 0) ∨ (y.r 0 = 1 ∧ y.r 2 < 256)
  erased : Cleared (raw y c.m.mem)
  clean : ∀ a, 0x11b900 ≤ a → a < 0x11c100 → byte (raw y c.m.mem) a = 0
  kept : Protected x (raw y c.m.mem)
  frame : ∀ a, 0x11b020 ≤ a → (a < 0x11b900 ∨ 0x11c100 ≤ a) →
    (raw y c.m.mem).m.mem a = x.m.mem a
  reenter : ServiceResidentStage.Ready (raw y c.m.mem)
  count : counter (raw y c.m.mem) = (counter x + 1) % W64
  idle : (raw y c.m.mem).m.mem 0x113000 = out.m.mem 0x113000

private theorem retained (p : Preserved resident out (prime out))
    (post : Post (prime out) y) :
    BootCacheLive.Tables resident y.m.mem ∧
    ∀ a, 0x107000 ≤ a → a < 0x10d000 ∨ 0x117000 ≤ a ∧ a ≤ 0x117018 →
      (raw y c.m.mem).m.mem a = (raw out c.m.mem).m.mem a := by
  have lo := post.stack.lo
  constructor
  · apply ServicePilotFetchResidue.tables_agree p.live.tables
    intro t a ht
    have h := ServicePilotKeptMasked.tableByte_masked ht
    unfold ServicePilotKeptMasked.Masked at h
    exact post.frame _ (by unfold Written; omega)
  · intro a low range
    have away : ¬ServicePilotKeptMasked.Masked a := by unfold ServicePilotKeptMasked.Masked; omega
    rw [off _ _ away,off _ _ away,post.frame _ (by unfold Written; omega)]
    exact range.elim (p.data _ low) (fun e => p.stack _ e.1)

private theorem reuse (r : ServiceResidentStage.Ready x)
    (h : ServiceResidentStage.Handoff q x c)
    (g : ServiceResidentCalls.Reused resident q c (raw out c.m.mem))
    (p : Preserved resident out (prime out)) (post : Post (prime out) y) (sp : y.r RSP = x.r RSP) :
    ServiceResidentStage.Ready (raw y c.m.mem) ∧ Cleared (raw y c.m.mem) ∧
    counter (raw y c.m.mem) = (counter x + 1) % W64 := by
  obtain ⟨tables,keep⟩ := retained (c := c) p post
  have tk : token false = 0x109000 := rfl
  have rsp : (raw y c.m.mem).r RSP = x.r RSP := sp
  refine ⟨⟨⟨ServicePilotRestoreRaw.byteTables tables _,?_⟩,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · exact (keep _ (by omega) (by omega)).trans g.source.root
  · exact (keep _ (by omega) (by omega)).trans g.peer
  · exact (keep _ (by decide) (by decide)).trans g.vector
  · rw [rsp]; exact r.lo
  · rw [rsp]; exact r.hi
  · rw [rsp]; exact r.align
  · intro a l u
    rw [byte,keep _ (by unfold cell; omega) (by unfold cell; omega)]
    exact g.clean.arena a l u
  · intro a l u
    rw [byte,keep _ (by unfold cell; omega) (by unfold cell; omega)]
    exact g.clean.frame a l u
  · exact (keep _ (by decide) (by decide)).trans g.clean.token
  · have cc : counter c = counter x := h.counter
    rw [← cc,← g.count]
    exact keep _ (by decide) (by decide)

private theorem untouched (r : ServiceResidentStage.Ready x)
    (h : ServiceResidentStage.Handoff q x c)
    (result : ServicePilotNormal.Result q c out)
    (p : Preserved resident out (prime out)) (post : Post (prime out) y) (sp : (prime out).r RSP = x.r RSP)
    (a : Nat) (lo : 0x11b020 ≤ a) (away : a < 0x11b900 ∨ 0x11c100 ≤ a) :
    (raw y c.m.mem).m.mem a = x.m.mem a := by
  have hi := r.hi
  rw [off _ _ (by unfold ServicePilotKeptMasked.Masked; omega),
    post.frame _ (by unfold Written; omega),p.stack _ (by omega),
    result.above _ (by rw [h.sp]; omega)]
  exact h.frame _ lo away

/-- Reset from the actual retirement, even when the restored trap state differs
from the state used at entry. -/
theorem at_endpoint {q x c out scratch u z v mem gf}
    (r : ServiceResidentStage.Ready x)
    (h : ServiceResidentStage.Handoff q x c) (start : x.r 9 = 0)
    (a : ServicePilotNormal.Started resident q c scratch u)
    (p : ServicePilotRetirement.Endpoint resident q (ServicePilotNormal.guest resident c u) z)
    (e : ServicePilotRetirement.Completed resident q (ServicePilotNormal.guest resident c u) z v mem gf out) :
    ∃ y, Complete q x c out y := by
  have sup := supervisor e.terminal.toSupervisor (ServicePilotRecurring.retained_at resident_checks a.context p e)
  have result := (a.finish e).2
  have g := ServiceResidentCalls.reuse_at resident_checks a p e
  obtain ⟨pre,p,sp⟩ := prepare r h start sup result
  obtain ⟨y,t,post⟩ := execute resident_check pre
  have rsp := post.sp.trans sp
  obtain ⟨ready,erased,count⟩ := reuse r h g p post rsp
  have frame := untouched r h result p post sp
  have pair : y.r 0 = out.r 0 ∧ y.r 2 = out.r 2 := by rw [post.pair.1,post.pair.2,p.regs]; exact ⟨rfl,rfl⟩
  refine ⟨y,t,pre,post,by rw [h.sp,h.ra],rsp,?_,pair,?_,?_,erased,?_,
    protected_of_frame frame,frame,ready,count,?_⟩
  · have lo := r.lo
    rw [post.extra,sp,byte,p.stack _ (by unfold cell; omega),
      result.above _ (by rw [h.sp]; unfold cell; omega)]
    exact h.save8
  · rw [Guest.Low.Wrapper.response,pair.1,pair.2]; exact result.answer
  · rw [pair.1,pair.2]; exact result.canonical
  · intro a lo hi
    rw [ServicePilotRestoreRaw.private_byte _ _ _ (.inr (.inr (by omega)))]
    exact post.clean.bytes _ lo hi
  · refine (off _ _ (by decide)).trans ((post.frame _ ?_).trans (p.off _ ?_))
    · intro w; have := (post.stack.ranges _ w).2.2; omega
    · intro t; cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega

theorem normal (r : ServiceResidentStage.Ready x)
    (h : ServiceResidentStage.Handoff q x c) (start : x.r 9 = 0)
    (e : Execution resident q c scratch mem gf u z out n) :
    ∃ y, Complete q x c out y :=
  at_endpoint r h start e.start (ServiceResidentCalls.endpoint e.run) e.exit

/-- The guest input, resulting state and re-entry data belong to one
path. R9 is the saved zero from the aligned-cursor test. -/
theorem invoke (h : ServiceResidentStage.Paid i q x) (r : ServiceResidentStage.Ready x)
    (start : x.r 9 = 0) (scratch : Sys.X86Trap.St) (gf : Nat → Nat) :
    ∃ c u z out n y, ServiceResidentStage.Handoff q x c ∧ Execution resident q c scratch
      (fun a => UInt8.ofNat (byte c a)) gf u z out n ∧ Complete q x c out y := by
  obtain ⟨c,u,z,out,n,hand,e,_⟩ := ServiceResidentStage.invoke h r scratch gf
  obtain ⟨y,result⟩ := normal r hand start e
  exact ⟨c,u,z,out,n,y,hand,e,result⟩

#print axioms at_endpoint
#print axioms normal
#print axioms invoke
end FormLang.Architecture.ServiceResidentReset
