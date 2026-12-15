import FormLang.Architecture.ServicePilotNormal
import FormLang.Architecture.ServicePilotResetRetention

/-! Translation tags in the normal, sequential service projection. The user
entry starts cold. There is no flush assumption at INT, end_service, or the
return to the caller. A sound PSC may shorten the supervisor walks. -/
namespace FormLang.Architecture.ServicePilotActiveOnly
open Backend.X64 X86 BootCacheLive
open Sys.KBootPages (Tenant expected checked)
open ServicePilotDenied (tbase cert_check link)
open ServicePilotFetchResidue (fillAD fillAD_live ctxFillAD primeAD)
open ServicePilotSupContext (supM)
open ServicePilotContextB (sup)
open ServicePilotCallWarm (prime)
open ServicePilotGuestDecode (leave)
open ServicePilotExitBridge (entry endService atEnd Retired)
open ServicePilotRetirement (callee Checks)
open ServicePilotNormal (Execution guest)
open ServicePilotReset (suspended)
open BootInterrupt (cld save regs current Saved)
open Dispatch.Low (Stable Hit)

variable {b : ByteArray} {t : Tenant} {s : MSt} {p : Nat}

private theorem expected_local (t : Tenant) (l i : Nat) : gBit (expected t l i) = false := by
  unfold expected
  split <;> (repeat' split) <;> cases t <;> rfl

private theorem entry_local (cert : Sys.KBootPages.check b) {m : Nat → Nat}
    (tables : Tables b m) (t : Tenant) (va l : Nat) :
    gBit (m (tbase t l + idx va l)) = false := by
  have hi : idx va l < 512 := Nat.mod_lt _ (by decide)
  have h := tables t (3-l) (by omega) _ hi
  rw [checked cert t (3-l) (by omega) _ hi] at h
  exact (X86.Ni.same_g h).trans (expected_local _ _ _)

/-- Includes both 4 KiB and large leaves. Follow only present non-leaf links,
carrying forward the accessed-bit updates at each level. -/
private theorem walk_local (cert : Sys.KBootPages.check b) (t : Tenant) (va : Nat) (L : Leaf) :
    ∀ l w u x m, l ≤ 3 → Tables b m →
      (walkL va l (tbase t l) w u x m).1 = some L → L.g = false
  | 0, w, u, x, m, _, tables, hw => by
    rw [walkL] at hw
    split at hw
    · cases Option.some.inj hw; exact entry_local cert tables t va 0
    · cases hw
  | l+1, w, u, x, m, hl, tables, hw => by
    rw [walkL] at hw
    split at hw
    · next present =>
      dsimp only at hw
      split at hw
      · cases Option.some.inj hw; exact entry_local cert tables t va (l+1)
      · next deep =>
        rw [link cert tables t l (idx va (l+1)) (by omega) (Nat.mod_lt _ (by decide))
          present deep] at hw
        exact walk_local cert t va L l _ _ _ _ (by omega)
          (ServicePilotTrapLink.tables_upd' tables _) hw
    · cases hw

/-- No permission or address restriction: every leaf in a live checked root
is non-global, even when the actual walk resumes from a cached prefix. -/
theorem no_global (live : Live b t s) (psc : PscSound s) {va : Nat} {L : Leaf}
    (hw : (walkFrom s va).1 = some L) : L.g = false := by
  rw [ServicePilotResetHits.walkFrom_leaf psc,live.activeRoot] at hw
  exact walk_local (cert_check live.certified) t va L 3 true true false s.mem
    (by decide) live.tables hw

theorem xmiss_inactive (live : Live b t s) (psc : PscSound s) (va : Nat) (wr : Bool)
    (p : Nat) (ne : p ≠ pcid s) : (xmiss s va wr).2.1 p = s.tlb p := by
  funext v
  cases hw : (walkFrom s va).1 with
  | none => simp only [xmiss,hw]
  | some L =>
    simp only [xmiss,hw]
    split
    · simp only [no_global live psc hw,Bool.false_eq_true,ite_false,ne,false_and]
    · rfl

private structure EmptyTag (b : ByteArray) (p : Nat) (s : MSt) : Prop where
  live : Live b .a s
  psc : PscSound s
  other : p ≠ pcid s
  empty : s.tlb p = fun _ => none

private theorem EmptyTag.fill (h : EmptyTag b p s) (va : Nat) (wr : Bool) :
    EmptyTag b p (fillAD s va wr) :=
  ⟨fillAD_live h.live _ _, ServicePilotDeliveredAD.fillAD_psc h.psc _ _, h.other,
    (xmiss_inactive h.live h.psc va wr p h.other).trans h.empty⟩

private theorem EmptyTag.store (h : EmptyTag b p s) (ra rs : Nat) :
    (X86.step (.st ra rs) s).1.tlb p = fun _ => none := by
  have tr : (xlate s (s.reg ra) true).2.1 p = fun _ => none := by
    unfold xlate
    split
    · exact h.empty
    · split
      · exact h.empty
      · exact (h.fill _ _).empty
  simp only [X86.step]
  generalize xlate s (s.reg ra) true = r at tr ⊢
  rcases r with ⟨_ | pa, tlb, cost, mem⟩ <;> exact tr

/-- The shim's actual CALL saves its return address by a PUSH, not a
register-only adjustment. Its translation sees the preceding data fill. -/
private theorem call_tlb {x : XSt} (h : EmptyTag b p x.m) :
    (ServicePilotCallWarm.post x).m.tlb p = fun _ => none := by
  have f := h.fill 0x201000 false
  let a := (prime x).set 0 0x200005
  have st : EmptyTag b p (a.set RSP (a.r RSP - 8)).m :=
    ⟨⟨f.live.certified,f.live.tables,f.live.activeRoot⟩,f.psc,f.other,f.empty⟩
  exact st.store RSP 0

private theorem prime_tlb {x : XSt} (h : EmptyTag b p (supM x.m)) :
    (sup (primeAD false x)).m.tlb p = fun _ => none := by
  have f : EmptyTag b p (ctxFillAD false (supM x.m)) :=
    (((h.fill (BootWrapped.stack false) true).fill (8*BootPair.slot false) true).fill
      (8*BootPair.slot true) true).fill (8*BootPair.result) true
  exact f.empty

variable {q : Sys.KService.Request} {x y : XSt} {scratch : Sys.X86Trap.St}
  {mem : BootByteWalk.Bytes} {gf : Nat → Nat} {u : Sys.X86Trap.St} {z out : XSt} {n : Nat}

private theorem end_stable {irq : XSt} (h : Saved irq y false) : Stable y (endService y) := by
  let a := y.set 3 (y.m.mem current)
  have hit : Hit a.m (a.r RSP - 8) true := by
    change Hit a.m (y.r RSP - 8) true
    rw [h.sp]; exact h.stackPage true
  obtain ⟨_,_,_,_,st⟩ := BootCallSite.call_step a 0x100307 hit
  exact ⟨st.tlb,st.cr3,st.cpl,st.smap,st.ac,st.pkru⟩

/-- All fifteen register pushes hit the primed stack page. The subsequent
CALL hits that same page just below the frame. -/
private theorem stable (h : BootCacheWalk.Ready b .a x.m) (r : Retired b x u gf) :
    Stable (sup (primeAD false x)) (atEnd x u gf) := by
  let a := cld (entry x u gf)
  have sp : a.r RSP = 0x10cfc8 := rfl
  have stack : Hit a.m (BootWrapped.stack false) true :=
    (ServicePilotExitBridge.primed_warm h).2.stackPage true
  have hits (k : Nat) (hk : k < regs.length) : Hit a.m (a.r RSP - 8*(k+1)) true := by
    change k < 15 at hk
    rw [sp]
    apply BootInterrupt.same_page stack
    · unfold KBASE; omega
    · rw [show BootWrapped.stack false = 0x10cf48 by decide]; unfold vpn; omega
  obtain ⟨_,_,_,st⟩ := Dispatch.Low.pushes regs a (by decide) (by rw [sp]; decide) hits
  have installed : Stable (sup (primeAD false x)) a := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have saved : Stable a (save (entry x u gf)) := st
  exact (installed.trans saved).trans (end_stable r.saved)

private theorem guest_pcid (e : Execution b q x scratch mem gf u z out n) :
    pcid (guest b x u).m = 0 := by
  have cert := e.start.entry.ready.live.certified
  simp only [Sys.KBootPages.accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at cert
  rw [pcid,e.start.job,cert.2 .a (by simp)]; rfl

theorem callee_pcid (e : Execution b q x scratch mem gf u z out n) :
    pcid (callee b mem u z gf).m = 0 := by
  have cr : (callee b mem u z gf).m.cr3 = (leave z).m.cr3 := (stable e.run.ready e.exit.retired).cr3
  rw [pcid,cr,e.run.cr3]; exact guest_pcid e

theorem callee_tlb (e : Execution b q x scratch mem gf u z out n)
    (p : Nat) (ne : p ≠ 0) (v : Nat) : (callee b mem u z gf).m.tlb p v = none := by
  have r := e.run
  have i := e.start.entry
  have other : p ≠ pcid (guest b x u).m := by rw [guest_pcid e]; exact ne
  have cold : EmptyTag b p (guest b x u).m := ⟨i.ready.live,i.ready.psc,other,by rw [i.ht]⟩
  have user : (leave z).m.tlb p = fun _ => none := by
    change z.m.tlb p = _
    rw [r.returned.stable.tlb]; exact call_tlb cold
  have supTag : EmptyTag b p (supM (leave z).m) :=
    ⟨⟨r.ready.live.certified,r.ready.live.tables,r.ready.live.activeRoot⟩, r.ready.psc,
      by change p ≠ pcid (leave z).m; rw [pcid,r.cr3]; exact other, user⟩
  have kept : (callee b mem u z gf).m.tlb = (sup (primeAD false (leave z))).m.tlb :=
    (stable r.ready e.exit.retired).tlb
  rw [kept,prime_tlb supTag]

private theorem same_ptr (keep : ∀ a, 0x109000 ≤ a → x.m.mem a = y.m.mem a) :
    suspended x = suspended y := keep 0x117010 (by decide)

private theorem retained (ok : Checks b) (e : Execution b q x scratch mem gf u z out n) :
    ServicePilotResetRetention.Retained b (callee b mem u z gf) out := by
  have t := e.exit.terminal
  have c := e.start.context
  have ptr := t.suspended.trans (same_ptr e.run.preserved)
  exact ServicePilotResetRetention.retained ok t.live t.psc t.cpl t.sp
    (by rw [ptr]; exact c.room) (by rw [ptr]; exact c.limit) (by rw [ptr]; exact c.align)
    e.exit.returned

/-- Only PCID zero can have a surviving translation. This includes absence
at the global tag, which is outside the hardware PCID range. -/
theorem tlb (ok : Checks b) (e : Execution b q x scratch mem gf u z out n)
    (p : Nat) (ne : p ≠ 0) (v : Nat) : out.m.tlb p v = none :=
  ((retained ok e).inactive p (by rw [callee_pcid e]; exact ne) v).trans (callee_tlb e p ne v)

#print axioms no_global
#print axioms callee_pcid
#print axioms callee_tlb
#print axioms tlb

end FormLang.Architecture.ServicePilotActiveOnly
