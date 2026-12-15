import FormLang.Architecture.ServicePilotNormal
import FormLang.Architecture.ServicePilotResetRetention
import FormLang.Architecture.ServicePilotRecurring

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
open ServicePilotRecurring (retained)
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
theorem stable (h : BootCacheWalk.Ready b .a x.m) (r : Retired b x u gf) :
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

theorem guest_pcid (e : Execution b q x scratch mem gf u z out n) :
    pcid (guest b x u).m = 0 := by
  have cert := e.start.entry.ready.live.certified
  simp only [Sys.KBootPages.accept,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at cert
  rw [pcid,e.start.job,cert.2 .a (by simp)]; rfl

theorem callee_pcid (e : Execution b q x scratch mem gf u z out n) :
    pcid (callee b mem u z gf).m = 0 := by
  have cr : (callee b mem u z gf).m.cr3 = (leave z).m.cr3 := (stable e.run.ready e.exit.retired).cr3
  rw [pcid,cr,e.run.cr3]; exact guest_pcid e

theorem ret_tlb (e : Execution b q x scratch mem gf u z out n)
    (p : Nat) (ne : p ≠ 0) : z.m.tlb p = fun _ => none := by
  have i := e.start.entry
  have other : p ≠ pcid (guest b x u).m := by rw [guest_pcid e]; exact ne
  have cold : EmptyTag b p (guest b x u).m := ⟨i.ready.live,i.ready.psc,other,by rw [i.ht]⟩
  rw [e.run.returned.stable.tlb]; exact call_tlb cold

theorem prime_inactive {x : XSt} (h : BootCacheWalk.Ready b .a x.m)
    (p : Nat) (ne : p ≠ pcid x.m) (empty : x.m.tlb p = fun _ => none) :
    (sup (primeAD false x)).m.tlb p = fun _ => none :=
  prime_tlb (b := b) (x := x)
    ⟨⟨h.live.certified,h.live.tables,h.live.activeRoot⟩,h.psc,ne,empty⟩

theorem callee_tlb (e : Execution b q x scratch mem gf u z out n)
    (p : Nat) (ne : p ≠ 0) (v : Nat) : (callee b mem u z gf).m.tlb p v = none := by
  have r := e.run
  have other : p ≠ pcid (leave z).m := by
    rw [pcid,r.cr3]; change p ≠ pcid (guest b x u).m
    rw [guest_pcid e]; exact ne
  have kept : (callee b mem u z gf).m.tlb = (sup (primeAD false (leave z))).m.tlb :=
    (stable r.ready e.exit.retired).tlb
  rw [kept,prime_inactive (x := leave z) r.ready p other (ret_tlb e p ne)]

theorem pcid_zero (ok : Checks b) (e : Execution b q x scratch mem gf u z out n) :
    pcid out.m = 0 := by
  rw [pcid,(retained ok e).cr3]; exact callee_pcid e

/-- Only PCID zero can have a surviving translation. This includes absence
at the global tag, which is outside the hardware PCID range. -/
theorem tlb (ok : Checks b) (e : Execution b q x scratch mem gf u z out n)
    (p : Nat) (ne : p ≠ 0) (v : Nat) : out.m.tlb p v = none :=
  ((retained ok e).inactive p (by rw [callee_pcid e]; exact ne) v).trans (callee_tlb e p ne v)

theorem callee_pkru (e : Execution b q x scratch mem gf u z out n) :
    (callee b mem u z gf).m.pkru = 0 :=
  (stable e.run.ready e.exit.retired).pkru.trans
    (e.run.returned.stable.pkru.trans (e.run.warm.pkru.trans e.start.entry.hk))

theorem pkru (ok : Checks b) (e : Execution b q x scratch mem gf u z out n) :
    out.m.pkru = 0 := (retained ok e).pkru.trans (callee_pkru e)

/-! TLB stability alone is insufficient for the PSC: even a native stack
hit can fill the latter. Every instruction in this backend preserves CR3
and can fill the PSC only at the active PCID. -/

def EmptyPSC (p : Nat) (x : XSt) : Prop :=
  p ≠ pcid x.m ∧ ∀ k key, x.m.psc p k key = none

private theorem EmptyPSC.fill (h : EmptyPSC p x) (va k key : Nat) :
    fillPsc x.m va p k key = none := by
  unfold fillPsc
  split
  · exact h.2 k key
  · simp only [h.1,false_and,ite_false,h.2]

theorem EmptyPSC.step (h : EmptyPSC p x) (i : XInstr) : EmptyPSC p (exec1 i x) := by
  cases i <;> try exact h
  case cmovb => simp only [exec1]; split <;> exact h
  all_goals
    simp only [exec1,x86,X86.step,subLd,subSt]
    split <;> exact ⟨h.1,h.fill _⟩

theorem EmptyPSC.seq (h : EmptyPSC p x) (is : List XInstr) : EmptyPSC p (execL is x) := by
  induction is generalizing x with
  | nil => exact h
  | cons i is ih => exact ih (h.step i)

theorem EmptyPSC.run (h : EmptyPSC p x) {prog : List XInstr} {i j : Int}
    (path : XSteps prog i x j y n) : EmptyPSC p y := by
  induction path with
  | refl => exact h
  | step _ _ _ ih => exact ih (h.step _)

theorem EmptyPSC.call (h : EmptyPSC p x) (ra : Nat) :
    EmptyPSC p (BootCallSite.call x ra) :=
  (show EmptyPSC p (x.set 0 ra) from h).step (.push 0)

theorem EmptyPSC.afterCall (h : EmptyPSC p x) :
    EmptyPSC p (ServicePilotCallWarm.post x) :=
  (show EmptyPSC p ((prime x).set 0 0x200005) from h).step (.push 0)

private theorem EmptyPSC.endService (h : EmptyPSC p x) : EmptyPSC p (endService x) :=
  (show EmptyPSC p (x.set 3 (x.m.mem current)) from h).call 0x100307

private theorem trace_empty (e : Execution b q x scratch mem gf u z out n)
    (p : Nat) (ne : p ≠ 0) : EmptyPSC p z := by
  have cold : EmptyPSC p (guest b x u) :=
    ⟨by rw [guest_pcid e]; exact ne, fun k key => by rw [e.start.entry.hp]⟩
  exact cold.afterCall.run e.run.path

private theorem callee_empty (user : EmptyPSC p z) : EmptyPSC p (callee b mem u z gf) := by
  have irq : EmptyPSC p (cld (entry (leave z) (ServicePilotRetirement.saved b mem u z) gf)) := user
  exact (irq.seq (regs.map .push)).endService

theorem callee_psc (e : Execution b q x scratch mem gf u z out n)
    (p : Nat) (ne : p ≠ 0) (k key : Nat) : (callee b mem u z gf).m.psc p k key = none :=
  (show EmptyPSC p (callee b mem u z gf) from callee_empty (trace_empty e p ne)).2 k key

private theorem EmptyPSC.fills (h : EmptyPSC p x) (pages : List Nat) :
    EmptyPSC p (ServicePilotResetHits.fills x pages) := by
  induction pages generalizing x with
  | nil => exact h
  | cons a pages ih => exact ih (x := {x with m := fillAD x.m (a*4096) true}) h

private theorem EmptyPSC.enter (h : EmptyPSC p x) : EmptyPSC p (ServicePilotReset.enter x) :=
  (show EmptyPSC p (ServicePilotReset.args x) from h).call 0x1005a4

private theorem EmptyPSC.leave (h : EmptyPSC p x) : EmptyPSC p (ServicePilotReturn.leave x).2 := h

private theorem EmptyPSC.finish (h : EmptyPSC p x) {target : Nat}
    (done : ServicePilotReturn.finish b x = some (target,y)) : EmptyPSC p y := by
  unfold ServicePilotReturn.finish at done
  split at done
  · rw [← (Prod.mk.inj (Option.some.inj done)).2]
    have prep : EmptyPSC p (ServicePilotReturn.prepared x) := h
    exact (prep.seq (ServicePilotReturn.order.map .pop)).leave
  · cases done

/-- An inactive empty PSC survives interrupt entry, reset and caller restoration. -/
theorem psc_at {b mem v z gf out} {p targetPC : Nat} (h : EmptyPSC p z)
    (target : ∃ w, XSteps Scrub.reset 0 (ServicePilotReset.enter
      (ServicePilotResetHits.prime (callee b mem v z gf))) 28 w 11283 ∧
      ServicePilotReturn.finish b w = some (targetPC,out)) : EmptyPSC p out := by
  have a : EmptyPSC p (callee b mem v z gf) := callee_empty h
  have r := a.fills (ServicePilotResetHits.pages (callee b mem v z gf))
  obtain ⟨w,path,done⟩ := target
  exact (r.enter.run path).finish done

/-- The reset path, including its final POPs, sees the retained PSC. There
is no premise about the cache at the reset RET or the caller's return. -/
theorem psc (e : Execution b q x scratch mem gf u z out n)
    (p : Nat) (ne : p ≠ 0) (k key : Nat) : out.m.psc p k key = none := by
  exact (psc_at (trace_empty e p ne) e.target).2 k key

#print axioms stable
#print axioms EmptyPSC.afterCall
#print axioms EmptyPSC.run
#print axioms psc_at
#print axioms no_global
#print axioms xmiss_inactive
#print axioms guest_pcid
#print axioms ret_tlb
#print axioms prime_inactive
#print axioms callee_pcid
#print axioms pcid_zero
#print axioms callee_tlb
#print axioms tlb
#print axioms callee_pkru
#print axioms pkru
#print axioms callee_psc
#print axioms psc

end FormLang.Architecture.ServicePilotActiveOnly
