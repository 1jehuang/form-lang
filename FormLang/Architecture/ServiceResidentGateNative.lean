import FormLang.Architecture.ServiceResidentGateMapped
import FormLang.Architecture.ServiceResidentGateKeep
import FormLang.Architecture.ServiceResidentSubmitServed

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)

/-- A successful low read on an uncached page would install a translation. -/
private theorem cached {s : X86.MSt} {a p : Nat} (lo : a < X86.KBASE)
    (read : X86.xlate s a false = (some p, s.tlb, 0, s.mem))
    (empty : ∀ q, s.tlb q (X86.vpn a) = none) : False := by
  have miss : X86.hitOk s a false = false := by simp [X86.hitOk, X86.look, empty]
  simp only [X86.xlate, Nat.not_le.mpr lo, miss, Bool.false_eq_true, ite_false] at read
  unfold X86.xmiss at read
  generalize X86.walkFrom s a = t at read
  cases h : t.1 with
  | none => simp [h] at read
  | some l =>
    simp only [h] at read
    split at read
    · have eq := congrArg (fun r => r.2.1 (if l.g then X86.GTAG else X86.pcid s) (X86.vpn a)) read
      simp [empty] at eq
    · simp at read

/-- A return slot near the guard would require a third cached page. -/
private theorem nativeText {y t r u cost ticks}
    (n : Sys.KReady.X64.Native (Submit.translated y t) r u cost ticks)
    (text : Text t.m.mem) : Text (exec1 .ret r).m.mem := by
  refine ⟨Eq.trans ?_ text.body⟩
  unfold ServiceLoader.block
  apply congrArg List.ofFn
  funext i
  have keep (a : Nat) (lo : 0x11e550 ≤ a) (hi : a < 0x11e5ad) : r.m.mem a = t.m.mem a := by
    apply n.frame
    · unfold Sys.KReady.X64.outside
      rw [← n.sp]
      apply Classical.byContradiction
      intro near
      apply cached (a := r.r RSP) (by change _ < 2^47; omega) n.readable
      intro q
      rw [n.stable.tlb]
      change (Scheduler.prime t).m.tlb q _ = none
      have page : ¬ (X86.vpn (r.r RSP) = 0x11a ∨ X86.vpn (r.r RSP) = 0x600) := by
        unfold X86.vpn; omega
      simp [Scheduler.prime, page]
    · unfold addr Sys.KReady.X64.base; omega
  change Prime.image r.m.mem _ = _
  unfold Prime.image
  rw [keep _ (by omega) (by omega)]

/-- Return at the first probe in the fixed 64-bit resident projection. -/
theorem picked {h b y v} (p : Submit.Picked h b y v) (text : Text (Enroll.machine v).m.mem) :
    ∃ e tail c w u r, (Sys.KResident.play h.start b).entries = e::tail ∧
      Scheduler.Pick (Enroll.machine y) w b.mask c ∧ c.owner = e.frame.owner ∧
      Sys.KReady.X64.Native (Submit.translated (Enroll.machine y) (Enroll.machine v)) r u
        c.cost (22+16*c.probes) ∧ r.m.mem (r.r RSP) = 0x11e550 ∧
      let z := exec1 .ret r
      Scheduler.Guard z ∧ Scheduler.owner z = c.owner ∧ w = Scheduler.takeFlag z ∧
      Text z.m.mem ∧ Mapped z ∧ z.r RSP = (Enroll.machine y).r RSP := by
  obtain ⟨e,tail,c,w,head,pick,owner,eq,_⟩ := p.first
  obtain ⟨z,ret,g,o,f⟩ := pick.call
  obtain ⟨u,r,n,ra,rfl⟩ := ret.path
  rw [← eq] at n
  exact ⟨e,tail,c,w,u,r,head,pick,owner,n,ra,g,o,f,nativeText n text,mapped n,ret.frame.sp⟩

#print axioms picked
end FormLang.Architecture.ServiceResidentWitnessElf.Gate
