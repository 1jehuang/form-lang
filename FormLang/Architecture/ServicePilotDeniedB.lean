import FormLang.Architecture.ServicePilotDenied
import FormLang.Architecture.ServicePilotOnlyB
import FormLang.Architecture.ServicePilotTlbKeep

/-! Tenant B mirror of `ServicePilotDenied`: a denied or faulting CPL3 data
access (`ld`/`st`) under B's root (0x10d000), followed by the pilot's normalized
delivery for B (`install _ true` then the native register `save`).

Proved on actual projections (`X86.step`, `install`, `save`):
* `denied_ready`: from `BootCacheWalk.Ready b .b`, the access step keeps
  registers, TLB, CR3, CPL, SMAP/AC/PKRU and changes memory only by A/D bits
  and only inside B's four table pages (`TableByte .b`);
* `faults_kbase` / `faults_user_clear`: the post-da2e667 `X86.xlate` denies every
  CPL3 access at or above `KBASE`, and (via `ServicePilotTlbKeep.user_sup_any`)
  every CPL3 access to a page whose TLB entry and walked leaf have U clear;
* `installedB` / `delivered_writesB`: delivery reaches `Saved _ _ true`, sets
  `current` to `token true`, and writes no word outside B's table pages,
  `current` and B's saved frame `[frame true, frame true + 176)`;
* `a_untouched`: A's saved frame, A's record words and A's table pages are
  unchanged;
* `prior_unchangedB` / `prefix_unchangedB`: every word of a prior successful
  checked walk under either root (e.g. `ServicePilotDenied.miss_walk` from any
  `Ready` state) is unchanged, so an access log reads back the same values.

Assumptions (explicit hypotheses): `Ready b .b s.m` (or `Live` + `PscSound`) for
the attempted state; `Context s true` (identity hits for B's stack page, both job
slots with write permission and the result page). `ServicePilotCallerReady.HitsB`
supplies the stack page, B's slot and result, but only a read hit on A's slot,
so it does not discharge `Context` by itself. B's record words
`token true + 8 = cr3` and `token true + 16 = token false` are assumed as in
`BootInterrupt.Incoming`. This proof models delivery by `install` with an
arbitrary `Trap`, not the CPL switch. The live #PF path in
`ServicePilotFaultLive` is for slot A, not an admission of B. -/
namespace FormLang.Architecture.ServicePilotDeniedB
open X86 X86.Ni Sys.KBootPages BootCacheLive
open Backend.X64 Backend.X64.Dispatch BootPair BootInterrupt
open ServicePilotDenied (TableByte target access)

/-! ## The access step -/

/-- CPL3 accesses to the kernel direct map fault (post-da2e667 `xlate`). -/
theorem faults_kbase (s : MSt) {va : Nat} (wr : Bool) (hu : s.cpl = 3) (hk : KBASE ≤ va) :
    (xlate s va wr).1 = none := by
  simp [xlate, hk, hu]

/-- CPL3 accesses below `KBASE` to U-clear pages fault on hit and miss. -/
theorem faults_user_clear (s : MSt) {va : Nat} (wr : Bool) (hk : va < KBASE) (hu : s.cpl = 3)
    (hc : ∀ f, look s.tlb (pcid s) (vpn va) = some f → uBit f = false)
    (hw : ∀ L c m, walkFrom s va = (some L, c, m) → L.u = false) :
    (xlate s va wr).1 = none :=
  ServicePilotTlbKeep.user_sup_any s va wr hk hu hc hw

/-- The access step for tenant B from its `Ready` invariant. -/
theorem denied_ready {b : ByteArray} {s : MSt} (h : BootCacheWalk.Ready b .b s)
    {op : Insn} {ra : Nat} {wr : Bool}
    (acc : target op = some (ra, wr)) (deny : (xlate s (s.reg ra) wr).1 = none) :
    let s' := (step op s).1
    s'.reg = s.reg ∧ s'.tlb = s.tlb ∧ s'.cr3 = s.cr3 ∧ s'.cpl = s.cpl ∧
      s'.smap = s.smap ∧ s'.ac = s.ac ∧ s'.pkru = s.pkru ∧
      SameMem s'.mem s.mem ∧ ∀ a, s'.mem a = s.mem a ∨ TableByte .b a :=
  ServicePilotDenied.denied_step h.live h.psc acc deny

/-- KBASE accesses by B fault with no effect on
memory, TLB and registers (the post-da2e667 `xlate` returns them unchanged). -/
theorem kbase_step {b : ByteArray} {s : MSt} (h : BootCacheWalk.Ready b .b s)
    {op : Insn} {ra : Nat} {wr : Bool} (acc : target op = some (ra, wr))
    (hk : KBASE ≤ s.reg ra) :
    (step op s).1.mem = s.mem ∧ (step op s).1.tlb = s.tlb ∧ (step op s).1.reg = s.reg := by
  have hx : xlate s (s.reg ra) wr = (none, s.tlb, 0, s.mem) := by simp [xlate, hk, h.user]
  cases op <;> simp only [target, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at acc
  all_goals obtain ⟨rfl, rfl⟩ := acc
  all_goals simp only [step, hx, and_self]

/-! ## Delivery for B -/

theorem frameB_val : frame true = 0x116f50 := by decide

/-- `BootInterrupt.installed` for tenant B. -/
theorem installedB {s : XSt} (ctx : Context s true)
    (root : s.m.mem (token true+8) = s.m.cr3)
    (peer : s.m.mem (token true+16) = token false) (t : Trap) :
    Incoming (install s true t) true ∧
    (∀ j, (install s true t).m.mem (8*BootPair.slot j) = s.m.mem (8*BootPair.slot j)) := by
  have off : frame true = 0x116f50 := by decide
  refine ⟨⟨⟨ctx.stackPage,ctx.jobs,ctx.resultPage⟩,rfl,?_,rfl,?_,?_⟩,?_⟩
  · simp [install,XSt.r,X86.upd,current,off,token]
  · have unchanged : (install s true t).m.mem (token true+8) = s.m.mem (token true+8) := by
      simp [install,current,off,token]
    exact unchanged.trans root
  · have unchanged : (install s true t).m.mem (token true+16) = s.m.mem (token true+16) := by
      simp [install,current,off,token]
    exact unchanged.trans peer
  · intro j; cases j <;> simp [install,current,off,token,BootPair.slot]

/-- Attempt, then B's normalized delivery and register save. -/
def deliveredB (s : XSt) (op : Insn) (tr : Trap) : XSt :=
  save (install (access s op) true tr)

/-- Everything B's delivered denial may write. -/
def WritableB (a : Nat) : Prop :=
  TableByte .b a ∨ a = current ∨ (frame true ≤ a ∧ a < frame true + 176)

theorem install_memB (s : XSt) (tr : Trap) : ∀ a, ¬ a = current →
    (a < frame true ∨ frame true + 176 ≤ a) → (install s true tr).m.mem a = s.m.mem a := by
  intro a nc lo
  rw [frameB_val] at lo
  simp only [install, frameB_val]
  rw [ite_eq_right nc]
  repeat rw [ite_eq_right (by omega)]

/-- Main theorem for B. -/
theorem delivered_writesB {b : ByteArray} {s : XSt}
    (live : Live b .b s.m) (psc : PscSound s.m) {op : Insn} {ra : Nat} {wr : Bool}
    (acc : target op = some (ra, wr)) (deny : (xlate s.m (s.m.reg ra) wr).1 = none)
    (ctx : Context s true) (root : s.m.mem (token true+8) = s.m.cr3)
    (peer : s.m.mem (token true+16) = token false) (tr : Trap) :
    Saved (install (access s op) true tr) (deliveredB s op tr) true ∧
      (deliveredB s op tr).m.mem current = token true ∧
      SameMem (access s op).m.mem s.m.mem ∧
      ∀ a, ¬ WritableB a → (deliveredB s op tr).m.mem a = s.m.mem a := by
  obtain ⟨_, tl, c3, cp, sm, ac, pk, same, w⟩ :=
    ServicePilotDenied.denied_step live psc acc deny
  have st : Low.Stable s (access s op) := ⟨tl, c3, cp, sm, ac, pk⟩
  have ctx1 : Context (access s op) true :=
    ⟨fun w => st.hit (ctx.stackPage w), fun j w => st.hit (ctx.jobs j w),
     fun w => st.hit (ctx.resultPage w)⟩
  have keep (a) (h : ¬TableByte .b a) : (access s op).m.mem a = s.m.mem a :=
    (w a).resolve_right h
  have n8 : ¬TableByte .b (token true + 8) := by
    simp [TableByte, token, Sys.KBootPages.root]
  have n16 : ¬TableByte .b (token true + 16) := by
    simp [TableByte, token, Sys.KBootPages.root]
  have root1 : (access s op).m.mem (token true+8) = (access s op).m.cr3 := by
    rw [keep _ n8]; exact root.trans c3.symm
  have peer1 : (access s op).m.mem (token true+16) = token false := by
    rw [keep _ n16]; exact peer
  obtain ⟨inc, -⟩ := installedB ctx1 root1 peer1 tr
  have saved := save_correct inc
  unfold deliveredB
  have mx := install_memB (access s op) tr
  generalize hx : install (access s op) true tr = x at inc saved mx ⊢
  have sp : (cld x).r RSP = frame true + 120 := inc.sp
  have kb : X86.KBASE = 140737488355328 := by decide
  have sk : BootWrapped.stack true = 0x116f48 := by decide
  have hits (k) (hk : k < regs.length) :
      Low.Hit (cld x).m ((cld x).r RSP - 8*(k+1)) true := by
    rw [sp, frameB_val]; change k < 15 at hk
    apply same_page (inc.stackPage true) (by rw [kb]; omega)
    unfold X86.vpn; rw [sk]; omega
  have pr := Low.pushes regs (cld x) (by decide) (by rw [sp, frameB_val]; decide) hits
  have rest := pr.2.2.1
  have len : 8 * regs.length = 120 := rfl
  rw [sp, len] at rest
  refine ⟨saved, saved.active, same, ?_⟩
  intro a na
  simp only [WritableB, not_or, not_and, Nat.not_lt] at na
  obtain ⟨nt, nc, nf⟩ := na
  have outside : a < frame true + 120 - 120 ∨ frame true + 120 ≤ a := by
    by_cases h : frame true ≤ a
    · exact Or.inr (by have := nf h; omega)
    · exact Or.inl (by omega)
  have lo : a < frame true ∨ frame true + 176 ≤ a := by
    by_cases h : frame true ≤ a
    · exact Or.inr (nf h)
    · exact Or.inl (by omega)
  unfold save
  rw [rest a outside]
  exact (mx a nc lo).trans (keep a nt)

/-- Same, from B's `Ready` invariant. -/
theorem delivered_ready {b : ByteArray} {s : XSt} (h : BootCacheWalk.Ready b .b s.m)
    {op : Insn} {ra : Nat} {wr : Bool}
    (acc : target op = some (ra, wr)) (deny : (xlate s.m (s.m.reg ra) wr).1 = none)
    (ctx : Context s true) (root : s.m.mem (token true+8) = s.m.cr3)
    (peer : s.m.mem (token true+16) = token false) (tr : Trap) :
    Saved (install (access s op) true tr) (deliveredB s op tr) true ∧
      (deliveredB s op tr).m.mem current = token true ∧
      ∀ a, ¬ WritableB a → (deliveredB s op tr).m.mem a = s.m.mem a :=
  let r := delivered_writesB h.live h.psc acc deny ctx root peer tr
  ⟨r.1, r.2.1, r.2.2.2⟩

/-- A's state: A's saved frame, A's record words (`token false + d`, d < 48) and
A's table pages are outside everything B's delivery writes. -/
theorem a_not_writable (a : Nat)
    (h : (frame false ≤ a ∧ a < frame false + 176) ∨ (token false ≤ a ∧ a < token false + 48) ∨
      TableByte .a a) : ¬ WritableB a := by
  rw [ServicePilotDenied.frame_val] at h
  unfold WritableB TableByte at *
  rw [frameB_val]
  simp [Sys.KBootPages.root, current, token] at h ⊢
  omega

theorem a_untouched {b : ByteArray} {s : XSt}
    (live : Live b .b s.m) (psc : PscSound s.m) {op : Insn} {ra : Nat} {wr : Bool}
    (acc : target op = some (ra, wr)) (deny : (xlate s.m (s.m.reg ra) wr).1 = none)
    (ctx : Context s true) (root : s.m.mem (token true+8) = s.m.cr3)
    (peer : s.m.mem (token true+16) = token false) (tr : Trap) (a : Nat)
    (h : (frame false ≤ a ∧ a < frame false + 176) ∨ (token false ≤ a ∧ a < token false + 48) ∨
      TableByte .a a) :
    (deliveredB s op tr).m.mem a = s.m.mem a :=
  (delivered_writesB live psc acc deny ctx root peer tr).2.2.2 a (a_not_writable a h)

/-- Words of prior successful checked walks (either root) are not writable by B. -/
theorem walk_not_writableB {b : ByteArray} (cert : accept b = true) (t' : Tenant)
    {k : Access} {v p : Nat} (w : Walk b (Sys.KBootPages.root t') k v p) :
    ¬ WritableB p := by
  have c := confinement (ServicePilotDenied.cert_check cert) t' k v p w
  unfold WritableB TableByte
  rw [frameB_val]
  cases t' <;> simp [privateByte, Sys.KBootPages.root, current] at c ⊢ <;> omega

theorem prior_unchangedB {b : ByteArray} {s : XSt}
    (live : Live b .b s.m) (psc : PscSound s.m) {op : Insn} {ra : Nat} {wr : Bool}
    (acc : target op = some (ra, wr)) (deny : (xlate s.m (s.m.reg ra) wr).1 = none)
    (ctx : Context s true) (root : s.m.mem (token true+8) = s.m.cr3)
    (peer : s.m.mem (token true+16) = token false) (tr : Trap)
    {t' : Tenant} {k : Access} {v p : Nat} (w : Walk b (Sys.KBootPages.root t') k v p) :
    (deliveredB s op tr).m.mem p = s.m.mem p :=
  (delivered_writesB live psc acc deny ctx root peer tr).2.2.2 p
    (walk_not_writableB live.certified t' w)

theorem prefix_unchangedB {b : ByteArray} {s : XSt}
    (live : Live b .b s.m) (psc : PscSound s.m) {op : Insn} {ra : Nat} {wr : Bool}
    (acc : target op = some (ra, wr)) (deny : (xlate s.m (s.m.reg ra) wr).1 = none)
    (ctx : Context s true) (root : s.m.mem (token true+8) = s.m.cr3)
    (peer : s.m.mem (token true+16) = token false) (tr : Trap) (log : List Nat)
    (ok : ∀ p ∈ log, ∃ t' k v, Walk b (Sys.KBootPages.root t') k v p) :
    log.map (deliveredB s op tr).m.mem = log.map s.m.mem := by
  apply List.map_congr_left
  intro p hp
  obtain ⟨t', k, v, w⟩ := ok p hp
  exact prior_unchangedB live psc acc deny ctx root peer tr w

end FormLang.Architecture.ServicePilotDeniedB
