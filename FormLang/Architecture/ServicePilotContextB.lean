import FormLang.Architecture.ServicePilotDeniedB

/-! Status of the `Context` premise of `ServicePilotDenied` / `ServicePilotDeniedB`.

Result (proved): the premise is not derivable from the loaded pilot state. It is
*refutable*. `Context s i` asks for identity `Low.Hit`s on the stack page, both
job slots and the result page, evaluated at `s.m.cpl`. In every
`BootCacheWalk.Ready b t s.m` state `cpl = 3`, so a hit needs a TLB entry with U
set, and `BootCache.Safe` confines U entries to the shared user page `0x200000`
and the tenant's own pages `(root t + 4)*4096`, `(root t + 5)*4096`. The result
page `0x101000` is none of these (`no_context`). Hence the delivery theorems
that combine `Ready`/`Live`+`Safe` with `Context s i` are vacuous on Ready states
(`denied_vacuousB`, `denied_vacuousA`).

Missing facts: (1) the CPL switch to ring 0 on delivery, which the pilot does not
model; (2) supervisor TLB residency of the four pages under the job PCID. (2) is
not implied by `Ready`: `Ready.initial` has an empty TLB, so `Context (sup s) i`
fails there too (`initial_no_sup_context`). `ServicePilotCallerReady.HitsB`
supplies hits only at CPL0 states after `filledB` walks, and only a read hit on A's
slot; it is not available on the denied user state.

Restatement: `deliveredSupB` models delivery as `sup` (CPL := 0) before `install`,
and `delivered_readySup` / `prefix_unchangedSup` take `Context (sup s) true`, a
premise about the ring-0 view that is consistent with `Ready` (it constrains only
supervisor TLB entries). -/
namespace FormLang.Architecture.ServicePilotContextB
open X86 X86.Ni Sys.KBootPages BootCacheLive
open Backend.X64 Backend.X64.Dispatch BootPair BootInterrupt
open ServicePilotDenied (TableByte target access)
open ServicePilotDeniedB (WritableB install_memB frameB_val walk_not_writableB)

/-- No user-mode, `Safe` state has a write hit on the result page. -/
theorem no_result_hit {t : Tenant} {m : MSt} (safe : BootCache.Safe t m) (user : m.cpl = 3) :
    ¬ Low.Hit m (8*result) true := by
  rintro ⟨_, e, hit, _, ok, pa⟩
  have u : uBit e = true := by
    cases h : uBit e <;> simp [allowed, user, h] at ok ⊢
  unfold look at hit
  cases h : m.tlb (pcid m) (vpn (8*result)) with
  | none =>
    rw [h] at hit
    have g := safe.globals _ _ hit
    simp [u] at g
  | some x =>
    simp [h] at hit
    subst x
    have f := safe.localFrame _ _ h u
    simp [result] at pa
    cases t <;> simp [Sys.KBootPages.root] at f <;> omega

theorem no_context {t : Tenant} {s : XSt} (safe : BootCache.Safe t s.m) (user : s.m.cpl = 3)
    (i : Bool) : ¬ Context s i :=
  fun c => no_result_hit safe user (c.resultPage true)

/-- `ServicePilotDeniedB`'s premises `Ready .b` and `Context s true` are inconsistent. -/
theorem denied_vacuousB {b : ByteArray} {s : XSt} (h : BootCacheWalk.Ready b .b s.m) :
    ¬ Context s true := no_context h.tlb h.user true

/-- Same for `ServicePilotDenied` (tenant A). -/
theorem denied_vacuousA {b : ByteArray} {s : XSt} (h : BootCacheWalk.Ready b .a s.m) :
    ¬ Context s false := no_context h.tlb h.user false

/-- Ring-0 view of a state (the unmodeled CPL switch of delivery). -/
def sup (x : XSt) : XSt := { x with m := { x.m with cpl := 0 } }

/-- Even the ring-0 view need not have the hits: `Ready.initial` has an empty TLB. -/
theorem initial_no_sup_context (b : ByteArray) (t : Tenant) (r : XSt)
    (hm : r.m = BootCacheLive.initial b t) (i : Bool) : ¬ Context (sup r) i := by
  intro c
  obtain ⟨_, e, hit, _⟩ := c.resultPage true
  simp [sup, hm, look, BootCacheLive.initial] at hit

/-- Attempt (at CPL3), switch to ring 0, then B's delivery and register save. -/
def deliveredSupB (s : XSt) (op : Insn) (tr : Trap) : XSt :=
  save (install (sup (access s op)) true tr)

theorem delivered_writesSup {b : ByteArray} {s : XSt}
    (live : Live b .b s.m) (psc : PscSound s.m) {op : Insn} {ra : Nat} {wr : Bool}
    (acc : target op = some (ra, wr)) (deny : (xlate s.m (s.m.reg ra) wr).1 = none)
    (ctx : Context (sup s) true) (root : s.m.mem (token true+8) = s.m.cr3)
    (peer : s.m.mem (token true+16) = token false) (tr : Trap) :
    Saved (install (sup (access s op)) true tr) (deliveredSupB s op tr) true ∧
      (deliveredSupB s op tr).m.mem current = token true ∧
      ∀ a, ¬ WritableB a → (deliveredSupB s op tr).m.mem a = s.m.mem a := by
  obtain ⟨_, tl, c3, _, sm, ac, pk, _, w⟩ :=
    ServicePilotDenied.denied_step live psc acc deny
  have st : Low.Stable (sup s) (sup (access s op)) := ⟨tl, c3, rfl, sm, ac, pk⟩
  have ctx1 : Context (sup (access s op)) true :=
    ⟨fun w => st.hit (ctx.stackPage w), fun j w => st.hit (ctx.jobs j w),
     fun w => st.hit (ctx.resultPage w)⟩
  have keep (a) (h : ¬TableByte .b a) : (sup (access s op)).m.mem a = s.m.mem a :=
    (w a).resolve_right h
  have n8 : ¬TableByte .b (token true + 8) := by
    simp [TableByte, token, Sys.KBootPages.root]
  have n16 : ¬TableByte .b (token true + 16) := by
    simp [TableByte, token, Sys.KBootPages.root]
  have root1 : (sup (access s op)).m.mem (token true+8) = (sup (access s op)).m.cr3 := by
    rw [keep _ n8]; exact root.trans c3.symm
  have peer1 : (sup (access s op)).m.mem (token true+16) = token false := by
    rw [keep _ n16]; exact peer
  obtain ⟨inc, -⟩ := ServicePilotDeniedB.installedB ctx1 root1 peer1 tr
  have saved := save_correct inc
  unfold deliveredSupB
  have mx := install_memB (sup (access s op)) tr
  generalize hx : install (sup (access s op)) true tr = x at inc saved mx ⊢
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
  refine ⟨saved, saved.active, ?_⟩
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

/-- `ServicePilotDeniedB.delivered_ready` with the premise moved to the ring-0 view. -/
theorem delivered_readySup {b : ByteArray} {s : XSt} (h : BootCacheWalk.Ready b .b s.m)
    {op : Insn} {ra : Nat} {wr : Bool}
    (acc : target op = some (ra, wr)) (deny : (xlate s.m (s.m.reg ra) wr).1 = none)
    (ctx : Context (sup s) true) (root : s.m.mem (token true+8) = s.m.cr3)
    (peer : s.m.mem (token true+16) = token false) (tr : Trap) :
    Saved (install (sup (access s op)) true tr) (deliveredSupB s op tr) true ∧
      (deliveredSupB s op tr).m.mem current = token true ∧
      ∀ a, ¬ WritableB a → (deliveredSupB s op tr).m.mem a = s.m.mem a :=
  delivered_writesSup h.live h.psc acc deny ctx root peer tr

theorem prefix_unchangedSup {b : ByteArray} {s : XSt} (h : BootCacheWalk.Ready b .b s.m)
    {op : Insn} {ra : Nat} {wr : Bool}
    (acc : target op = some (ra, wr)) (deny : (xlate s.m (s.m.reg ra) wr).1 = none)
    (ctx : Context (sup s) true) (root : s.m.mem (token true+8) = s.m.cr3)
    (peer : s.m.mem (token true+16) = token false) (tr : Trap) (log : List Nat)
    (ok : ∀ p ∈ log, ∃ t' k v, Walk b (Sys.KBootPages.root t') k v p) :
    log.map (deliveredSupB s op tr).m.mem = log.map s.m.mem := by
  apply List.map_congr_left
  intro p hp
  obtain ⟨t', k, v, w⟩ := ok p hp
  exact (delivered_writesSup h.live h.psc acc deny ctx root peer tr).2.2 p
    (walk_not_writableB h.live.certified t' w)

end FormLang.Architecture.ServicePilotContextB
