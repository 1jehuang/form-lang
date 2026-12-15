import FormLang.Architecture.ServicePilotResetHits
import FormLang.Architecture.ServicePilotHandler
import FormLang.Architecture.BootSerialAccess
import FormLang.Architecture.BootCacheData

/-! Pilot INT 129, from the user translation state to retirement of A.

`x` supplies memory and translations, `u` the interrupted register state and
TSS stack. As in `ServicePilotIDT`, assume successful gate installation and
delivery, no IST or interference, and a valid kernel segment. `sup` and the
four supervisor fills of `primeAD` are the model of entry, not an instruction
trace of the privilege change. We retain their A/D writes. The handler models
the checked comparisons and a successful matching trace, not instruction
fetch or arbitrary scratch-register effects. -/
namespace FormLang.Architecture.ServicePilotExitBridge
open Backend.X64 BootPair BootInterrupt BootGate
open Sys.X86Trap (St)
open ServicePilotContextB (sup)
open ServicePilotFetchResidue (primeAD fillAD fillAD_live fillAD_keep)
open ServicePilotDeliveredAD (OffTables primeAD_off primeAD_root primeAD_peer deliverA_of)
open BootCacheLive (Live PscSound pscSound_fill)
open ServicePilotDenied (TableByte frame_val)

/-- The state at CLD, after the two decoded stub pushes. -/
def entry (x : XSt) (u : St) (gf : Nat → Nat) : XSt :=
  install (sup (primeAD false x)) false (trap .exit u gf)

/-- All seven words above the saved GPRs. RSP in `St` counts slots. -/
structure Frame (u : St) (y : XSt) : Prop where
  vector : y.m.mem (frame false + 120) = 129
  error : y.m.mem (frame false + 128) = 0
  ip : y.m.mem (frame false + 136) = u.rip
  cs : y.m.mem (frame false + 144) = u.cs
  flags : y.m.mem (frame false + 152) = u.rflags
  sp : y.m.mem (frame false + 160) = 8*u.rsp
  ss : y.m.mem (frame false + 168) = u.ss

variable {b : ByteArray} {x y : XSt} {u : St} {gf : Nat → Nat}

private theorem saved_frame {s : XSt} (cs : u.cs = 0x23)
    (h : Saved (install s false (trap .exit u gf)) y false) : Frame u y := by
  have f := h.fields
  simp only [install, trap, vector, XSt.r, X86.upd, current, ServicePilotDenied.frame_val,
    ↓reduceIte] at f
  constructor <;> rw [ServicePilotDenied.frame_val]
  · simpa using f 0
  · simpa using f 8
  · simpa using f 16
  · simpa [cs] using f 24
  · simpa using f 32
  · simpa using f 40
  · simpa using f 48

private theorem saved_gprs (h : Saved (entry x u gf) y false) (k : Nat) (hk : k < regs.length) :
    y.m.mem (frame false + 120 - 8*(k+1)) = u.gpr regs[k] := by
  have ne : regs[k] ≠ RSP := (by decide : ∀ r ∈ regs, r ≠ RSP) _ (List.getElem_mem hk)
  exact (h.pushed k hk).trans (ite_eq_right ne)

private theorem trace_off : OffTables 0x117000 := by
  intro t; cases t <;> simp [ServicePilotDenied.TableByte, Sys.KBootPages.root]

private theorem budget_off : OffTables (token false + 40) := by
  intro t; cases t <;> simp [ServicePilotDenied.TableByte, Sys.KBootPages.root, token]

/-! The native pushes do fill the PSC, even on TLB hits. Transfer soundness
using agreement on checked page tables, not agreement on the stack data. -/

structure Supervisor (b : ByteArray) (x : XSt) : Prop where
  live : Live b .a x.m
  psc : PscSound x.m
  cpl : x.m.cpl = 0

private theorem Supervisor.fill (h : Supervisor b x) {a : Nat} (low : a < 2^21) :
    Supervisor b {x with m := fillAD x.m a true} ∧
    ∀ w, Dispatch.Low.Hit (fillAD x.m a true) a w :=
  ⟨⟨fillAD_live h.live _ _, ServicePilotDeliveredAD.fillAD_psc h.psc _ _, h.cpl⟩,
    ServicePilotResetHits.fill_hit h.live h.psc h.cpl low⟩

/-- The four supervisor fills follow the actual PSC prefixes. `fill_hit`
uses `walkFrom_leaf` to identify their leaves, without replacing any memory
or cache by the result of a cold walk. The four pages are distinct. -/
theorem primed_warm (h : BootCacheWalk.Ready b .a x.m) :
    Supervisor b (sup (primeAD false x)) ∧ Context (sup (primeAD false x)) false := by
  have start : Supervisor b (sup x) :=
    ⟨⟨h.live.certified, h.live.tables, h.live.activeRoot⟩, h.psc, rfl⟩
  obtain ⟨stack, a, d, dest⟩ := ServicePilotSupContext.lows false
  obtain ⟨s1, stackHit⟩ := start.fill stack
  obtain ⟨s2, hitA⟩ := s1.fill a
  obtain ⟨s3, hitB⟩ := s2.fill d
  obtain ⟨s4, resultHit⟩ := s3.fill dest
  refine ⟨s4, ?_, ?_, resultHit⟩
  · intro w
    rw [ServicePilotFetchResidue.sup_primeAD]
    unfold ServicePilotFetchResidue.ctxFillAD
    iterate 3 apply fillAD_keep _ (by decide)
    exact stackHit w
  · intro j w
    rw [ServicePilotFetchResidue.sup_primeAD]
    unfold ServicePilotFetchResidue.ctxFillAD
    cases j
    · iterate 2 apply fillAD_keep _ (by decide)
      exact hitA w
    · apply fillAD_keep _ (by decide)
      exact hitB w

private theorem Supervisor.change (h : Supervisor b x)
    (ag : ∀ t a, TableByte t a → y.m.mem a = x.m.mem a)
    (root : y.m.cr3 = x.m.cr3) (cache : y.m.psc = x.m.psc) (priv : y.m.cpl = x.m.cpl) :
    Supervisor b y := by
  have tables := ServicePilotFetchResidue.tables_agree h.live.tables ag
  have active : X86.root y.m = X86.root x.m := by rw [X86.root, X86.root, root]
  exact ⟨⟨h.live.certified, tables, active.trans h.live.activeRoot⟩,
    BootCacheData.pscSound_tables h.live h.psc tables root cache, priv.trans h.cpl⟩

private theorem Supervisor.set (h : Supervisor b x) (q v : Nat) : Supervisor b (x.set q v) :=
  h.change (fun _ _ _ => rfl) rfl rfl rfl

private theorem Supervisor.push (h : Supervisor b x) {r : Nat} (hr : r ≠ RSP)
    (hit : Dispatch.Low.Hit x.m (x.r RSP - 8) true) (off : OffTables (x.r RSP - 8)) :
    Supervisor b (exec1 (.push r) x) := by
  let s := x.set RSP (x.r RSP - 8)
  have addr : s.m.reg RSP = x.r RSP - 8 := by change s.r RSP = _; simp [s]
  have tr := Dispatch.Low.translate (m := s.m) (a := x.r RSP - 8) (w := true) hit
  let f := { x with m := { x.m with psc := X86.fillPsc s.m (x.r RSP - 8) } }
  have hf : Supervisor b f := ⟨⟨h.live.certified, h.live.tables, h.live.activeRoot⟩,
    pscSound_fill (h.set RSP (x.r RSP - 8)).psc (x.r RSP - 8), h.cpl⟩
  obtain ⟨_, _, mem, st⟩ := Dispatch.Low.pushSlot hr hit
  refine hf.change ?_ st.cr3 ?_ st.cpl
  · intro t a ha
    rw [mem, X86.upd, ite_eq_right (show a ≠ x.r RSP - 8 by rintro rfl; exact off t ha)]
  · change (x86 (.st RSP r) s).m.psc = _
    simp only [x86, X86.step, addr, tr]; rfl

private theorem Supervisor.pushes (h : Supervisor b x) (rs : List Nat)
    (noSp : ∀ r ∈ rs, r ≠ RSP)
    (hits : ∀ k, k < rs.length → Dispatch.Low.Hit x.m (x.r RSP - 8*(k+1)) true ∧
      OffTables (x.r RSP - 8*(k+1))) : Supervisor b (execL (rs.map .push) x) := by
  induction rs generalizing x with
  | nil => exact h
  | cons r rs ih =>
    have hr := noSp r (by simp)
    obtain ⟨hit, off⟩ := hits 0 (by simp)
    obtain ⟨sp, _, _, st⟩ := Dispatch.Low.pushSlot (t := x) hr hit
    refine ih (h.push hr hit off) (fun q hq => noSp q (by simp [hq])) ?_
    intro k hk
    rw [sp, show x.r RSP - 8 - 8*(k+1) = x.r RSP - 8*(k+1+1) by omega]
    obtain ⟨hit', off'⟩ := hits (k+1) (by simpa)
    exact ⟨st.hit hit', off'⟩

theorem Supervisor.saved (h : Supervisor b x) (ctx : Context x false) (tr : Trap) :
    Supervisor b (save (install x false tr)) := by
  have irq : Supervisor b (cld (install x false tr)) := by
    refine h.change ?_ rfl rfl rfl
    intro t a ha
    apply ServicePilotDenied.install_mem x tr
    all_goals
      cases t <;> simp [TableByte, Sys.KBootPages.root, frame_val, current] at ha ⊢ <;> omega
  apply irq.pushes regs (by decide)
  intro k hk
  change k < 15 at hk
  have sp : (cld (install x false tr)).r RSP = 0x10cfc8 := rfl
  rw [sp]
  constructor
  · apply same_page (ctx.stackPage true)
    · unfold X86.KBASE; omega
    · rw [show BootWrapped.stack false = 0x10cf48 by decide]; unfold X86.vpn; omega
  · intro t; cases t <;> simp [TableByte, Sys.KBootPages.root] <;> omega

/-- The software gate and the checked handler agree on the *same* state.
The footprint here ends after the 15 pushes, before any CALL return slot. -/
structure Retired (b : ByteArray) (x : XSt) (u : St) (gf : Nat → Nat) : Prop where
  invoke : ServicePilotIDT.invoke b 129 true (sup (primeAD false x)) u gf = some (entry x u gf)
  saved : Saved (entry x u gf) (save (entry x u gf)) false
  handle : ServicePilotHandler.handle b (entry x u gf) =
    some ⟨.retire, false, x.m.mem (token false + 40)⟩
  frame : Frame u (save (entry x u gf))
  gprs : ∀ k (hk : k < regs.length),
    (save (entry x u gf)).m.mem (BootInterrupt.frame false + 120 - 8*(k+1)) = u.gpr regs[k]
  memory : ∀ a, OffTables a → a ≠ current →
    (a < BootInterrupt.frame false ∨ BootInterrupt.frame false + 176 ≤ a) →
    (save (entry x u gf)).m.mem a = x.m.mem a
  expected : x.m.mem 0x117000 = 129
  checked : ServicePilotHandler.check b
  supervisor : Supervisor b (save (entry x u gf))

/-- No cold PSC, continuation, user GPR or budget restriction is needed. The
expected vector and uncharged budget come from the original user memory. -/
theorem retire_warm (ok : ServicePilotHandler.check b) (idt : ServicePilotIDT.check b)
    (h : BootCacheWalk.Ready b .a x.m)
    (root : x.m.mem (token false+8) = x.m.cr3) (peer : x.m.mem (token false+16) = token true)
    (expected : x.m.mem 0x117000 = 129) (cs : u.cs = 0x23) (top : 8*u.rsp0 = 0x10d000)
    (gf : Nat → Nat) : Retired b x u gf := by
  obtain ⟨supervisor, ctx⟩ := primed_warm h
  have r := primeAD_root h false root
  have p := primeAD_peer h false peer
  have norm := ServicePilotIDT.normalized idt .exit (sup (primeAD false x)) u cs top gf
  obtain ⟨irq, invoke, saved, run⟩ := ServicePilotHandler.delivered ok idt ctx r p .exit u cs top gf
  have eq := Option.some.inj (invoke.symm.trans norm)
  subst irq
  refine ⟨norm, saved, ?_, saved_frame cs saved, saved_gprs saved, ?_, expected, ok,
    supervisor.saved ctx (trap .exit u gf)⟩
  · have trace : (sup (primeAD false x)).m.mem 0x117000 = 129 :=
      (primeAD_off h false trace_off).trans expected
    have budget : (sup (primeAD false x)).m.mem (token false + 40) = x.m.mem (token false + 40) :=
      primeAD_off h false budget_off
    rw [show vector .exit = 129 from rfl, trace, budget, ServicePilotHandler.normal_exit] at run
    exact run
  · have keep := (deliverA_of (t := .a) (s' := primeAD false x)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ => rfl) ctx r p (trap .exit u gf)).2.2
    intro a off nc outside
    have outside' : ¬ ServicePilotDenied.Writable .a a := by
      rintro (table | cur | inside)
      · exact off .a table
      · exact nc cur
      · omega
    unfold entry
    exact (keep a outside').trans (primeAD_off h false off)

/-- Cold-PSC specialization of `retire_warm`. -/
theorem retire (ok : ServicePilotHandler.check b) (idt : ServicePilotIDT.check b)
    (h : BootCacheWalk.Ready b .a x.m) (cold : ∀ k key, x.m.psc (X86.pcid x.m) k key = none)
    (root : x.m.mem (token false+8) = x.m.cr3) (peer : x.m.mem (token false+16) = token true)
    (expected : x.m.mem 0x117000 = 129) (cs : u.cs = 0x23) (top : 8*u.rsp0 = 0x10d000)
    (gf : Nat → Nat) : Retired b x u gf :=
  retire_warm ok idt { h with psc := BootCacheLive.pscSound_cold cold } root peer expected cs top gf

/-- No other result of the actual software invocation can dispatch B. -/
theorem Retired.no_dispatch (r : Retired b x u gf) {result : ServicePilotHandler.Result}
    (invoke : ServicePilotIDT.invoke b 129 true (sup (primeAD false x)) u gf = some y)
    (run : ServicePilotHandler.handle b y = some result) : result.dest ≠ .dispatch := by
  have eq := Option.some.inj (invoke.symm.trans r.invoke)
  subst y
  rw [Option.some.inj (run.symm.trans r.handle)]
  intro e; cases e

/-! ## Retirement edge to end_service

Keep the current-job load into RBX, the saved stack and the CALL push. The
matching trace CALL/RET is erased as in `ServicePilotHandler`: it is balanced
and its only stack store is overwritten by this CALL to end_service. Other
scratch registers and flags are not outputs of this projection. -/

def site (b : ByteArray) : Option BootSerialAccess.Site :=
  BootSerialAccess.decode 0x1239 0x1302 (b.extract 0x1239 0x1307).data.toList

/-- The only finite evaluation here builds the 206-byte relocated handler
and decodes its final E8. Building `ServicePilotHandler.code` dominates the
cost (about 1.5 s), even if only the last five bytes are extracted. -/
theorem decoded (ok : ServicePilotHandler.check b) :
    site b = some ⟨0x1302, 0x10051d, 0x100307⟩ := by
  simp only [ServicePilotHandler.check, Bool.and_eq_true, beq_iff_eq] at ok
  unfold site
  rw [ok.1.1]
  decide +kernel

/-- Only a checked retirement takes this edge. The decoded displacement
selects the callee. After the timer-only DEC, `call` pushes the decoded return PC. -/
def invokeEnd (b : ByteArray) (irq : XSt) : Option (Nat × XSt) := do
  let result ← ServicePilotHandler.handle b irq
  guard (result.dest = .retire)
  let c ← site b
  return (c.target, BootCallSite.call (charge (BootSerialAccess.caller irq)) c.ra)

def endService (y : XSt) : XSt := BootCallSite.call (y.set 3 (y.m.mem current)) 0x100307

theorem Retired.issued (r : Retired b x u gf) :
    invokeEnd b (entry x u gf) = some (0x10051d, endService (save (entry x u gf))) := by
  unfold invokeEnd
  rw [r.handle, decoded r.checked]
  have sp := r.saved.sp
  have vec := r.frame.vector
  unfold BootSerialAccess.caller
  generalize save (entry x u gf) = y at sp vec ⊢
  let a := y.set 3 (y.m.mem current)
  change some (0x10051d, BootCallSite.call (charge a) 0x100307) = _
  have v : a.m.mem (a.r RSP + 120) = 129 := by
    change y.m.mem (y.r RSP + 120) = _
    rw [sp]; exact vec
  rw [charge, v, ite_eq_right (by decide : 129 ≠ 32)]
  rfl

private theorem Supervisor.call (h : Supervisor b x) (ra : Nat)
    (hit : Dispatch.Low.Hit x.m (x.r RSP - 8) true) (off : OffTables (x.r RSP - 8)) :
    Supervisor b (BootCallSite.call x ra) :=
  ((h.set 0 ra).push (r := 0) (by decide) hit off).set 0 (x.r 0)

private structure Called (b : ByteArray) (y z : XSt) : Prop extends Supervisor b z where
  sp : z.r RSP = 0x10cf48
  job : z.r 3 = token false
  df : z.df = false
  store : z.m.mem = X86.upd y.m.mem 0x10cf48 0x100307

private theorem called {irq : XSt} (h : Saved irq y false) (s : Supervisor b y) :
    Called b y (endService y) := by
  let a := y.set 3 (y.m.mem current)
  have loc : a.r RSP - 8 = 0x10cf48 := by
    change y.r RSP - 8 = _
    rw [h.sp]; rfl
  have hit : Dispatch.Low.Hit a.m (a.r RSP - 8) true := by
    rw [loc]; exact h.stackPage true
  have off : OffTables (a.r RSP - 8) := by
    rw [loc]; intro t; cases t <;> simp [TableByte, Sys.KBootPages.root]
  obtain ⟨sp, reg, df, mem, _⟩ := BootCallSite.call_step a 0x100307 hit
  rw [loc] at sp mem
  exact ⟨(s.set 3 (y.m.mem current)).call 0x100307 hit off, sp,
    (reg 3 (by decide)).trans h.active, df.trans h.df, mem⟩

private theorem Called.unchanged {z : XSt} (h : Called b y z) (a : Nat) (ne : a ≠ 0x10cf48) :
    z.m.mem a = y.m.mem a := by rw [h.store, X86.upd, ite_eq_right ne]

/-- Projected machine at the first instruction of end_service. -/
abbrev atEnd (x : XSt) (u : St) (gf : Nat → Nat) := endService (save (entry x u gf))

/-- Reset-facing facts about the same callee state. The only extra write
compared with `Retired.memory` is the return PC just below the frame. -/
structure Terminal (b : ByteArray) (x : XSt) (u : St) (gf : Nat → Nat) : Prop
    extends Supervisor b (atEnd x u gf) where
  call : invokeEnd b (entry x u gf) = some (0x10051d, atEnd x u gf)
  sp : (atEnd x u gf).r RSP = 0x10cf48
  df : (atEnd x u gf).df = false
  store : (atEnd x u gf).m.mem = X86.upd (save (entry x u gf)).m.mem 0x10cf48 0x100307
  memory : ∀ a, OffTables a → a ≠ current → (a < 0x10cf48 ∨ 0x10d000 ≤ a) →
    (atEnd x u gf).m.mem a = x.m.mem a
  suspended : ServicePilotReset.suspended (atEnd x u gf) = ServicePilotReset.suspended x
  result : (atEnd x u gf).m.mem (0x10cf50+112) = u.gpr 0 ∧
    (atEnd x u gf).m.mem (0x10cf50+88) = u.gpr 2
  allowed : ServicePilotTerminal.allowed (atEnd x u gf)
  branch : ServicePilotTerminal.branch b (atEnd x u gf) = some 0x10057b

/-- The checked CALL pushes its return PC and end_service takes the normal
exit arm. The caller's stack bounds/alignment and reset bytes remain separate. -/
theorem Retired.terminal (r : Retired b x u gf) (term : ServicePilotTerminal.check b) :
    Terminal b x u gf := by
  have c := called r.saved r.supervisor
  have mem (a : Nat) (off : OffTables a) (nc : a ≠ current) (outside : a < 0x10cf48 ∨ 0x10d000 ≤ a) :
      (atEnd x u gf).m.mem a = x.m.mem a :=
    (c.unchanged a (by omega)).trans (r.memory _ off nc (by rw [frame_val]; omega))
  have expected := (mem 0x117000 trace_off (by decide) (by decide)).trans r.expected
  have allowed : ServicePilotTerminal.allowed (atEnd x u gf) := by
    refine ⟨?_, c.job, Or.inl expected⟩
    rw [expected, c.sp, show 0x10cf48+128 = BootInterrupt.frame false+120 by decide]
    exact (c.unchanged (BootInterrupt.frame false+120) (by decide)).trans r.frame.vector
  refine ⟨c.toSupervisor, r.issued, c.sp, c.df, c.store, mem, ?_, ?_, allowed, ?_⟩
  · exact mem 0x117010 (by intro t; cases t <;> simp [TableByte, Sys.KBootPages.root])
      (by decide) (by decide)
  · have results (k : Nat) (hk : k < regs.length) :
        (atEnd x u gf).m.mem (BootInterrupt.frame false + 120 - 8*(k+1)) = u.gpr regs[k] := by
      have ne : BootInterrupt.frame false + 120 - 8*(k+1) ≠ 0x10cf48 := by
        change k < 15 at hk; rw [frame_val]; omega
      exact (c.unchanged _ ne).trans (r.gprs k hk)
    rw [show 0x10cf50+112 = BootInterrupt.frame false+120 - 8*(0+1) by decide,
        show 0x10cf50+88 = BootInterrupt.frame false+120 - 8*(3+1) by decide]
    exact ⟨results 0 (by decide), results 3 (by decide)⟩
  · rw [ServicePilotTerminal.destination term, ite_eq_left allowed]

/-- Each push decrements RSP independently of the store translation. -/
private theorem push_sp (rs : List Nat) (s : XSt) :
    (execL (rs.map .push) s).r RSP = s.r RSP - 8 * rs.length := by
  induction rs generalizing s with
  | nil => simp [execL]
  | cons q rs ih =>
    have step : (exec1 (.push q) s).r RSP = s.r RSP - 8 := by
      simp only [exec1, x86, XSt.r, X86.step]
      split <;> simp [XSt.set, X86.upd]
    change (execL (rs.map .push) (exec1 (.push q) s)).r RSP = _
    rw [ih, step, List.length_cons]; omega

/-- The decoded retirement call, including the timer's conditional budget write. -/
structure ProbeCall (b : ByteArray) (irq z : XSt) : Prop where
  issued : invokeEnd b irq = some (0x10051d, z)
  supervisor : Supervisor b z
  sp : z.r RSP = 0x10cf48
  job : z.r 3 = token false
  df : z.df = false
  memory : ∀ a, a ≠ 0x10cf48 → a ≠ token false + 40 → z.m.mem a = (save irq).m.mem a
  ticks : z.m.mem (token false + 40) = if irq.m.mem (irq.r RSP) = 32 then
    dec (irq.m.mem (token false + 40)) else irq.m.mem (token false + 40)

-- Expiration needs the same call facts even without supervisor evidence.
private theorem probe_saved {irq : XSt} (h : Saved irq y false)
    (issue : invokeEnd b irq = some (0x10051d,
      BootCallSite.call (charge (y.set 3 (y.m.mem current))) 0x100307)) :
    ∃ z, invokeEnd b irq = some (0x10051d, z) ∧
      (Supervisor b y → Supervisor b z) ∧ z.r RSP = 0x10cf48 ∧
      z.r 3 = token false ∧ z.df = false ∧
      (∀ a, a ≠ 0x10cf48 → a ≠ token false + 40 → z.m.mem a = y.m.mem a) ∧
      z.m.mem (token false + 40) = (if irq.m.mem (irq.r RSP) = 32 then
        dec (irq.m.mem (token false + 40)) else irq.m.mem (token false + 40)) := by
  let a := y.set 3 (y.m.mem current)
  let d := charge a
  refine ⟨BootCallSite.call d 0x100307, issue, ?_⟩
  have sp : a.r RSP = frame false := h.sp
  have job : a.r 3 = token false := h.active
  have vec : a.m.mem (frame false + 120) = irq.m.mem (irq.r RSP) := h.fields 0
  have budget : a.m.mem (token false + 40) = irq.m.mem (token false + 40) := h.budget
  have charged : d = if irq.m.mem (irq.r RSP) = 32 then
      a.setM (token false + 40) (dec (irq.m.mem (token false + 40))) else a := by
    unfold d charge
    rw [sp, vec, job, budget]
  have loc : d.r RSP - 8 = 0x10cf48 := by
    rw [charged]; split <;> change a.r RSP - 8 = _ <;> rw [sp] <;> rfl
  have hit : Dispatch.Low.Hit d.m (d.r RSP - 8) true := by
    rw [loc, charged]; split <;> exact h.stackPage true
  have off : OffTables (d.r RSP - 8) := by
    rw [loc]; intro t; cases t <;> simp [TableByte, Sys.KBootPages.root]
  have keep (p : Nat) (nt : p ≠ token false + 40) : d.m.mem p = a.m.mem p := by
    rw [charged]; split
    · simp [XSt.setM, X86.upd, nt]
    · rfl
  obtain ⟨rsp, reg, df, mem, _⟩ := BootCallSite.call_step d 0x100307 hit
  rw [loc] at rsp mem
  refine ⟨?_, rsp, (reg 3 (by decide)).trans ?_, df.trans ?_, ?_, ?_⟩
  · intro s
    apply Supervisor.call _ _ hit off
    have sa : Supervisor b a := s.set _ _
    refine sa.change ?_ ?_ ?_ ?_
    · intro t p ht
      apply keep
      intro eq
      subst p
      cases t <;> simp [TableByte, Sys.KBootPages.root, token] at ht
    all_goals rw [charged]; split <;> rfl
  · rw [charged]; split <;> exact job
  · rw [charged]; split <;> exact h.df
  · intro p ns nt
    rw [mem, X86.upd, ite_eq_right ns]; exact keep p nt
  · rw [mem, X86.upd, ite_eq_right (by decide : token false + 40 ≠ 0x10cf48), charged]
    split
    · simp [XSt.setM, X86.upd]
    · exact budget

theorem issued_probe {b : ByteArray} {irq : XSt} {flag : Bool} {left : Nat}
    (ok : ServicePilotHandler.check b) (s : Supervisor b (save irq))
    (h : Saved irq (save irq) false)
    (r : ServicePilotHandler.handle b irq = some ⟨.retire, flag, left⟩) :
    ∃ z, ProbeCall b irq z := by
  have edge : invokeEnd b irq = some (0x10051d,
      BootCallSite.call (charge (BootSerialAccess.caller irq)) 0x100307) := by
    unfold invokeEnd
    rw [r, decoded ok]; rfl
  obtain ⟨z, issue, sup, sp, job, df, mem, ticks⟩ := probe_saved h edge
  exact ⟨z, issue, sup s, sp, job, df, mem, ticks⟩

/-- A charged timer retires A but cannot match the requested software exit. -/
structure Expired (b : ByteArray) (irq z : XSt) : Prop where
  issued : invokeEnd b irq = some (0x10051d, z)
  sp : z.r RSP = 0x10cf48
  df : z.df = false
  ticks : z.m.mem (token false + 40) = 0
  expected : z.m.mem 0x117000 = 129
  vector : z.m.mem (z.r RSP + 128) = 32
  refused : ¬ServicePilotTerminal.allowed z
  branch : ServicePilotTerminal.branch b z = some 0x100629

private theorem expired_saved {irq : XSt} (term : ServicePilotTerminal.check b)
    (h : Saved irq y false) (timer : irq.m.mem (irq.r RSP) = 32)
    (one : irq.m.mem (token false + 40) = 1) (wanted : irq.m.mem 0x117000 = 129)
    (orig : irq.r RSP = frame false + 120)
    (issue : invokeEnd b irq = some (0x10051d,
      BootCallSite.call (charge (y.set 3 (y.m.mem current))) 0x100307)) :
    ∃ z, Expired b irq z := by
  obtain ⟨z, issued, _, rsp, _, df, keep, ticks⟩ := probe_saved h issue
  have vec : y.m.mem (frame false + 120) = 32 := (h.fields 0).trans timer
  have exp : y.m.mem 0x117000 = 129 := by
    have e := h.fields (0x117000 - (frame false + 120))
    rw [orig] at e
    exact e.trans wanted
  have expected : z.m.mem 0x117000 = 129 :=
    (keep _ (by decide) (by decide)).trans exp
  have vector : z.m.mem (z.r RSP + 128) = 32 := by
    rw [rsp, show 0x10cf48 + 128 = frame false + 120 by decide]
    exact (keep _ (by decide) (by decide)).trans vec
  have refused : ¬ServicePilotTerminal.allowed z := by
    intro allow
    exact (by decide : 32 ≠ 129) (vector.symm.trans (allow.1.trans expected))
  rw [timer, ite_eq_left rfl, one, show dec 1 = 0 by decide] at ticks
  refine ⟨z, issued, rsp, df, ticks, expected, vector, refused, ?_⟩
  rw [ServicePilotTerminal.destination term, ite_eq_right refused]

theorem expired {irq : XSt} (ok : ServicePilotHandler.check b) (term : ServicePilotTerminal.check b)
    (h : Saved irq (save irq) false) (timer : irq.m.mem (irq.r RSP) = 32)
    (one : irq.m.mem (token false + 40) = 1) (wanted : irq.m.mem 0x117000 = 129)
    (r : ServicePilotHandler.handle b irq = some ⟨.retire, true, 0⟩) : ∃ z, Expired b irq z := by
  have orig : irq.r RSP = frame false + 120 := by
    have e := (push_sp regs (cld irq)).symm.trans h.sp
    change irq.r RSP - 120 = frame false at e
    rw [frame_val] at e ⊢; omega
  have issue : invokeEnd b irq = some (0x10051d,
      BootCallSite.call (charge ((save irq).set 3 ((save irq).m.mem current))) 0x100307) := by
    unfold invokeEnd
    rw [r, decoded ok]; rfl
  exact expired_saved term h timer one wanted orig issue

end FormLang.Architecture.ServicePilotExitBridge
