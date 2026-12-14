import FormLang.Architecture.ServicePilotContextB
import FormLang.Architecture.ServicePilotCallerReady

/-! Discharging `Context (sup s) i` (ring-0 view) for both tenants.

`ServicePilotContextB` shows `Context s i` is false in every CPL3 `Ready` state,
so delivery must be stated on `sup s`. Here the premise is derived from modeled
hardware: supervisor (CPL 0) write misses `X86.xmiss` (via
`ServicePilotCallerReady.fill`) under the active tenant root.

* `low_walk`: under `Live b t s` (any certified image, either tenant) with cold
  PSC for the PCID, the walk of every `va < 2 MiB` reads PML4[0], PDPT[0], PD[0]
  (= `131`, checked by `accept`) and yields a writable, supervisor, non-global
  2 MiB identity leaf. Uses the normalized table words of `Tables`.
* `fill_hit`, `fill_safe`: a CPL0 write miss gives `Hit` for every `w` and keeps
  `BootCache.Safe` (the new entry has U clear and is filed under the PCID).
* `prime i x`: `x` with its TLB replaced by the four fills (`ctxFill`: stack
  page of `i`, both slots, result) performed from `supM x.m`. `prime_ready`:
  `Ready` is preserved; `prime_context`: `Context (sup (prime i x)) i`.
* `delivered_writesSupA` (A analogue of `ServicePilotContextB.delivered_writesSup`),
  `delivered_primedA/B`, `prefix_primedA/B`: delivery theorems whose `Context`
  premise is discharged; remaining premises are `Ready`, cold PSC, the denial,
  `[token i+8] = cr3`, `[token i+16] = token !i`.
* Non-vacuity: `wit i = prime i (raw i)` on the shipped `pilot` image
  (`wmem`: table words on table pages, loaded bytes elsewhere; registers at
  KBASE). `wit_premises` proves `Ready`, `Context (sup _)`, `¬ Context` at CPL3,
  denial of `ld r0,[r0]`, root and peer words; `wit_deliveredA/B` instantiate.

Gaps (explicit): the fills drop the A/D memory writes of the walk (as
`ServicePilotCallerReady.fill`), and the fills are modeled as performed before
the user access with no TLB eviction in between; which kernel instruction
performs them, and the CPL switch on delivery itself, are not modeled. -/
namespace FormLang.Architecture.ServicePilotSupContext
open X86 X86.Ni Sys.KBootPages BootCacheLive
open Backend.X64 Backend.X64.Dispatch BootPair BootInterrupt

theorem idx_low {va : Nat} (h : va < 2^21) (l : Nat) (hl : 1 ≤ l) : idx va l = 0 := by
  unfold idx
  have : va / 2 ^ (12 + 9 * l) = 0 := by
    apply Nat.div_eq_of_lt
    calc va < 2^21 := h
      _ ≤ 2 ^ (12 + 9 * l) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [this]

theorem walkL_next (va l b : Nat) (w u x : Bool) (m : Nat → Nat)
    (p : present (m (b + idx va (l+1))) = true)
    (np : ¬ ((l + 1 = 1 ∨ l + 1 = 2) ∧ psBit (m (b + idx va (l+1))) = true)) :
    (walkL va (l+1) b w u x m).1 =
      (walkL va l (nextBase (m (b + idx va (l+1)))) (w && wBit (m (b + idx va (l+1))))
        (u && uBit (m (b + idx va (l+1)))) (x || xdBit (m (b + idx va (l+1))))
        (upd m (b + idx va (l+1)) (setA (m (b + idx va (l+1)))))).1 := by
  rw [walkL]; simp only [p, ite_true]; rw [ite_eq_right np]

theorem walkL_pd (va b : Nat) (w u x : Bool) (m : Nat → Nat)
    (p : present (m (b + idx va 1)) = true) (ps : psBit (m (b + idx va 1)) = true) :
    (walkL va 1 b w u x m).1 = some ⟨m (b + idx va 1) % 2 ^ 52 / 2 ^ 21 * 2 ^ 21 +
      va % 2 ^ 21 / 4096 * 4096, w && wBit (m (b + idx va 1)), u && uBit (m (b + idx va 1)),
      gBit (m (b + idx va 1)), b + idx va 1, x || xdBit (m (b + idx va 1)),
      pkOf (m (b + idx va 1))⟩ := by
  rw [walkL]; simp [p, ps]

/-- A cold-PSC hardware walk of any address below 2 MiB under a `Live` tenant
root reaches PD entry 0 (`131`): a present, writable, supervisor, non-global
2 MiB leaf with identity frame. -/
theorem low_walk {b : ByteArray} {t : Tenant} {s : MSt} (live : Live b t s)
    (cold : ∀ k key, s.psc (pcid s) k key = none) {va : Nat} (hva : va < 2^21) :
    ∃ a, (walkFrom s va).1 = some ⟨va / 4096 * 4096, true, false, false, a, false, 0⟩ := by
  have cert := live.certified
  simp only [accept, Bool.and_eq_true] at cert
  have e (l : Nat) (hl : l < 3) := live.tables t l (by omega) 0 (by decide)
  have e0 := e 0 (by decide)
  have e1 := e 1 (by decide)
  have e2 := e 2 (by decide)
  rw [checked cert.1 t 0 (by decide) 0 (by decide)] at e0
  rw [checked cert.1 t 1 (by decide) 0 (by decide)] at e1
  rw [checked cert.1 t 2 (by decide) 0 (by decide)] at e2
  simp only [Sys.KBootPages.expected, ite_true, Nat.add_zero] at e0 e1 e2
  simp only [walkFrom, X86.start, cold, live.activeRoot]
  unfold Same at e0 e1 e2
  have hR : Sys.KBootPages.root t < 300 := by cases t <;> decide
  generalize Sys.KBootPages.root t = R at e0 e1 e2 hR ⊢
  generalize s.mem = m at e0 e1 e2
  try simp only [Nat.zero_add, Nat.add_zero] at e0 e1 e2
  clear e cert live cold
  generalize hv0 : m (R * 4096) = v0 at e0
  generalize hv1 : m ((R+1) * 4096) = v1 at e1
  generalize hv2 : m ((R+2) * 4096) = v2 at e2
  have b0 : v0 < 4503599627370496 := by omega
  have b1 : v1 < 4503599627370496 := by omega
  have b2 : v2 < 4503599627370496 := by omega
  have p0 : present v0 = true := by simp only [present, decide_eq_true_eq]; omega
  have p1 : present v1 = true := by simp only [present, decide_eq_true_eq]; omega
  have p2 : present v2 = true := by simp only [present, decide_eq_true_eq]; omega
  have s0 : psBit v0 = false := by simp only [psBit, decide_eq_false_iff_not]; omega
  have s1 : psBit v1 = false := by simp only [psBit, decide_eq_false_iff_not]; omega
  have s2 : psBit v2 = true := by simp only [psBit, decide_eq_true_eq]; omega
  have w0 : wBit v0 = true := by simp only [wBit, decide_eq_true_eq]; omega
  have w1 : wBit v1 = true := by simp only [wBit, decide_eq_true_eq]; omega
  have w2 : wBit v2 = true := by simp only [wBit, decide_eq_true_eq]; omega
  have u2 : uBit v2 = false := by simp only [uBit, decide_eq_false_iff_not]; omega
  have g2 : gBit v2 = false := by simp only [gBit, decide_eq_false_iff_not]; omega
  have x0 : xdBit v0 = false := by simp only [xdBit, p63, decide_eq_false_iff_not]; omega
  have x1 : xdBit v1 = false := by simp only [xdBit, p63, decide_eq_false_iff_not]; omega
  have x2 : xdBit v2 = false := by simp only [xdBit, p63, decide_eq_false_iff_not]; omega
  have k2 : pkOf v2 = 0 := by simp only [pkOf, p59]; omega
  have n0 : nextBase v0 = (R+1)*4096 := by
    unfold nextBase; rw [p52, Nat.mod_eq_of_lt b0]; omega
  have n1 : nextBase v1 = (R+2)*4096 := by
    unfold nextBase; rw [p52, Nat.mod_eq_of_lt b1]; omega
  have f2 : v2 % 2 ^ 52 / 2 ^ 21 * 2 ^ 21 = 0 := by
    rw [p52, Nat.mod_eq_of_lt b2, show (2:Nat)^21 = 2097152 from rfl]; omega
  have m1 : upd m (R * 4096) (setA v0) ((R+1) * 4096) = v1 := by
    have c : ((R+1) * 4096 = R * 4096) = False := by simp only [eq_iff_iff, iff_false]; omega
    simp only [upd, c, ite_false, hv1]
  have m2 : upd (upd m (R * 4096) (setA v0)) ((R+1) * 4096) (setA v1) ((R+2) * 4096) = v2 := by
    have c : ((R+2) * 4096 = R * 4096) = False := by simp only [eq_iff_iff, iff_false]; omega
    have c' : ((R+2) * 4096 = (R+1) * 4096) = False := by simp only [eq_iff_iff, iff_false]; omega
    simp only [upd, c, c', ite_false, hv2]
  have i3 := idx_low hva 3 (by decide)
  have i2 := idx_low hva 2 (by decide)
  have i1 := idx_low hva 1 (by decide)
  have fr : va % 2 ^ 21 / 4096 * 4096 = va / 4096 * 4096 := by rw [Nat.mod_eq_of_lt hva]
  rw [walkL_next _ 2 _ _ _ _ _ (by rw [i3]; simp only [Nat.add_zero]; rw [hv0]; exact p0)
    (by simp)]
  rw [i3]; simp only [Nat.add_zero]; rw [hv0, n0]
  rw [walkL_next _ 1 _ _ _ _ _ (by rw [i2]; simp only [Nat.add_zero]; rw [m1]; exact p1)
    (by rw [i2]; simp only [Nat.add_zero]; rw [m1, s1]; simp)]
  rw [i2]; simp only [Nat.add_zero]; rw [m1, n1]
  rw [walkL_pd _ _ _ _ _ _ (by rw [i1]; simp only [Nat.add_zero]; rw [m2]; exact p2)
    (by rw [i1]; simp only [Nat.add_zero]; rw [m2]; exact s2)]
  rw [i1]; simp only [Nat.add_zero]; rw [m2, f2, fr, Nat.zero_add, w0, w1, w2, u2, g2, x0, x1, x2, k2]
  exact ⟨(R + 2) * 4096, by simp⟩

/-! ## Supervisor fills -/

open ServicePilotCallerReady (fill fill_keep)
open ServicePilotContextB (sup)
open ServicePilotDenied (TableByte target access Writable)
open ServicePilotDeniedB (WritableB)

/-- The leaf `low_walk` reaches. -/
def lowLeaf (va a : Nat) : Leaf := ⟨va / 4096 * 4096, true, false, false, a, false, 0⟩

theorem fill_tlb {s : MSt} {va a : Nat} (hw : (walkFrom s va).1 = some (lowLeaf va a))
    (cpl : s.cpl ≠ 3) :
    (fill s va true).tlb = fun q v => if q = pcid s ∧ v = vpn va
      then some (X86.enc (lowLeaf va a) true) else s.tlb q v := by
  have ok : allowed s true (lowLeaf va a).w (lowLeaf va a).u (lowLeaf va a).pk = true := by
    simp [allowed, cpl, lowLeaf]
  simp only [fill, xmiss, hw, ok, ite_true, Bool.true_or]
  rfl

theorem enc_low (va a : Nat) (hva : va < 2^21) :
    wBit (X86.enc (lowLeaf va a) true) = true ∧ uBit (X86.enc (lowLeaf va a) true) = false ∧
    dBit (X86.enc (lowLeaf va a) true) = true ∧ pkOf (X86.enc (lowLeaf va a) true) = 0 ∧
    fr (X86.enc (lowLeaf va a) true) + va % 4096 = va := by
  have hv : va < 2097152 := hva
  have e : X86.enc (lowLeaf va a) true = va / 4096 * 4096 + 66 := by
    have m : va / 4096 * 4096 % 2 ^ 52 = va / 4096 * 4096 := Nat.mod_eq_of_lt (by rw [p52]; omega)
    simp only [X86.enc, lowLeaf, m]; simp
  rw [e]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [wBit, decide_eq_true_eq]; omega
  · simp only [uBit, decide_eq_false_iff_not]; omega
  · simp only [dBit, decide_eq_true_eq]; omega
  · simp only [pkOf, p59]; omega
  · simp only [fr, nextBase, p52]; rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- A supervisor write miss below 2 MiB under a `Live` root with cold PSC
caches an identity, writable, supervisor, dirty translation. -/
theorem fill_hit {b : ByteArray} {t : Tenant} {s : MSt} (live : Live b t s)
    (cold : ∀ k key, s.psc (pcid s) k key = none) (cpl : s.cpl ≠ 3)
    {va : Nat} (hva : va < 2^21) (w : Bool) : Low.Hit (fill s va true) va w := by
  obtain ⟨a, hw⟩ := low_walk live cold hva
  obtain ⟨wb, ub, db, pk, fr⟩ := enc_low va a hva
  refine ⟨by unfold KBASE; simp only [Nat.shiftLeft_eq] at *; omega, X86.enc (lowLeaf va a) true,
    ?_, by simp [db], ?_, fr⟩
  · rw [show pcid (fill s va true) = pcid s from rfl, fill_tlb hw cpl]; simp [look]
  · rw [wb, ub, pk]; simp [allowed, show (fill s va true).cpl = s.cpl from rfl, cpl]

theorem fill_live {b : ByteArray} {t : Tenant} {s : MSt} (live : Live b t s) (va : Nat) (wr : Bool) :
    Live b t (fill s va wr) := ⟨live.certified, live.tables, live.activeRoot⟩

theorem fill_safe {b : ByteArray} {t : Tenant} {s : MSt} (live : Live b t s)
    (cold : ∀ k key, s.psc (pcid s) k key = none) (cpl : s.cpl ≠ 3)
    {va : Nat} (hva : va < 2^21) (safe : BootCache.Safe t s) :
    BootCache.Safe t (fill s va true) := by
  obtain ⟨a, hw⟩ := low_walk live cold hva
  have ub := (enc_low va a hva).2.1
  have tl := fill_tlb hw cpl
  have pc : pcid (fill s va true) = pcid s := rfl
  have g : GTAG ≠ pcid s := by
    have := Nat.mod_lt s.cr3 (by decide : 4096 > 0); show 4096 ≠ s.cr3 % 4096; omega
  constructor
  · intro v e h
    rw [tl] at h
    simp only [g, false_and, ite_false] at h
    exact safe.globals v e h
  · intro v e h hu
    rw [pc, tl] at h
    simp only [true_and] at h
    split at h
    · simp only [Option.some.injEq] at h; rw [← h, ub] at hu; cases hu
    · exact safe.localFrame v e h hu

/-- Ring-0 view of a machine state. -/
def supM (m : MSt) : MSt := { m with cpl := 0 }

/-- Supervisor write misses on the four pages delivery needs: tenant `i`'s
stack, both job slots and the result word, in that order. -/
def ctxFill (i : Bool) (m : MSt) : MSt :=
  fill (fill (fill (fill m (BootWrapped.stack i) true) (8*slot false) true) (8*slot true) true)
    (8*result) true

/-- The CPL3 state whose TLB holds those supervisor fills (all other fields unchanged). -/
def prime (i : Bool) (x : XSt) : XSt := { x with m := { x.m with tlb := (ctxFill i (supM x.m)).tlb } }

theorem sup_prime (i : Bool) (x : XSt) : (sup (prime i x)).m = ctxFill i (supM x.m) := rfl

theorem ctxFill_live {b : ByteArray} {t : Tenant} {m : MSt} (live : Live b t m) (i : Bool) :
    Live b t (ctxFill i m) := ⟨live.certified, live.tables, live.activeRoot⟩

theorem lows (i : Bool) : BootWrapped.stack i < 2^21 ∧ 8*slot false < 2^21 ∧
    8*slot true < 2^21 ∧ 8*result < 2^21 := by cases i <;> decide

/-- `Context` in the ring-0 view after the supervisor fills. -/
theorem ctxFill_context {b : ByteArray} {t : Tenant} {m : MSt} (live : Live b t m)
    (cold : ∀ k key, m.psc (pcid m) k key = none) (cpl : m.cpl ≠ 3) (i : Bool) (x : XSt)
    (hx : x.m = ctxFill i m) : Context x i := by
  obtain ⟨l0, l1, l2, l3⟩ := lows i
  have v1 : vpn (BootWrapped.stack i) ≠ vpn (8*slot false) := by cases i <;> decide
  have v2 : vpn (BootWrapped.stack i) ≠ vpn (8*slot true) := by cases i <;> decide
  have v3 : vpn (BootWrapped.stack i) ≠ vpn (8*result) := by cases i <;> decide
  have v4 : vpn (8*slot false) ≠ vpn (8*slot true) := by decide
  have v5 : vpn (8*slot false) ≠ vpn (8*result) := by decide
  have v6 : vpn (8*slot true) ≠ vpn (8*result) := by decide
  have f1 : Live b t (fill m (BootWrapped.stack i) true) := ⟨live.certified, live.tables, live.activeRoot⟩
  have f2 : Live b t (fill (fill m (BootWrapped.stack i) true) (8*slot false) true) :=
    ⟨live.certified, live.tables, live.activeRoot⟩
  have f3 : Live b t (fill (fill (fill m (BootWrapped.stack i) true) (8*slot false) true)
    (8*slot true) true) := ⟨live.certified, live.tables, live.activeRoot⟩
  refine ⟨fun w => ?_, fun j w => ?_, fun w => ?_⟩ <;> rw [hx]
  · exact fill_keep (fill_keep (fill_keep (fill_hit live cold cpl l0 w) v1) v2) v3
  · cases j
    · exact fill_keep (fill_keep (fill_hit f1 cold cpl l1 w) v4) v5
    · exact fill_keep (fill_hit f2 cold cpl l2 w) v6
  · exact fill_hit f3 cold cpl l3 w

/-- The fills keep the CPL3 `Ready` invariant: they add only supervisor,
non-global entries under the active PCID. -/
theorem prime_ready {b : ByteArray} {t : Tenant} {x : XSt} (h : BootCacheWalk.Ready b t x.m)
    (cold : ∀ k key, x.m.psc (pcid x.m) k key = none) (i : Bool) :
    BootCacheWalk.Ready b t (prime i x).m := by
  obtain ⟨l0, l1, l2, l3⟩ := lows i
  have cpl : (supM x.m).cpl ≠ 3 := by simp [supM]
  have live : Live b t (supM x.m) := ⟨h.live.certified, h.live.tables, h.live.activeRoot⟩
  have safe : BootCache.Safe t (supM x.m) := ⟨h.tlb.globals, h.tlb.localFrame⟩
  have s4 : BootCache.Safe t (ctxFill i (supM x.m)) :=
    fill_safe (fill_live (fill_live (fill_live live _ _) _ _) _ _) cold cpl l3
      (fill_safe (fill_live (fill_live live _ _) _ _) cold cpl l2
      (fill_safe (fill_live live _ _) cold cpl l1 (fill_safe live cold cpl l0 safe)))
  exact ⟨⟨h.live.certified, h.live.tables, h.live.activeRoot⟩, h.psc,
    ⟨s4.globals, s4.localFrame⟩, h.user⟩

/-- Main derivation: from any CPL3 `Ready` state with cold PSC for its PCID,
the supervisor fills give `Context (sup _) i`, for either tenant root and either
record `i`. -/
theorem prime_context {b : ByteArray} {t : Tenant} {x : XSt} (h : BootCacheWalk.Ready b t x.m)
    (cold : ∀ k key, x.m.psc (pcid x.m) k key = none) (i : Bool) :
    Context (sup (prime i x)) i :=
  ctxFill_context (m := supM x.m) ⟨h.live.certified, h.live.tables, h.live.activeRoot⟩ cold
    (by simp [supM]) i _ (sup_prime i x)

/-! ## Delivery for tenant A in the ring-0 view -/

open ServicePilotDenied (install_mem frame_val walk_not_writable)

/-- Attempt (at CPL3), switch to ring 0, then A's delivery and register save. -/
def deliveredSupA (s : XSt) (op : Insn) (tr : Trap) : XSt :=
  save (install (sup (access s op)) false tr)

/-- `ServicePilotDenied.delivered_writes` with `Context` on the ring-0 view. -/
theorem delivered_writesSupA {b : ByteArray} {t : Tenant} {s : XSt}
    (live : Live b t s.m) (psc : PscSound s.m) {op : Insn} {ra : Nat} {wr : Bool}
    (acc : target op = some (ra, wr)) (deny : (xlate s.m (s.m.reg ra) wr).1 = none)
    (ctx : Context (sup s) false) (root : s.m.mem (token false+8) = s.m.cr3)
    (peer : s.m.mem (token false+16) = token true) (tr : Trap) :
    Saved (install (sup (access s op)) false tr) (deliveredSupA s op tr) false ∧
      (deliveredSupA s op tr).m.mem current = token false ∧
      ∀ a, ¬ Writable t a → (deliveredSupA s op tr).m.mem a = s.m.mem a := by
  obtain ⟨_, tl, c3, _, sm, ac, pk, _, w⟩ := ServicePilotDenied.denied_step live psc acc deny
  have st : Low.Stable (sup s) (sup (access s op)) := ⟨tl, c3, rfl, sm, ac, pk⟩
  have ctx1 : Context (sup (access s op)) false :=
    ⟨fun w => st.hit (ctx.stackPage w), fun j w => st.hit (ctx.jobs j w),
     fun w => st.hit (ctx.resultPage w)⟩
  have keep (a) (h : ¬TableByte t a) : (sup (access s op)).m.mem a = s.m.mem a :=
    (w a).resolve_right h
  have n8 : ¬TableByte t (token false + 8) := by
    cases t <;> simp [TableByte, token, Sys.KBootPages.root]
  have n16 : ¬TableByte t (token false + 16) := by
    cases t <;> simp [TableByte, token, Sys.KBootPages.root]
  have root1 : (sup (access s op)).m.mem (token false+8) = (sup (access s op)).m.cr3 := by
    rw [keep _ n8]; exact root.trans c3.symm
  have peer1 : (sup (access s op)).m.mem (token false+16) = token true := by
    rw [keep _ n16]; exact peer
  obtain ⟨inc, -, -⟩ := installed ctx1 root1 peer1 tr
  have saved := save_correct inc
  unfold deliveredSupA
  have mx := install_mem (sup (access s op)) tr
  generalize hx : install (sup (access s op)) false tr = x at inc saved mx ⊢
  have sp : (cld x).r RSP = frame false + 120 := inc.sp
  have kb : X86.KBASE = 140737488355328 := by decide
  have sk : BootWrapped.stack false = 0x10cf48 := by decide
  have hits (k) (hk : k < regs.length) :
      Low.Hit (cld x).m ((cld x).r RSP - 8*(k+1)) true := by
    rw [sp, frame_val]; change k < 15 at hk
    apply same_page (inc.stackPage true) (by rw [kb]; omega)
    unfold X86.vpn; rw [sk]; omega
  have pr := Low.pushes regs (cld x) (by decide) (by rw [sp, frame_val]; decide) hits
  have rest := pr.2.2.1
  have len : 8 * regs.length = 120 := rfl
  rw [sp, len] at rest
  refine ⟨saved, saved.active, ?_⟩
  intro a na
  simp only [Writable, not_or, not_and, Nat.not_lt] at na
  obtain ⟨nt, nc, nf⟩ := na
  have outside : a < frame false + 120 - 120 ∨ frame false + 120 ≤ a := by
    by_cases h : frame false ≤ a
    · exact Or.inr (by have := nf h; omega)
    · exact Or.inl (by omega)
  have lo : a < frame false ∨ frame false + 176 ≤ a := by
    by_cases h : frame false ≤ a
    · exact Or.inr (nf h)
    · exact Or.inl (by omega)
  unfold save
  rw [rest a outside]
  exact (mx a nc lo).trans (keep a nt)

/-! ## Non-vacuous delivery theorems (premises discharged from `Ready` + cold PSC) -/

/-- Tenant A: any denied CPL3 access from a primed `Ready` state is delivered
(ring 0) to `Saved`, `current = token false`, and writes only `Writable`. -/
theorem delivered_primedA {b : ByteArray} {t : Tenant} {x : XSt}
    (h : BootCacheWalk.Ready b t x.m) (cold : ∀ k key, x.m.psc (pcid x.m) k key = none)
    {op : Insn} {ra : Nat} {wr : Bool} (acc : target op = some (ra, wr))
    (deny : (xlate (prime false x).m (x.m.reg ra) wr).1 = none)
    (root : x.m.mem (token false+8) = x.m.cr3) (peer : x.m.mem (token false+16) = token true)
    (tr : Trap) :
    Saved (install (sup (access (prime false x) op)) false tr)
        (deliveredSupA (prime false x) op tr) false ∧
      (deliveredSupA (prime false x) op tr).m.mem current = token false ∧
      ∀ a, ¬ Writable t a → (deliveredSupA (prime false x) op tr).m.mem a = x.m.mem a :=
  have r := prime_ready h cold false
  delivered_writesSupA r.live r.psc acc deny (prime_context h cold false) root peer tr

theorem prefix_primedA {b : ByteArray} {t : Tenant} {x : XSt}
    (h : BootCacheWalk.Ready b t x.m) (cold : ∀ k key, x.m.psc (pcid x.m) k key = none)
    {op : Insn} {ra : Nat} {wr : Bool} (acc : target op = some (ra, wr))
    (deny : (xlate (prime false x).m (x.m.reg ra) wr).1 = none)
    (root : x.m.mem (token false+8) = x.m.cr3) (peer : x.m.mem (token false+16) = token true)
    (tr : Trap) (log : List Nat)
    (ok : ∀ p ∈ log, ∃ t' k v, Walk b (Sys.KBootPages.root t') k v p) :
    log.map (deliveredSupA (prime false x) op tr).m.mem = log.map x.m.mem := by
  apply List.map_congr_left
  intro p hp
  obtain ⟨t', k, v, w⟩ := ok p hp
  exact (delivered_primedA h cold acc deny root peer tr).2.2 p
    (walk_not_writable h.live.certified t t' w)

/-- Tenant B: `ServicePilotContextB.delivered_readySup` with `Context (sup _)` derived. -/
theorem delivered_primedB {b : ByteArray} {x : XSt}
    (h : BootCacheWalk.Ready b .b x.m) (cold : ∀ k key, x.m.psc (pcid x.m) k key = none)
    {op : Insn} {ra : Nat} {wr : Bool} (acc : target op = some (ra, wr))
    (deny : (xlate (prime true x).m (x.m.reg ra) wr).1 = none)
    (root : x.m.mem (token true+8) = x.m.cr3) (peer : x.m.mem (token true+16) = token false)
    (tr : Trap) :
    Saved (install (sup (access (prime true x) op)) true tr)
        (ServicePilotContextB.deliveredSupB (prime true x) op tr) true ∧
      (ServicePilotContextB.deliveredSupB (prime true x) op tr).m.mem current = token true ∧
      ∀ a, ¬ WritableB a →
        (ServicePilotContextB.deliveredSupB (prime true x) op tr).m.mem a = x.m.mem a :=
  ServicePilotContextB.delivered_readySup (prime_ready h cold true) acc deny
    (prime_context h cold true) root peer tr

theorem prefix_primedB {b : ByteArray} {x : XSt}
    (h : BootCacheWalk.Ready b .b x.m) (cold : ∀ k key, x.m.psc (pcid x.m) k key = none)
    {op : Insn} {ra : Nat} {wr : Bool} (acc : target op = some (ra, wr))
    (deny : (xlate (prime true x).m (x.m.reg ra) wr).1 = none)
    (root : x.m.mem (token true+8) = x.m.cr3) (peer : x.m.mem (token true+16) = token false)
    (tr : Trap) (log : List Nat)
    (ok : ∀ p ∈ log, ∃ t' k v, Walk b (Sys.KBootPages.root t') k v p) :
    log.map (ServicePilotContextB.deliveredSupB (prime true x) op tr).m.mem = log.map x.m.mem :=
  ServicePilotContextB.prefix_unchangedSup (prime_ready h cold true) acc deny
    (prime_context h cold true) root peer tr log ok

/-! ## Non-vacuity witness on the shipped pilot image -/

open ServicePilotWitnessElf (pilot pilotView)

/-- Table pages of both tenants (frames 259..262 and 269..272). -/
def tablePage (a : Nat) : Prop :=
  (259 ≤ a / 4096 ∧ a / 4096 < 263) ∨ (269 ≤ a / 4096 ∧ a / 4096 < 273)

instance (a : Nat) : Decidable (tablePage a) := by unfold tablePage; infer_instance

/-- Normalized table words on the table pages, the loaded byte image elsewhere. -/
def wmem (a : Nat) : Nat :=
  if tablePage a then imageMem pilot a else BootCacheWalk.byteImageMem pilot a

def ten (i : Bool) : Tenant := if i then .b else .a

/-- Freshly switched-in CPL3 state of tenant `i` with every register at KBASE. -/
def raw (i : Bool) : XSt :=
  { m := { BootCacheLive.initial pilot (ten i) with reg := fun _ => KBASE, mem := wmem } }

/-- The witness: `raw i` after the supervisor fills. -/
def wit (i : Bool) : XSt := prime i (raw i)

theorem wmem_tables : Tables pilot wmem := by
  intro t l hl k hk
  have : tablePage ((Sys.KBootPages.root t + l) * 4096 + k) := by
    unfold tablePage; cases t <;> simp only [Sys.KBootPages.root] <;> omega
  simp only [wmem, this, ite_true]
  exact imageMem_tables pilot t l hl k hk

theorem pilot_cr3 (t : Tenant) : jobCR3 pilot t = Sys.KBootPages.root t * 4096 := by
  have h := ServicePilotWitnessElf.pilot_pages
  simp only [accept, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h.2 t (by cases t <;> simp)

theorem raw_ready (i : Bool) : BootCacheWalk.Ready pilot (ten i) (raw i).m :=
  ⟨live_of_job ServicePilotWitnessElf.pilot_pages wmem_tables rfl,
    pscSound_cold (fun _ _ => rfl), ⟨fun _ _ h => (by cases h), fun _ _ h _ => (by cases h)⟩, rfl⟩

theorem raw_cold (i : Bool) : ∀ k key, (raw i).m.psc (pcid (raw i).m) k key = none :=
  fun _ _ => rfl

theorem raw_root (i : Bool) : (raw i).m.mem (token i + 8) = (raw i).m.cr3 := by
  change wmem (token i + 8) = jobCR3 pilot (ten i)
  rw [pilot_cr3]
  have n : ¬ tablePage (token i + 8) := by cases i <;> decide
  simp only [wmem, n, ite_false, BootCacheWalk.byteImageMem, pilotView.le]
  cases i <;> decide +kernel

theorem raw_peer (i : Bool) : (raw i).m.mem (token i + 16) = token (!i) := by
  change wmem (token i + 16) = token (!i)
  have n : ¬ tablePage (token i + 16) := by cases i <;> decide
  simp only [wmem, n, ite_false, BootCacheWalk.byteImageMem, pilotView.le]
  cases i <;> decide +kernel

/-- The load `mov r0, [r0]` from KBASE faults at CPL3 in the witness. -/
theorem wit_deny (i : Bool) : (xlate (wit i).m ((raw i).m.reg 0) false).1 = none :=
  ServicePilotDeniedB.faults_kbase _ false rfl (Nat.le_refl _)

theorem ld_target : target (.ld 0 0) = some (0, false) := rfl

/-- Non-vacuity: the witness is a CPL3 `Ready` state whose ring-0 view has
`Context`, while its CPL3 view does not, and every premise of
`delivered_primedA`/`delivered_primedB` holds for it. -/
theorem wit_premises (i : Bool) :
    BootCacheWalk.Ready pilot (ten i) (wit i).m ∧ Context (sup (wit i)) i ∧
      ¬ Context (wit i) i ∧
      (xlate (wit i).m ((raw i).m.reg 0) false).1 = none ∧
      (raw i).m.mem (token i + 8) = (raw i).m.cr3 ∧
      (raw i).m.mem (token i + 16) = token (!i) := by
  have r : BootCacheWalk.Ready pilot (ten i) (wit i).m := prime_ready (raw_ready i) (raw_cold i) i
  have c : Context (sup (wit i)) i := prime_context (raw_ready i) (raw_cold i) i
  have n : ¬ Context (wit i) i := ServicePilotContextB.no_context r.tlb r.user i
  exact ⟨r, c, n, wit_deny i, raw_root i, raw_peer i⟩

/-- Concrete instance for A: delivery of the faulting KBASE load. -/
theorem wit_deliveredA (tr : Trap) :
    Saved (install (sup (access (prime false (raw false)) (.ld 0 0))) false tr)
        (deliveredSupA (prime false (raw false)) (.ld 0 0) tr) false ∧
      (deliveredSupA (prime false (raw false)) (.ld 0 0) tr).m.mem current = token false ∧
      ∀ a, ¬ Writable .a a → (deliveredSupA (prime false (raw false)) (.ld 0 0) tr).m.mem a = (raw false).m.mem a :=
  have r : BootCacheWalk.Ready pilot .a (raw false).m := raw_ready false
  have d : (xlate (prime false (raw false)).m ((raw false).m.reg 0) false).1 = none := wit_deny false
  delivered_primedA (x := raw false) (op := .ld 0 0) r (raw_cold false) ld_target d
    (raw_root false) (raw_peer false) tr

/-- Concrete instance for B. -/
theorem wit_deliveredB (tr : Trap) :
    Saved (install (sup (access (prime true (raw true)) (.ld 0 0))) true tr)
        (ServicePilotContextB.deliveredSupB (prime true (raw true)) (.ld 0 0) tr) true ∧
      (ServicePilotContextB.deliveredSupB (prime true (raw true)) (.ld 0 0) tr).m.mem current = token true ∧
      ∀ a, ¬ WritableB a →
        (ServicePilotContextB.deliveredSupB (prime true (raw true)) (.ld 0 0) tr).m.mem a = (raw true).m.mem a :=
  have r : BootCacheWalk.Ready pilot .b (raw true).m := raw_ready true
  have d : (xlate (prime true (raw true)).m ((raw true).m.reg 0) false).1 = none := wit_deny true
  delivered_primedB (x := raw true) (op := .ld 0 0) r (raw_cold true) ld_target d
    (raw_root true) (raw_peer true) tr

end FormLang.Architecture.ServicePilotSupContext
