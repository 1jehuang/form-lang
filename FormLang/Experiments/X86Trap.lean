import Std

/-!
# G11: non-returning x86-64 entry/exit procedures over an interrupt frame

Kernel need (framekernel gap G11): the `global_asm!`/naked entry stubs in
`trap`, `syscall` and `context` (`swapgs`, stack switch, `iretq`, `sysretq`).
They are not SysV functions: they are entered by a hardware event, not a
`call`, and they leave by `iretq`/`sysretq`, never by `ret`.

Specification source: Intel SDM (Order No. 325462, rev. 084 or later),
Vol. 2A/2B `IRET/IRETD/IRETQ`, `SWAPGS`, `SYSCALL`, `SYSRET`, and Vol. 3A
§6.14 (64-bit interrupt stack frame). Only the behavior used below is fixed;
everything else is left open by quantifying over it.

Model scope and abstractions (explicit, not hardware claims):

* Memory is a map from 8-byte slot indices to values; `rsp` counts slots.
* `rsp` is a separate field; `gpr 4` is unused.
* Straight-line `rip` advance is not modelled; `rip` matters only at exit.
* Only delivery from CPL 3 to an interrupt gate with RSP0 (no IST) and the
  64-bit `SYSCALL` path are modelled. A failed check (`#GP`/`#UD`) is `none`.
* `rsp0` is 16-byte aligned (SDM 6.14.2); with slot addressing that is a
  precondition the kernel already meets, not a modelled check.

Results (all proved, no axioms beyond Lean's core):

* `NR`: a non-returning procedure is straight code plus a terminal
  `iretq`/`sysretq`. Nothing can follow the terminal by construction.
* `KBody`: the callee contract for the body called from a stub. It is **not**
  SysV: no callee-saved registers, no return address; the body may clobber
  every GPR and RFLAGS. It must keep `rsp`, `cs`, the GS pair, the stub's
  frame window, and the per-CPU slots the stub uses.
* `irq_roundtrip`: interrupt delivery from CPL 3, then `swapgs; push*; body;
  pop*; swapgs; iretq` returns to the interrupted user context: all saved
  GPRs, `rsp`, `rip`, `rflags`, `cs`, `ss`, `gs`, `kgs` restored, CPL 3.
* `syscall_roundtrip`: `SYSCALL`, then `swapgs; save user rsp; load kernel
  rsp; push*; body; pop*; restore user rsp; swapgs; sysretq` returns to the
  next user instruction with GPRs restored (RCX/R11 hold the SDM values),
  RFLAGS = `sysretFlags` of the entry flags, and **never faults in ring 0**.
* `sysret_frame_needed`: with a body that breaks the frame clause (writes a
  non-canonical RCX into the saved slot, as `ptrace` can), `sysretq` faults at
  CPL 0. The frame clause of `KBody` is necessary.
* `missing_swapgs_leaks`: dropping the exit `swapgs` leaves the kernel GS base
  live in user mode.
* `iret_exit_not_sysv`: an exit that drops CPL 0 to CPL 3 cannot meet the SysV
  return contract, whatever the code.
-/

set_option linter.deprecated false

namespace FormLang.Experiments.X86Trap

def upd (f : Nat → Nat) (k v : Nat) : Nat → Nat := fun j => if j = k then v else f j

structure St where
  gpr : Nat → Nat
  rsp : Nat
  rip : Nat
  rflags : Nat
  cs : Nat
  ss : Nat
  gs : Nat      -- IA32_GS_BASE
  kgs : Nat     -- IA32_KERNEL_GS_BASE
  mem : Nat → Nat
  rsp0 : Nat    -- TSS.RSP0
  lstar : Nat   -- IA32_LSTAR
  fmask : Nat   -- IA32_FMASK

def cpl (s : St) : Nat := s.cs % 4

/-- 48-bit canonical addresses (4-level paging). -/
def canonical (a : Nat) : Prop := a < 2 ^ 47 ∨ (2 ^ 64 - 2 ^ 47 ≤ a ∧ a < 2 ^ 64)
instance (a : Nat) : Decidable (canonical a) := by unfold canonical; infer_instance

def RCX : Nat := 1
def R11 : Nat := 11
def KCS : Nat := 0x08
def KSS : Nat := 0x10
def UCS : Nat := 0x33
def USS : Nat := 0x2b

/-- Straight-line instructions available inside a stub. `body f` is a call to
any kernel code, given as its state transformer (`none` = it faults). -/
inductive Ins where
  | swapgs
  | push (r : Nat)
  | pop (r : Nat)
  | stGs (off : Nat)   -- mov gs:[off], rsp
  | ldGs (off : Nat)   -- mov rsp, gs:[off]
  | body (f : St → Option St)

def step : Ins → St → Option St
  | .swapgs, s => if cpl s = 0 then some { s with gs := s.kgs, kgs := s.gs } else none
  | .push r, s => some { s with rsp := s.rsp - 1, mem := upd s.mem (s.rsp - 1) (s.gpr r) }
  | .pop r, s => some { s with gpr := upd s.gpr r (s.mem s.rsp), rsp := s.rsp + 1 }
  | .stGs o, s => some { s with mem := upd s.mem (s.gs + o) s.rsp }
  | .ldGs o, s => some { s with rsp := s.mem (s.gs + o) }
  | .body f, s => f s

def run : List Ins → St → Option St
  | [], s => some s
  | i :: is, s => (step i s).bind (run is)

theorem run_append (a b : List Ins) (s : St) : run (a ++ b) s = (run a s).bind (run b) := by
  induction a generalizing s with
  | nil => rfl
  | cons i is ih =>
    simp only [List.cons_append, run]
    cases step i s <;> simp [ih]

/-- Terminal instructions. -/
inductive Term where
  | iretq
  | sysretq

/-- SDM `SYSRET`: `RFLAGS := (R11 AND 3C7FD7H) OR 2`. -/
def sysretFlags (r : Nat) : Nat := (r &&& 0x3C7FD7) ||| 2

def term : Term → St → Option St
  | .iretq, s =>
      if cpl s = 0 ∧ canonical (s.mem s.rsp) then
        some { s with rip := s.mem s.rsp, cs := s.mem (s.rsp + 1), rflags := s.mem (s.rsp + 2),
                      rsp := s.mem (s.rsp + 3), ss := s.mem (s.rsp + 4) }
      else none
  | .sysretq, s =>
      if cpl s = 0 ∧ canonical (s.gpr RCX) then
        some { s with rip := s.gpr RCX, rflags := sysretFlags (s.gpr R11), cs := UCS, ss := USS }
      else none

/-- A non-returning procedure: straight code and a terminal exit. -/
structure NR where
  code : List Ins
  exit : Term

def NR.run (p : NR) (s : St) : Option St := (X86Trap.run p.code s).bind (term p.exit)

/-! ## Hardware events -/

/-- The 64-bit interrupt frame at `b`: RIP, CS, RFLAGS, RSP, SS (lowest first). -/
def frameMem (s : St) (b : Nat) : Nat → Nat := fun a =>
  if a = b then s.rip else if a = b + 1 then s.cs else if a = b + 2 then s.rflags
  else if a = b + 3 then s.rsp else if a = b + 4 then s.ss else s.mem a

/-- Interrupt-gate RFLAGS update (IF cleared; TF/NT/RF left open as `gf`). -/
def deliver (handler : Nat) (gf : Nat → Nat) (s : St) : St :=
  { s with rsp := s.rsp0 - 5, mem := frameMem s (s.rsp0 - 5), cs := KCS, ss := KSS,
           rip := handler, rflags := gf s.rflags }

/-- `SYSCALL`; `s.rip` is the address of the next instruction. RSP is not
switched by hardware. -/
def syscallEv (s : St) : St :=
  { s with gpr := upd (upd s.gpr RCX s.rip) R11 s.rflags, rip := s.lstar, cs := KCS, ss := KSS,
           rflags := s.rflags - (s.rflags &&& s.fmask) }

/-! ## The callee contract (not SysV) -/

/-- `KBody W slots f`: whenever `f` runs, it keeps `rsp`, `cs`, both GS bases,
the `W` slots at and above `rsp` (the stub's frame), and the per-CPU slots
`gs + o`, `o ∈ slots`. Every GPR and RFLAGS may be clobbered. -/
def KBody (W : Nat) (slots : List Nat) (f : St → Option St) : Prop :=
  ∀ t t', f t = some t' →
    t'.rsp = t.rsp ∧ t'.cs = t.cs ∧ t'.gs = t.gs ∧ t'.kgs = t.kgs ∧
    (∀ a, t.rsp ≤ a → a < t.rsp + W → t'.mem a = t.mem a) ∧
    (∀ o ∈ slots, t'.mem (t.gs + o) = t.mem (t.gs + o))

def Total (f : St → Option St) : Prop := ∀ t, ∃ t', f t = some t'

/-! ## Push/pop blocks -/

def pushes (rs : List Nat) : List Ins := rs.map .push
def pops (rs : List Nat) : List Ins := rs.reverse.map .pop

def pushedMem (s : St) (rs : List Nat) : Nat → Nat := fun a =>
  if s.rsp - rs.length ≤ a ∧ a < s.rsp then s.gpr (rs.getD (s.rsp - 1 - a) 0) else s.mem a

theorem run_pushes (rs : List Nat) (s : St) (rest : List Ins) (h : rs.length ≤ s.rsp) :
    run (pushes rs ++ rest) s =
      run rest { s with rsp := s.rsp - rs.length, mem := pushedMem s rs } := by
  induction rs generalizing s with
  | nil =>
    simp only [pushes, List.map_nil, List.nil_append, List.length_nil, Nat.sub_zero]
    have e : pushedMem s [] = s.mem := by funext a; simp [pushedMem]; omega
    rw [e]
  | cons r rs ih =>
    simp only [List.length_cons] at h
    simp only [pushes, List.map_cons, List.cons_append, run, step, Option.bind_some]
    rw [show List.map Ins.push rs ++ rest = pushes rs ++ rest from rfl, ih _ (by simp; omega)]
    simp only [List.length_cons]
    congr 2
    · omega
    · funext a
      simp only [pushedMem, upd, List.length_cons]
      by_cases h1 : s.rsp - 1 - rs.length ≤ a ∧ a < s.rsp - 1
      · rw [if_pos h1, if_pos (by omega)]
        obtain ⟨k, hk⟩ : ∃ k, s.rsp - 1 - a = k + 1 := ⟨s.rsp - 1 - a - 1, by omega⟩
        rw [hk, List.getD_cons_succ]; congr 2; omega
      · rw [if_neg h1]
        by_cases h2 : a = s.rsp - 1
        · subst h2; rw [if_pos rfl, if_pos (by omega), show s.rsp - 1 - (s.rsp - 1) = 0 by omega,
            List.getD_cons_zero]
        · rw [if_neg h2, if_neg (by omega)]

theorem run_pops (rs : List Nat) (v : Nat → Nat) (t : St) (rest : List Ins)
    (hm : ∀ i, i < rs.length → t.mem (t.rsp + rs.length - 1 - i) = v (rs.getD i 0)) :
    ∃ g, run (pops rs ++ rest) t = run rest { t with gpr := g, rsp := t.rsp + rs.length } ∧
      (∀ q ∈ rs, g q = v q) ∧ (∀ q, q ∉ rs → g q = t.gpr q) := by
  induction rs generalizing t rest with
  | nil => exact ⟨t.gpr, by simp [pops], by simp, fun _ _ => rfl⟩
  | cons r rs ih =>
    have hm' : ∀ i, i < rs.length → t.mem (t.rsp + rs.length - 1 - i) = v (rs.getD i 0) := by
      intro i hi
      have := hm (i + 1) (by simp; omega)
      simp only [List.length_cons, List.getD_cons_succ] at this
      rw [← this]; congr 1; omega
    have h0 := hm 0 (by simp)
    simp only [List.length_cons, List.getD_cons_zero] at h0
    obtain ⟨g, hg, hin, hout⟩ := ih t (Ins.pop r :: rest) hm'
    refine ⟨upd g r (v r), ?_, ?_, ?_⟩
    · simp only [pops, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append]
      rw [show List.map Ins.pop rs.reverse ++ Ins.pop r :: rest = pops rs ++ (Ins.pop r :: rest)
        from rfl, hg]
      simp only [run, step, Option.bind_some, List.length_cons]
      rw [show t.rsp + rs.length = t.rsp + (rs.length + 1) - 1 - 0 by omega, h0,
        show t.rsp + (rs.length + 1) - 1 - 0 + 1 = t.rsp + (rs.length + 1) by omega]
    · intro q hq
      simp only [upd]
      by_cases e : q = r
      · simp [e]
      · rw [if_neg e]; exact hin q (by simpa [e] using hq)
    · intro q hq
      simp only [List.mem_cons, not_or] at hq
      simp only [upd, if_neg hq.1]; exact hout q hq.2

/-! ## Interrupt entry/exit -/

def irqStub (rs : List Nat) (f : St → Option St) : NR :=
  ⟨Ins.swapgs :: (pushes rs ++ (Ins.body f :: (pops rs ++ [Ins.swapgs]))), .iretq⟩

/-- **Interrupt round trip.** From any CPL-3 state with a canonical `rip` and
room on the kernel stack, delivery followed by the stub returns to exactly the
interrupted context, for every total body meeting `KBody`. -/
theorem irq_roundtrip (rs : List Nat) (f : St → Option St) (handler : Nat) (gf : Nat → Nat)
    (hf : KBody (rs.length + 5) [] f) (ht : Total f) (s : St)
    (hu : cpl s = 3) (hc : canonical s.rip) (hk : rs.length + 5 ≤ s.rsp0) :
    ∃ fin, (irqStub rs f).run (deliver handler gf s) = some fin ∧
      (∀ q ∈ rs, fin.gpr q = s.gpr q) ∧ fin.rsp = s.rsp ∧ fin.rip = s.rip ∧
      fin.rflags = s.rflags ∧ fin.cs = s.cs ∧ fin.ss = s.ss ∧ cpl fin = 3 ∧
      fin.gs = s.gs ∧ fin.kgs = s.kgs := by
  let t0 := deliver handler gf s
  have c0 : cpl t0 = 0 := by simp [t0, cpl, deliver, KCS]
  let t1 : St := { t0 with gs := t0.kgs, kgs := t0.gs }
  let t2 : St := { t1 with rsp := t1.rsp - rs.length, mem := pushedMem t1 rs }
  obtain ⟨t3, h3⟩ := ht t2
  obtain ⟨r3, c3, g3, k3, m3, -⟩ := hf t2 t3 h3
  have hb2 : t2.rsp + rs.length = s.rsp0 - 5 := by simp [t2, t1, t0, deliver]; omega
  have hm : ∀ i, i < rs.length → t3.mem (t3.rsp + rs.length - 1 - i) = s.gpr (rs.getD i 0) := by
    intro i hi
    rw [r3, m3 _ (by omega) (by omega)]
    simp only [t2, pushedMem, t1, t0, deliver]
    rw [if_pos (by omega)]; congr 2; omega
  obtain ⟨g, hg, hin, -⟩ := run_pops rs s.gpr t3 [Ins.swapgs] hm
  -- frame words survive the pushes and the body
  have fr : ∀ j, j < 5 → t3.mem (s.rsp0 - 5 + j) = frameMem s (s.rsp0 - 5) (s.rsp0 - 5 + j) := by
    intro j hj
    rw [m3 _ (by omega) (by omega)]
    simp only [t2, pushedMem, t1, t0, deliver]
    rw [if_neg (by omega)]
  have f0 := fr 0 (by omega); have f1 := fr 1 (by omega); have f2 := fr 2 (by omega)
  have f3 := fr 3 (by omega); have f4 := fr 4 (by omega)
  simp only [frameMem, Nat.add_zero, if_pos, Nat.add_right_cancel_iff] at f0 f1 f2 f3 f4
  simp at f0 f1 f2 f3 f4
  have e3 : t3.rsp + rs.length = s.rsp0 - 5 := by rw [r3]; exact hb2
  let t4 : St := { t3 with gpr := g, rsp := s.rsp0 - 5, gs := t3.kgs, kgs := t3.gs }
  have c3' : t3.cs = KCS := by rw [c3]; rfl
  have hrun : (irqStub rs f).run t0 = term .iretq t4 := by
    simp only [NR.run, irqStub, run, step, c0, if_true, Option.bind_some]
    rw [run_pushes rs t1 _ (by simp [t1, t0, deliver]; omega)]
    simp only [run, step]
    rw [show ({ t1 with rsp := t1.rsp - rs.length, mem := pushedMem t1 rs } : St) = t2 from rfl,
      h3]
    simp only [Option.bind_some, hg, e3, run, step, cpl, c3', KCS]
    simp [t4, c3', KCS]
  have hc4 : cpl t4 = 0 := by simp [t4, cpl, c3', KCS]
  have hm4 : t4.mem t4.rsp = s.rip := f0
  have m1 : t4.mem (t4.rsp + 1) = s.cs := f1
  have m2 : t4.mem (t4.rsp + 2) = s.rflags := f2
  have m3' : t4.mem (t4.rsp + 3) = s.rsp := f3
  have m4 : t4.mem (t4.rsp + 4) = s.ss := f4
  refine ⟨{ t4 with rip := s.rip, cs := s.cs, rflags := s.rflags, rsp := s.rsp, ss := s.ss },
    hrun.trans (by simp [term, hc4, hm4, hc, m1, m2, m3', m4]), ?_⟩
  refine ⟨hin, rfl, rfl, rfl, rfl, rfl, hu, ?_, ?_⟩
  · show t3.kgs = s.gs; rw [k3]; rfl
  · show t3.gs = s.kgs; rw [g3]; rfl

/-! ## SYSCALL entry / SYSRET exit -/

/-- Per-CPU slot offsets (relative to the kernel GS base): saved user RSP and
kernel stack top. -/
def USP : Nat := 0
def KSP : Nat := 1

def sysStub (rs : List Nat) (f : St → Option St) : NR :=
  ⟨[Ins.swapgs, Ins.stGs USP, Ins.ldGs KSP] ++
    (pushes rs ++ (Ins.body f :: (pops rs ++ [Ins.ldGs USP, Ins.swapgs]))), .sysretq⟩

/-- **Syscall round trip.** From any state with canonical `rip`, a kernel
stack `K` (read from the per-CPU slot) with room for the saved registers and
not covering the saved-RSP slot, and a total body meeting `KBody` (frame and
saved-RSP slot kept), the stub returns to the next user instruction. Saved
GPRs get their post-`SYSCALL` values, RCX = return `rip`, RFLAGS =
`sysretFlags` of the user flags, user RSP and GS restored. The exit never
faults in ring 0. -/
theorem syscall_roundtrip (rs : List Nat) (f : St → Option St)
    (hf : KBody rs.length [USP] f) (ht : Total f) (s : St)
    (hc : canonical s.rip) (hrcx : RCX ∈ rs) (hr11 : R11 ∈ rs)
    (hK : rs.length ≤ s.mem (s.kgs + KSP))
    (hslot : s.kgs + USP < s.mem (s.kgs + KSP) - rs.length ∨ s.mem (s.kgs + KSP) ≤ s.kgs + USP) :
    ∃ fin, (sysStub rs f).run (syscallEv s) = some fin ∧
      (∀ q ∈ rs, fin.gpr q = (syscallEv s).gpr q) ∧ fin.gpr RCX = s.rip ∧
      fin.rip = s.rip ∧ fin.rflags = sysretFlags s.rflags ∧ fin.rsp = s.rsp ∧
      fin.cs = UCS ∧ cpl fin = 3 ∧ fin.gs = s.gs ∧ fin.kgs = s.kgs := by
  let K := s.mem (s.kgs + KSP)
  let t0 := syscallEv s
  let t1 : St := { t0 with gs := s.kgs, kgs := s.gs, mem := upd t0.mem (s.kgs + USP) s.rsp,
                           rsp := K }
  let t2 : St := { t1 with rsp := t1.rsp - rs.length, mem := pushedMem t1 rs }
  obtain ⟨t3, h3⟩ := ht t2
  obtain ⟨r3, c3, g3, k3, m3, sl3⟩ := hf t2 t3 h3
  have hm : ∀ i, i < rs.length → t3.mem (t3.rsp + rs.length - 1 - i) = t0.gpr (rs.getD i 0) := by
    intro i hi
    have e : t2.rsp = K - rs.length := rfl
    rw [r3, m3 _ (by omega) (by omega)]
    simp only [t2, pushedMem, t1]
    rw [if_pos (by omega)]; congr 2; omega
  obtain ⟨g, hg, hin, -⟩ := run_pops rs t0.gpr t3 [Ins.ldGs USP, Ins.swapgs] hm
  have usp : t3.mem (t3.gs + USP) = s.rsp := by
    rw [g3, sl3 USP (by simp)]
    simp only [t2, pushedMem, t1, upd]
    rw [if_neg (by omega)]; simp
  have c3' : t3.cs = KCS := by rw [c3]; rfl
  have eK : t3.rsp + rs.length = K := by rw [r3]; show K - rs.length + rs.length = K; omega
  let t4 : St := { t3 with gpr := g, rsp := s.rsp, gs := t3.kgs, kgs := t3.gs }
  have hrun : (sysStub rs f).run t0 = term .sysretq t4 := by
    have c0 : cpl t0 = 0 := by simp [t0, cpl, syscallEv, KCS]
    have e1 : ∀ rest, run (Ins.swapgs :: Ins.stGs USP :: Ins.ldGs KSP :: rest) t0 = run rest t1 := by
      intro rest
      simp only [run, step, c0, if_true, Option.bind_some]
      have : (upd t0.mem (t0.kgs + USP) t0.rsp) (t0.kgs + KSP) = K := by
        simp [upd, USP, KSP]; rfl
      rw [this]; rfl
    simp only [NR.run, sysStub, List.cons_append, List.nil_append]
    rw [e1, run_pushes rs _ _ (by simpa using hK)]
    simp only [run, step]
    rw [show ({ t1 with rsp := t1.rsp - rs.length, mem := pushedMem t1 rs } : St) = t2 from rfl, h3]
    simp only [Option.bind_some, hg, run, step]
    simp [t4, cpl, c3', KCS, usp]
  have rcx : g RCX = s.rip := by rw [hin RCX hrcx]; simp [t0, syscallEv, upd, RCX, R11]
  have r11 : g R11 = s.rflags := by rw [hin R11 hr11]; simp [t0, syscallEv, upd, RCX, R11]
  have hc4 : cpl t4 = 0 := by simp [t4, cpl, c3', KCS]
  refine ⟨{ t4 with rip := s.rip, rflags := sysretFlags s.rflags, cs := UCS, ss := USS },
    hrun.trans (by simp [term, hc4, t4, rcx, r11, hc]), hin, rcx, rfl, rfl, rfl, rfl, by simp [cpl, UCS], ?_, ?_⟩
  · show t3.kgs = s.gs; rw [k3]
  · show t3.gs = s.kgs; rw [g3]

/-! ## Necessity of the contract clauses (counterexamples) -/

/-- `SYSRET` with a non-canonical RCX faults while still at CPL 0 (SDM: #GP(0)
taken in ring 0, with user RSP already loaded). -/
theorem sysret_noncanonical (t : St) (h : ¬ canonical (t.gpr RCX)) : term .sysretq t = none := by
  simp [term, h]

/-- A concrete user state. -/
def u0 : St :=
  { gpr := fun _ => 0, rsp := 0x7000, rip := 0x400000, rflags := 0x202, cs := UCS, ss := USS,
    gs := 0x11, kgs := 1000, mem := fun a => if a = 1000 + KSP then 500 else 0, rsp0 := 600,
    lstar := 0xffff800000001000, fmask := 0x200 }

/-- A body that overwrites the saved RCX slot with a non-canonical value
(`ptrace` `SETREGS` on a syscall frame). It breaks only the frame clause. -/
def badBody : St → Option St := fun t => some { t with mem := upd t.mem (t.rsp + 1) (2 ^ 63) }

/-- **The frame clause is necessary.** With `badBody`, the stub reaches
`sysretq` at CPL 0 with the user RSP loaded, and `sysretq` faults. -/
theorem sysret_frame_needed :
    ∃ t, run (sysStub [RCX, R11] badBody).code (syscallEv u0) = some t ∧ cpl t = 0 ∧
      t.rsp = u0.rsp ∧ (sysStub [RCX, R11] badBody).run (syscallEv u0) = none := by
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  simp [NR.run, sysStub, run, step, pushes, pops, term, badBody, syscallEv, u0, upd, cpl, KCS,
    canonical, RCX, R11, USP, KSP]

/-- Stub variant with the exit `swapgs` dropped. -/
def irqNoSwap (rs : List Nat) (f : St → Option St) : NR :=
  ⟨Ins.swapgs :: (pushes rs ++ (Ins.body f :: pops rs)), .iretq⟩

/-- **Missing `swapgs` leaks the kernel GS base.** The identity body, the
concrete user state: the stub returns to CPL 3 with `gs` = the kernel's
per-CPU base instead of the user's. -/
theorem missing_swapgs_leaks :
    ∃ fin, (irqNoSwap [] some).run (deliver 0 id u0) = some fin ∧ cpl fin = 3 ∧
      fin.gs = u0.kgs ∧ fin.gs ≠ u0.gs := by
  refine ⟨_, rfl, rfl, rfl, by decide⟩

/-- The SysV return contract for a `call`ed procedure: same CPL, return to the
address on the stack, return address popped, callee-saved registers kept. -/
def SysVPost (s fin : St) : Prop :=
  cpl fin = cpl s ∧ fin.rip = s.mem s.rsp ∧ fin.rsp = s.rsp + 1 ∧
    ∀ q ∈ [3, 5, 12, 13, 14, 15], fin.gpr q = s.gpr q

/-- **Not SysV.** Any exit from CPL 0 to CPL 3 violates the SysV return
contract, whatever the procedure. -/
theorem iret_exit_not_sysv (s fin : St) (h0 : cpl s = 0) (h3 : cpl fin = 3) : ¬ SysVPost s fin :=
  fun h => by rw [h.1, h0] at h3; exact absurd h3 (by decide)

/-- The interrupt stub instantiated with every GPR (RSP is its own field). -/
def allGpr : List Nat := [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem irq_roundtrip_all (f : St → Option St) (handler : Nat) (gf : Nat → Nat)
    (hf : KBody 20 [] f) (ht : Total f) (s : St) (hu : cpl s = 3) (hc : canonical s.rip)
    (hk : 20 ≤ s.rsp0) :
    ∃ fin, (irqStub allGpr f).run (deliver handler gf s) = some fin ∧
      (∀ q, q < 16 → q ≠ 4 → fin.gpr q = s.gpr q) ∧ fin.rsp = s.rsp ∧ fin.rip = s.rip ∧
      fin.rflags = s.rflags ∧ cpl fin = 3 ∧ fin.gs = s.gs := by
  obtain ⟨fin, h, hg, hr, hi, hfl, -, -, hcpl, hgs, -⟩ :=
    irq_roundtrip allGpr f handler gf hf ht s hu hc hk
  refine ⟨fin, h, fun q hq h4 => hg q ?_, hr, hi, hfl, hcpl, hgs⟩
  simp only [allGpr, List.mem_cons, List.not_mem_nil]; omega

end FormLang.Experiments.X86Trap
