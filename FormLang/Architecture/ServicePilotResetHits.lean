import FormLang.Architecture.ServicePilotDeliveredAD
import FormLang.Architecture.ServicePilotTerminal

/-! Normal end_service retirement from live A tables, without initial TLB hits.

`prime` places supervisor write-translation misses immediately before the
terminal guards. These are `fillAD` operations, not payload stores or a claim
that the pilot executes prefetch instructions. Each walk uses the preceding
walk's memory and TLB. The PSC is unchanged by `fillAD` and need only be
sound (in particular it may be cold). No eviction, invalidation or external
interference intervenes before the corresponding accesses. The successful
fetch, projected identity accesses and RET assumptions of `ServicePilotTerminal`
and `ServicePilotReturn` remain in force.
-/
namespace FormLang.Architecture.ServicePilotResetHits
open Backend.X64 Backend.X64.Scrub BootCacheLive
open Backend.X64.Dispatch.Low (Hit)
open ServicePilotFetchResidue (fillAD fillAD_live fillAD_same fillAD_keep)
open ServicePilotDeliveredAD (OffTables fillAD_off fillAD_psc)
open ServicePilotReset (suspended Ready enter)
open ServicePilotReturn (finish Post)
open ServicePilotTerminal (branch allowed)
open X86 (MSt pcid vpn)

section Walk
open X86 X86.Ni

/-- A/D writes can affect the memory result of a walk, but not its leaf. -/
private theorem same_leaf (va : Nat) : ∀ l b w u x m n, SameMem m n →
    (walkL va l b w u x m).1 = (walkL va l b w u x n).1
  | 0, b, w, u, x, m, n, h => by
    have e := h (b + idx va 0)
    rw [walkL, walkL]
    simp only [same_present e, same_nb e, same_w e, same_u e, same_g e, same_xd e, same_pk e]
    split <;> rfl
  | l+1, b, w, u, x, m, n, h => by
    have e := h (b + idx va (l+1))
    rw [walkL, walkL]
    simp only [same_present e, same_ps e, same_nb e, same_w e, same_u e, same_g e, same_xd e,
      same_pk e]
    split
    · split
      · next large =>
        have frame : m (b + idx va (l+1)) % 2^52 / 2^(12 + 9*(l+1)) =
            n (b + idx va (l+1)) % 2^52 / 2^(12 + 9*(l+1)) := by
          rcases large.1 with hl | hl
          · rw [hl] at e ⊢; exact same_big e 16384
          · rw [hl] at e ⊢; exact same_big e 8388608
        rw [frame]
      · apply same_leaf va l
        intro a
        unfold upd; split
        · exact (same_setA _).trans (e.trans (same_setA _).symm)
        · exact h a
    · rfl

/-- A cached prefix may skip accessed-bit updates, so compare only leaves. -/
private theorem resume_leaf (m : Nat → Nat) (va k : Nat) (p : Nat × Bool × Bool × Bool) :
    ∀ l b w u x, pre m va k l b w u x = some p →
      (walkL va l b w u x m).1 = (walkL va k p.1 p.2.1 p.2.2.1 p.2.2.2 m).1 := by
  intro l
  induction l with
  | zero =>
    intro b w u x h
    rw [pre] at h
    split at h
    · subst k; cases h; rfl
    · cases h
  | succ l ih =>
    intro b w u x h
    rw [pre] at h
    split at h
    · subst k; cases h; rfl
    · dsimp only at h
      split at h
      · next cond =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at cond
        have np : ¬ ((l+1 = 1 ∨ l+1 = 2) ∧ psBit (m (b + idx va (l+1))) = true) := by
          rintro ⟨hl,hp⟩
          simp [hp] at cond; omega
        rw [ServicePilotSupContext.walkL_next _ _ _ _ _ _ _ cond.1 np]
        exact (same_leaf va l _ _ _ _ _ _ (sameMem_upd _ _ _ (same_setA _))).trans
          (ih _ _ _ _ h)
      · cases h

/-- Applicable even after earlier supervisor accesses populated the PSC. -/
theorem walkFrom_leaf {s : MSt} (psc : PscSound s) (va : Nat) :
    (walkFrom s va).1 = (walk s.mem (root s) va).1 := by
  unfold walkFrom walk X86.start
  split
  · next h => exact (resume_leaf _ _ _ _ _ _ _ _ _ (psc va 0 _ (by decide) h)).symm
  · split
    · next h => exact (resume_leaf _ _ _ _ _ _ _ _ _ (psc va 1 _ (by decide) h)).symm
    · split
      · next h => exact (resume_leaf _ _ _ _ _ _ _ _ _ (psc va 2 _ (by decide) h)).symm
      · rfl

/-- Use a cold walk only to identify the leaf. The state here retains the
actual walk's A/D writes, including when the PSC is already populated. -/
theorem fill_hit {b : ByteArray} {t : Sys.KBootPages.Tenant} {m : MSt} (live : Live b t m)
    (psc : PscSound m) (cpl : m.cpl = 0) {a : Nat} (low : a < 2^21) (w : Bool) :
    Hit (fillAD m a true) a w := by
  let cold := { m with psc := fun _ _ _ => none }
  have lc : Live b t cold := ⟨live.certified, live.tables, live.activeRoot⟩
  obtain ⟨addr, hw⟩ := ServicePilotSupContext.low_walk lc (fun _ _ => rfl) low
  have hw' : (walkFrom m a).1 = some (ServicePilotSupContext.lowLeaf a addr) := by
    rw [walkFrom_leaf psc]; exact hw
  have sup : m.cpl ≠ 3 := by omega
  obtain ⟨wb,ub,db,pk,fr⟩ := ServicePilotSupContext.enc_low a addr low
  refine ⟨by unfold KBASE; omega, X86.enc (ServicePilotSupContext.lowLeaf a addr) true,
    ?_, by simp [db], ?_, fr⟩
  · rw [show (fillAD m a true).tlb = _ from ServicePilotSupContext.fill_tlb hw' sup,
      show pcid (fillAD m a true) = pcid m from rfl]
    simp [look]
  · rw [wb,ub,pk]; simp [X86.allowed, show (fillAD m a true).cpl = 0 from cpl]

end Walk

/-- Two arena pages and the pages of the stack interval from the last save
to the caller's return word. The interval is shorter than one page but can
straddle a page boundary. -/
def pages (x : XSt) : List Nat :=
  [vpn 0x107000, vpn 0x108000, vpn (suspended x-64), vpn (suspended x+48)].eraseDups

def fills (x : XSt) (ps : List Nat) : XSt :=
  ps.foldl (fun y p => {y with m := fillAD y.m (p*4096) true}) x

def prime (x : XSt) := fills x (pages x)

variable {b : ByteArray} {x y z : XSt}

structure Preserved (b : ByteArray) (x y : XSt) : Prop where
  live : Live b .a y.m
  psc : PscSound y.m
  cpl : y.m.cpl = x.m.cpl
  regs : y.r = x.r
  df : y.df = x.df
  same : SameMem y.m.mem x.m.mem
  off : ∀ a, OffTables a → y.m.mem a = x.m.mem a

theorem fills_preserved (live : Live b .a x.m) (psc : PscSound x.m) (ps : List Nat) :
    Preserved b x (fills x ps) := by
  induction ps generalizing x with
  | nil => exact ⟨live,psc,rfl,rfl,rfl,SameMem.refl _,fun _ _ => rfl⟩
  | cons p ps ih =>
    have r := ih (x := {x with m := fillAD x.m (p*4096) true})
      (fillAD_live live _ _) (fillAD_psc psc _ _)
    exact ⟨r.live,r.psc,r.cpl,r.regs,r.df,r.same.trans (fillAD_same _ _ _),
      fun a off => (r.off a off).trans (fillAD_off live psc _ _ off)⟩

theorem preserved (live : Live b .a x.m) (psc : PscSound x.m) : Preserved b x (prime x) :=
  fills_preserved live psc (pages x)

private theorem fills_hit (live : Live b .a x.m) (psc : PscSound x.m) (cpl : x.m.cpl = 0)
    (ps : List Nat) {a : Nat} (low : a < 2^21) (w : Bool)
    (h : vpn a ∈ ps ∨ Hit x.m a w) : Hit (fills x ps).m a w := by
  induction ps generalizing x with
  | nil => exact h.resolve_left (by simp)
  | cons p ps ih =>
    apply ih (x := {x with m := fillAD x.m (p*4096) true})
      (fillAD_live live _ _) (fillAD_psc psc _ _) cpl
    have page : vpn (p*4096) = p := by simp [vpn]
    by_cases eq : vpn a = p
    · have lo : p*4096 < 2^21 := by unfold vpn at eq; omega
      exact .inr (BootInterrupt.same_page (fill_hit live psc cpl lo w)
        (by unfold X86.KBASE; omega) (eq.trans page.symm))
    · rcases h with h | h
      · exact .inl ((List.mem_cons.mp h).resolve_left eq)
      · exact .inr (fillAD_keep h (by rw [page]; exact eq))

theorem Preserved.data (h : Preserved b x y) (a : Nat) (lo : 0x107000 ≤ a)
    (hi : a < 0x10d000) : y.m.mem a = x.m.mem a := by
  apply h.off
  intro t; cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega

/-- Includes the saved pointer, the entire supervisor stack and both devices. -/
theorem Preserved.stack (h : Preserved b x y) (a : Nat) (lo : 0x117000 ≤ a) :
    y.m.mem a = x.m.mem a := by
  apply h.off
  intro t; cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega

theorem Preserved.suspended_eq (h : Preserved b x y) : suspended y = suspended x :=
  h.stack _ (by decide)

theorem Preserved.result (h : Preserved b x y) :
    y.m.mem (0x10cf50+112) = x.m.mem (0x10cf50+112) ∧
    y.m.mem (0x10cf50+88) = x.m.mem (0x10cf50+88) :=
  ⟨h.data _ (by decide) (by decide), h.data _ (by decide) (by decide)⟩

/-- All device words and little-endian bytes, including the staging arena. -/
theorem Preserved.device (h : Preserved b x y) {base : Nat} (d : ServicePilotFrame.DeviceAt base)
    (i : Fin 2656) : y.m.mem (base+i.val) = x.m.mem (base+i.val) ∧
      Low.byte y (base+i.val) = Low.byte x (base+i.val) := by
  have := d.lower
  refine ⟨h.stack _ (by omega), ?_⟩
  unfold Low.byte; rw [h.stack _ (by unfold cell; omega)]

theorem Preserved.allowed_iff (h : Preserved b x y) (sp : x.r RSP = 0x10cf48) :
    allowed y ↔ allowed x := by
  simp only [allowed, h.regs, sp, h.stack 0x117000 (by decide),
    h.data (0x10cf48+128) (by decide) (by decide), h.data 0x107000 (by decide) (by decide),
    h.data 0x108ff8 (by decide) (by decide), h.data 0x109028 (by decide) (by decide)]

theorem Preserved.post (h : Preserved b x y) (room : 0x117020 + 64 ≤ suspended x)
    (p : Post y z) : Post x z := by
  refine ⟨p.sp.trans (congrArg (· + 56) h.suspended_eq), ?_,
    ⟨p.result.1.trans h.result.1,p.result.2.trans h.result.2⟩,p.arena,p.frame,p.dead⟩
  intro k hk
  rw [p.regs k hk, h.suspended_eq, h.stack _ (by omega)]

/-- All reset writes, the CALL and save area (both permissions), and the six
native POP reads come from the fills. No one-page stack premise is needed. -/
theorem ready (live : Live b .a x.m) (psc : PscSound x.m) (cpl : x.m.cpl = 0)
    (sp : x.r RSP = 0x10cf48) (room : 0x117020 + 64 ≤ suspended x)
    (limit : suspended x + 56 ≤ 0x11b020) (align : suspended x % 16 = 8) :
    Ready (prime x) ∧ ∀ k, k < 6 → Hit (prime x).m (suspended (prime x)+8*k) false := by
  have h := preserved live psc
  have stack (a : Nat) (lo : suspended x-64 ≤ a) (hi : a ≤ suspended x+48) (w : Bool) :
      Hit (prime x).m a w := by
    refine fills_hit live psc cpl (pages x) (by omega) w (.inl ?_)
    simp only [pages, List.mem_eraseDups, List.mem_cons, List.not_mem_nil, or_false, vpn]
    omega
  refine ⟨⟨by rw [h.regs,sp], by rw [h.suspended_eq]; exact room,
    by rw [h.suspended_eq]; exact limit, by rw [h.suspended_eq]; exact align, ?_, ?_⟩, ?_⟩
  · intro i hi
    refine fills_hit live psc cpl (pages x) (by omega) true (.inl ?_)
    simp only [pages, List.mem_eraseDups, List.mem_cons, List.not_mem_nil, or_false, vpn]
    omega
  · rw [h.suspended_eq]
    exact fun a lo hi => stack a lo (by omega)
  · rw [h.suspended_eq]
    exact fun k hk => stack _ (by omega) (by omega) false

open ServicePilotReturn (order prepared leave cleanup)

/-- Recover the reset's frame property for the very same execution that
`terminal` returned. Cleanup is below the suspended caller and the POPs only
read its stack. -/
private theorem caller_mem (ok : ServicePilotReset.check b) (h : Ready x)
    (hits : ∀ k, k < 6 → Hit x.m (suspended x+8*k) false)
    (run : XSteps reset 0 (enter x) 28 y 11283) {target : Nat}
    (done : finish b y = some (target,z)) :
    ∀ a, suspended x ≤ a → z.m.mem a = x.m.mem a := by
  obtain ⟨_,u,run',ret,sp,_,_,_,_,caller,r⟩ := ServicePilotReset.execute ok h
  obtain ⟨rfl,_⟩ := ret_det ret run run'
  obtain ⟨_,_,_,_,st,_⟩ := ServicePilotReset.enter_stack h
  have room := h.room
  have ptr : (prepared y).r RSP = suspended x := by change y.r RSP+16 = _; omega
  have pop (k : Nat) (hk : k < order.length) :
      Hit (prepared y).m ((prepared y).r RSP+8*k) false := by
    rw [ptr]; exact (st.trans r.stable).hit (hits k hk)
  obtain ⟨_,_,_,mem,_⟩ := Dispatch.Low.pops order (prepared y) (by decide) (by decide) pop
  have eq : (leave (execL (order.map .pop) (prepared y))).2 = z := by
    unfold finish at done
    split at done
    · exact congrArg Prod.snd (Option.some.inj done)
    · cases done
  have leave_mem (v : XSt) : (leave v).2.m.mem = v.m.mem := rfl
  have zm : z.m.mem = cleanup y.m.mem :=
    (congrArg (fun v : XSt => v.m.mem) eq.symm).trans ((leave_mem _).trans mem)
  intro a ha
  rw [zm,cleanup,ite_eq_right (by omega),ite_eq_right (by omega),caller a ha]

/-- Only the run's start state is primed. The return address, restored
registers, results, and words from the caller upwards (including all device
storage) refer to the original, unprimed memory. -/
def Returned (b : ByteArray) (x : XSt) : Prop :=
  branch b (prime x) = some 0x10057b ∧
    ∃ y z, XSteps reset 0 (enter (prime x)) 28 y 11283 ∧ fetchX reset 28 = some .ret ∧
      finish b y = some (x.m.mem (suspended x+48),z) ∧ Post x z ∧
      ∀ a, suspended x ≤ a → z.m.mem a = x.m.mem a

theorem terminal (ok : ServicePilotTerminal.check b) (resetOK : ServicePilotReset.check b)
    (returnOK : ServicePilotReturn.check b) (live : Live b .a x.m) (psc : PscSound x.m)
    (cpl : x.m.cpl = 0) (sp : x.r RSP = 0x10cf48) (room : 0x117020 + 64 ≤ suspended x)
    (limit : suspended x + 56 ≤ 0x11b020) (align : suspended x % 16 = 8)
    (pass : allowed x) (forward : x.df = false) : Returned b x := by
  have h := preserved live psc
  obtain ⟨r,hits⟩ := ready live psc cpl sp room limit align
  have allow := (h.allowed_iff sp).mpr pass
  obtain ⟨_,dest,y,z,run,ret,done,post⟩ :=
    (ServicePilotTerminal.terminal ok resetOK returnOK r (h.df.trans forward) hits).resolve_left
      (fun bad => bad.1 allow)
  have caller := caller_mem resetOK r hits run done
  rw [h.suspended_eq] at caller done
  rw [h.stack _ (by omega)] at done
  exact ⟨dest,y,z,run,ret,done,h.post room post,
    fun a ha => (caller a ha).trans (h.stack _ (by omega))⟩

open ServicePilotWitnessElf (pilot pilotView)

/-- Compare the view's list directly, without repeated array indexing. -/
private theorem checked_slice (a e : Nat) (bytes : ByteArray)
    (h : Backend.X64ShippedAccept.sliceG pilotView.tree.get? a (e-a) == bytes.data.toList) :
    (pilot.extract a e == bytes) = true := by
  rw [pilotView.extract, beq_iff_eq.mp h]
  simp

theorem pilot_checks : ServicePilotTerminal.check pilot ∧ ServicePilotReset.check pilot ∧
    ServicePilotReturn.check pilot := by
  simp only [ServicePilotTerminal.check, ServicePilotReset.check, ServicePilotReturn.check,
    Bool.and_eq_true]
  refine ⟨checked_slice _ _ _ ?_, ⟨checked_slice _ _ _ ?_, checked_slice _ _ _ ?_⟩,
    checked_slice _ _ _ ?_⟩
  all_goals decide +kernel

/-- The shipped pilot, with an initially empty active PSC and arbitrary TLB. -/
theorem pilot_terminal (live : Live pilot .a x.m)
    (cold : ∀ k key, x.m.psc (pcid x.m) k key = none) (cpl : x.m.cpl = 0)
    (sp : x.r RSP = 0x10cf48) (room : 0x117020 + 64 ≤ suspended x)
    (limit : suspended x + 56 ≤ 0x11b020) (align : suspended x % 16 = 8)
    (pass : allowed x) (forward : x.df = false) : Returned pilot x :=
  terminal pilot_checks.1 pilot_checks.2.1 pilot_checks.2.2 live (pscSound_cold cold)
    cpl sp room limit align pass forward

end FormLang.Architecture.ServicePilotResetHits
