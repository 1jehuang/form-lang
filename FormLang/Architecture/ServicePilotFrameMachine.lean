import FormLang.Architecture.ServicePilotIretReady

/-! Tenant A's pre-CALL machine. The checked supervisor path and the guest
use the same cold machine memory: word-indexed on table pages only. POPs
read the byte-addressed frame, and the IRET stack word supplies RSP. This
uses the local IRET model of `ServicePilotIretLink`, not a hardware IRET
or a proof of the loader or the fixture's bulk writes. -/
namespace FormLang.Architecture.ServicePilotFrameMachine
open Backend.X64 X86 ServicePilotFrame
open BootCacheWalk (Ready)
open BootInterrupt (regs frame)
open BootPair (token)
open ServicePilotGprRestore (popAt popped restorePath ready_withReg)
open ServicePilotIretLink (loaded supervisorPath)
open ServicePilotIretReady (view view_off)
open ServicePilotKeptMasked (Masked)

/-- No register is preloaded with a root. The checked path reads the job record. -/
def supervisor (raw : Nat → Nat) : MSt where
  reg := fun _ => 0
  mem := view raw
  cr3 := 0
  tlb := fun _ _ => none
  btb := fun _ => none
  specCtrl := 0

private def entered (b : ByteArray) (raw : Nat → Nat) : MSt :=
  ServicePilotReadyDerive.entered (loaded b (supervisor raw)) 1

/-- Resume the sixteen architectural registers and DF, retaining the control
state of the CR3 step. There are no live registers beyond those sixteen. -/
def user (b : ByteArray) (x : XSt) (q : Request) (u : Sys.X86Trap.St) : XSt :=
  let z := Guest.Shim.resume (build x q) u
  { z with m := { entered b (build x q).m.mem with reg := fun r => if r < 16 then z.r r else 0 } }

structure Prepared (b : ByteArray) (x : XSt) (q : Request) (u : Sys.X86Trap.St) : Prop where
  ready : Ready b .a (user b x q u).m
  ht : (user b x q u).m.tlb = fun _ _ => none
  hp : (user b x q u).m.psc = fun _ _ _ => none
  hk : (user b x q u).m.pkru = 0
  sp : (user b x q u).r RSP = 0x205000
  fit : ∀ r, (user b x q u).r r < W
  arg : (user b x q u).r 7 = q.tag
  ptr : (user b x q u).r 6 = Placement.dataVA .a / 8
  len : (user b x q u).r 2 = q.count
  gas : (user b x q u).r 1 = q.count
  df : (user b x q u).df = false
  payload : ∀ j, j < q.count →
    (user b x q u).m.mem (0x107000 + 8*j) = x.m.mem (8*q.source + 8*j)
  root : (user b x q u).m.mem (token false + 8) = (user b x q u).m.cr3
  peer : (user b x q u).m.mem (token false + 16) = x.m.mem (token false + 16)
  controller : ∀ a, 0x117000 ≤ a → (user b x q u).m.mem a = x.m.mem a

private theorem tables {b : ByteArray} {raw : Nat → Nat}
    (bytes : ServicePilotTableBridge.ByteTables b raw) : BootCacheLive.Tables b (view raw) := by
  intro t l hl i hi
  have m : Masked ((Sys.KBootPages.root t + l) * 4096 + i) := by
    unfold Masked; cases t <;> simp only [Sys.KBootPages.root] <;> omega
  rw [view, ite_eq_left m, BootCacheWalk.tableWordView_interprets raw t l hl i hi]
  exact bytes t l hl i hi

private theorem cold (b : ByteArray) (raw : Nat → Nat) :
    (entered b raw).tlb = (fun _ _ => none) ∧ (entered b raw).psc = fun _ _ _ => none := by
  have ti (p : Nat) : invPcid (fun _ _ => none) p = fun _ _ => none := by
    funext i j; simp [invPcid]
  have pi (p : Nat) : pscInv (fun _ _ _ => none) p = fun _ _ _ => none := by
    funext i j k; simp [pscInv]
  simp only [entered, ServicePilotReadyDerive.entered, loaded, supervisor, step, ti, pi, ite_self,
    and_self]

private theorem pop_off (raw : Nat → Nat) (sp r : Nat) (rs : List Nat) (k : Nat)
    (f : Nat → Nat) (off : r ∉ rs) : popAt raw sp rs k f r = f r := by
  induction rs generalizing k f with
  | nil => rfl
  | cons a rs ih =>
    simp only [List.mem_cons, not_or] at off
    rw [popAt, ih _ _ off.2, upd, ite_eq_right off.1]

private theorem reg_mem (r : Nat) (lo : r < 16) (ne : r ≠ RSP) : r ∈ regs :=
  (by decide : ∀ i : Fin 16, i.val ≠ RSP → i.val ∈ regs) ⟨r, lo⟩ ne

variable {b : ByteArray} {x : XSt} {q : Request} {u : Sys.X86Trap.St}

/-- The live record is exact. The tables retain hardware A/D bits instead
of having to be identical to the file every time the supervisor returns. -/
structure Source (b : ByteArray) (x : XSt) : Prop where
  entries : ServicePilotTableBridge.ByteTables b x.m.mem
  root : x.m.mem (token false + 8) = Sys.KBootPages.jobCR3 b .a

theorem Source.loaded (l : ServicePilotOnly.Loaded b x) : Source b x :=
  ⟨ServicePilotOnly.byteTables l, l.2.trans (ServicePilotIretLink.record_root b)⟩

theorem Source.transport {y : XSt} (l : Source b x)
    (keep : ∀ a, ServicePilotTableRun.Cell a → y.m.mem a = x.m.mem a)
    (root : y.m.mem (token false+8) = x.m.mem (token false+8)) : Source b y :=
  ⟨ServicePilotTableRun.transport l.entries keep, root.trans l.root⟩

theorem Source.frame_record (l : Source b x) (q : Request) (small : q.count ≤ 256) :
    (build x q).m.mem (token false+8) = Sys.KBootPages.jobCR3 b .a :=
  (ServicePilotRecordLink.build_record x q small false).trans l.root

private theorem registers (b : ByteArray) (x : XSt) (h : Initial q u) :
    let raw := (build x q).m.mem
    (user b x q u).m.reg =
      upd (popAt raw (frame false) regs.reverse 0 (entered b raw).reg) RSP (8*u.rsp) := by
  dsimp only
  funext r
  by_cases sp : r = RSP
  · subst r; rfl
  rw [upd, ite_eq_right sp]
  by_cases lo : r < 16
  · have hr := reg_mem r lo sp
    rw [popped x q _ r hr, ← h.gpr r hr]
    simp only [user, Guest.Shim.resume, XSt.r, lo, sp, ite_true, ite_false]
  · have off : r ∉ regs.reverse := by
      rw [List.mem_reverse]
      exact fun hr => lo ((by decide : ∀ i ∈ regs, i < 16) r hr)
    rw [pop_off _ _ _ _ _ _ off]
    simp only [user, lo, ite_false, entered, ServicePilotReadyDerive.entered, step, loaded,
      upd, show r ≠ 1 by omega, show r ≠ 0 by omega, supervisor]

/-- The decoded MOV CR3 and IRET, plus the POPs, reach precisely the guest
machine once RSP is taken from the IRET result rather than the POP register file. -/
theorem path_live (ok : ServicePilotOnly.check b) (l : Source b x)
    (small : q.count ≤ 256) (h : Initial q u) :
    let raw := (build x q).m.mem
    ∃ s, restorePath b raw (supervisor raw) = some (s, ⟨u.rip, u.cs, u.rflags, 8*u.rsp, u.ss⟩) ∧
      Ready b .a s ∧ s.cr3 = Sys.KBootPages.jobCR3 b .a ∧
      (user b x q u).m = {s with reg := upd s.reg RSP (8*u.rsp)} := by
  intro raw
  let k := supervisor raw
  have record := l.frame_record q small
  have slot := fun i (_ : 17 ≤ i) (hi : i < 22) => slots x q i hi
  have cs : word q 18 % 4 = 3 := by simp [word]
  have run : supervisorPath b raw k = some (entered b raw, ⟨u.rip, u.cs, u.rflags, 8*u.rsp, u.ss⟩) := by
    rw [h.ip, h.cs, h.flags, h.stack, h.ss]
    exact ServicePilotOnly.path_raw ok raw k (word q) record slot cs
  obtain ⟨s, v, eq, rd, cr, _⟩ := ServicePilotOnly.path_ready ok raw k (word q) record slot cs
    (tables (ServicePilotRecordLink.build_tables x q small l.entries)) (fun _ _ hit => nomatch hit)
  rw [run] at eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq.symm)
  let f := popAt raw (frame false) regs.reverse 0 (entered b raw).reg
  refine ⟨{entered b raw with reg := f}, ?_, ready_withReg rd f, cr, ?_⟩
  · rw [restorePath, run]; rfl
  · exact congrArg (fun g => {entered b raw with reg := g}) (registers b x h)

theorem path (ok : ServicePilotOnly.check b) (l : ServicePilotOnly.Loaded b x)
    (small : q.count ≤ 256) (h : Initial q u) :
    let raw := (build x q).m.mem
    ∃ s, restorePath b raw (supervisor raw) = some (s, ⟨u.rip, u.cs, u.rflags, 8*u.rsp, u.ss⟩) ∧
      Ready b .a s ∧ s.cr3 = Sys.KBootPages.jobCR3 b .a ∧
      (user b x q u).m = {s with reg := upd s.reg RSP (8*u.rsp)} :=
  path_live ok (.loaded l) small h

private theorem fits (b : ByteArray) (x : XSt) (small : q.count ≤ 256) (tag : q.tag ≤ 255)
    (h : Initial q u) (r : Nat) : (user b x q u).r r < W := by
  by_cases lo : r < 16
  · by_cases sp : r = RSP
    · subst r; change 8*u.rsp < W; rw [h.stack]; decide
    simp only [user, Guest.Shim.resume, XSt.r, lo, sp, ite_true, ite_false,
      h.gpr r (reg_mem r lo sp), arg, show Placement.dataVA .a = 0x201000 by decide]
    (repeat' split) <;> omega
  · simp [user, XSt.r, lo]

/-- The prepared pre-CALL machine needs no separate readiness or cache premise. -/
theorem prepare_live (ok : ServicePilotOnly.check b) (l : Source b x)
    (small : q.count ≤ 256) (tag : q.tag ≤ 255) (h : Initial q u) : Prepared b x q u := by
  obtain ⟨s, _, rd, cr, eq⟩ := path_live ok l small h
  obtain ⟨ht, hp⟩ := cold b (build x q).m.mem
  obtain ⟨arg, addr, len, gas, sp, df, data⟩ := h.project x small
  have ptr : (Guest.Shim.resume (build x q) u).r 6 = Placement.dataVA .a / 8 := by
    rw [← addr, Nat.mul_div_cancel_left _ (by decide)]
  have off (a : Nat) (n : ¬ Masked a) : (user b x q u).m.mem a = (build x q).m.mem a := view_off n
  refine ⟨?_, ht, hp, rfl, sp, fits b x small tag h, arg, ptr, len, gas, df,
    ?_, ?_, ?_, ?_⟩
  · rw [eq]; exact ready_withReg rd _
  · intro j hj
    rw [off (0x107000 + 8*j) (by unfold Masked; omega)]
    exact data j (by rw [len]; exact hj)
  · rw [off (token false + 8) (by decide), l.frame_record q small, eq]
    exact cr.symm
  · rw [off (token false + 16) (by decide)]
    exact ServicePilotRecordLink.build_frame x q small (token false + 16) (by decide)
  · intro a lo
    rw [off a (by unfold Masked; omega)]
    exact ServicePilotFrame.controller x q small a lo

theorem prepare (ok : ServicePilotOnly.check b) (l : ServicePilotOnly.Loaded b x)
    (small : q.count ≤ 256) (tag : q.tag ≤ 255) (h : Initial q u) : Prepared b x q u :=
  prepare_live ok (.loaded l) small tag h

#print axioms path_live
#print axioms prepare_live
#print axioms path
#print axioms prepare

end FormLang.Architecture.ServicePilotFrameMachine
