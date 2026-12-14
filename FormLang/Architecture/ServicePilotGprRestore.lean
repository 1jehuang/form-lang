import FormLang.Architecture.ServicePilotReadyClose

/-! The GPR restore of `PairedImage.restoreBytes` put into `MSt.reg`.

`ServicePilotIretLink.supervisorPath` advances RSP over the 15 POPs of
`restoreBytes` without loading registers, so the `Ready` state of
`ServicePilotReadyClose.ready` keeps the supervisor registers. Here:

* `popAt raw sp l k f`: the `MSt`-level effect of POPs into the registers `l`
  in program order, the `k`-th reading the word at byte address `sp + 8*k` of
  the raw pilot memory. `restorePath` applies it with `l = regs.reverse`
  (`POP r15 ... POP rax`, the bytes checked by `ServicePilotIretLink.sites`)
  from `frame false`, the RSP that `supervisorPath` computes before the POPs
  (`token false + 0x4000 - 0xb0`).
* `ready`: the restored state is `Ready b .a`, has CR3 `jobCR3 b .a`, CPL 3,
  the supervisor's memory, and every popped register equals
  `ServicePilotFrame.arg q` (RDI tag, RSI payload word pointer, RDX/RCX count,
  the other eleven zero).
* `refines`: these `MSt.reg` values agree with the `St.gpr` produced by
  `ServicePilotFrame.restore`, i.e. the byte-identical restore slice run on
  the same frame.
* `ready_load_word/byte`: the `ServicePilotTableRun` loads over this state.

Model boundary: POPs read the raw physical frame (identity placement as
`BootRestore.view`), not through `xlate` after the CR3 load. The two
supervisor stores of the path (`0x101128`, `0x1010c4`) lie outside the frame.
`MSt.reg 4` (RSP) is not modeled as the user stack, which is in `User`. -/
namespace FormLang.Architecture.ServicePilotGprRestore
open Backend.X64 Guest BootPair ServiceRun ServiceCertificate ServiceHandoff ServiceReuse
open X86 Sys.KBootPages BootCacheLive BootCacheWalk ServicePilotTlb ServicePilotFrame
  ServicePilotIretLink ServicePilotTlbReuse ServicePilotTableBridge
open BootInterrupt (regs frame)

/-- Sequential POPs into `l`, the `k`-th reading `raw (sp + 8*k)`. -/
def popAt (raw : Nat → Nat) (sp : Nat) : List Nat → Nat → (Nat → Nat) → Nat → Nat
  | [], _, f => f
  | r :: rs, k, f => popAt raw sp rs (k+1) (upd f r (raw (sp + 8*k)))

/-- The same POPs over slot values `w`. -/
def popW (w : Nat → Nat) : List Nat → Nat → (Nat → Nat) → Nat → Nat
  | [], _, f => f
  | r :: rs, k, f => popW w rs (k+1) (upd f r (w k))

theorem popAt_eq (raw : Nat → Nat) (sp : Nat) (w : Nat → Nat) (n : Nat)
    (h : ∀ k, k < n → raw (sp + 8*k) = w k) :
    ∀ (l : List Nat) (k : Nat) (f : Nat → Nat), k + l.length ≤ n →
      popAt raw sp l k f = popW w l k f
  | [], _, _, _ => rfl
  | r :: rs, k, f, hl => by
    simp only [popAt, popW, h k (by simp at hl; omega)]
    exact popAt_eq raw sp w n h rs (k+1) _ (by simp at hl; omega)

/-- `supervisorPath` followed by the register effect of the 15 POPs. -/
def restorePath (b : ByteArray) (raw : Nat → Nat) (k : MSt) : Option (MSt × User) :=
  (supervisorPath b raw k).map fun su =>
    ({su.1 with reg := popAt raw (frame false) regs.reverse 0 su.1.reg}, su.2)

/-- The POP start is the RSP computed by `supervisorPath` before the POPs. -/
theorem pop_start : frame false = token false + 0x4000 - 0xb0 := by decide

/-- The pushed register numbers, RAX first. -/
theorem mem : regs = [0, 3, 1, 2, 6, 7, 5, 8, 9, 10, 11, 12, 13, 14, 15] := rfl

/-- Every popped register gets the fixture's saved value. -/
theorem popped (x : XSt) (q : Request) (f : Nat → Nat) (r : Nat) (hr : r ∈ regs) :
    popAt (build x q).m.mem (frame false) regs.reverse 0 f r = arg q r := by
  rw [popAt_eq _ _ (word q) 22 (fun k hk => slots x q k hk) _ _ _ (by decide)]
  rw [mem] at hr ⊢
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    popW, upd]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [ServicePilotFrame.word, arg]

/-- `Ready` does not read registers. -/
theorem ready_withReg {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s) (g : Nat → Nat) :
    Ready b t {s with reg := g} := ⟨⟨h.1.1, h.1.2, h.1.3⟩, h.2, ⟨h.3.1, h.3.2⟩, h.4⟩

variable {b : Image} {uart : Receipt.Bytes} {B : Nat} {lsr : Nat → Nat}

/-- `ServicePilotReadyClose.ready` with the GPR restore: the `Ready` state has
the frame's saved registers. -/
theorem ready (ok : ServiceCapstone.check b = some uart)
    (enter : ServicePilotEnter.check b)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    (q : Request) (small : q.count ≤ 256) :
    let k := ServicePilotReadyDerive.supervisor b (build p.d.out q).m.mem .a
    ∃ s u, restorePath b (build p.d.out q).m.mem k = some (s, u) ∧ Ready b .a s ∧
      s.cr3 = jobCR3 b .a ∧ s.cpl = 3 ∧ s.mem = k.mem ∧
      (∀ r ∈ regs, s.reg r = arg q r) ∧
      s.reg 7 = q.tag ∧ s.reg 6 = Placement.dataVA .a / 8 ∧ s.reg 2 = q.count ∧
      s.reg 1 = q.count := by
  dsimp only
  obtain ⟨s, u, h, r, c, l, m⟩ := ServicePilotReadyClose.ready ok enter run q small
  have g := popped p.d.out q s.reg
  refine ⟨{s with reg := popAt (build p.d.out q).m.mem (frame false) regs.reverse 0 s.reg}, u,
    by simp only [restorePath, h, Option.map_some], ready_withReg r _, c, l, m, g,
    ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [g 7 (by rw [mem]; simp), g 6 (by rw [mem]; simp), g 2 (by rw [mem]; simp),
      g 1 (by rw [mem]; simp), arg]
    simp

/-- XSt/St-to-MSt refinement: on the same frame, the byte-identical restore
slice (`ServicePilotFrame.restore`) and `restorePath` agree on all 15 GPRs. -/
theorem refines (ok : ServiceCapstone.check b = some uart)
    (enter : ServicePilotEnter.check b)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    (q : Request) (small : q.count ≤ 256)
    {ref c : ByteArray} (cert : PairedImage.accept ref = true)
    (site : c.extract 0x135c 0x1383 = PairedImage.restoreBytes)
    (st : Sys.X86Trap.St) (ip : Sys.X86Trap.canonical (entry q)) :
    ∃ s u v, restorePath b (build p.d.out q).m.mem
        (ServicePilotReadyDerive.supervisor b (build p.d.out q).m.mem .a) = some (s, u) ∧
      Ready b .a s ∧
      BootRestore.execute c (BootRestore.view (build p.d.out q) false st) = some v ∧
      Initial q v ∧ (∀ r ∈ regs, s.reg r = v.gpr r) := by
  obtain ⟨s, u, h, r, -, -, -, g, -⟩ := ready ok enter run q small
  obtain ⟨v, e, i⟩ := ServicePilotFrame.restore cert site p.d.out q st ip
  exact ⟨s, u, v, h, r, e, i, fun x hx => (g x hx).trans (i.gpr x hx).symm⟩

/-- End to end word load from the GPR-restored `Ready` state. -/
theorem ready_load_word (ok : ServiceCapstone.check b = some uart) (exit : Exit.check b)
    (enter : ServicePilotEnter.check b)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    (q : Request) (small : q.count ≤ 256)
    {q' : Sys.KService.Request} (small' : q'.code.length ≤ 256) (i : Bool) :
    ∃ s u, restorePath b (build p.d.out q).m.mem
        (ServicePilotReadyDerive.supervisor b (build p.d.out q).m.mem .a) = some (s, u) ∧
      s.cr3 = jobCR3 b .a ∧ s.cpl = 3 ∧ (∀ r ∈ regs, s.reg r = arg q r) ∧
      ∀ (rs : Nat) (ops : List (Nat × Nat)) (rd ra : Nat) {pa : Nat},
      let r := bridge s (reuse p.d.out i q').m.mem .a
        (fun a => (reuse p.d.out i q').m.mem (cell a))
      r.reg rs = jobCR3 b (peer .a) →
      (afterSwitch r rs ops).reg ra < KBASE →
      (xlate (afterSwitch r rs ops) ((afterSwitch r rs ops).reg ra) false).1 = some pa →
      ¬ privateByte .a pa ∧
      (Shared pa ∨ (privateByte (peer .a) pa ∧
        (step (.ld rd ra) (afterSwitch r rs ops)).1.reg rd = ServiceReuse.expected i q' pa)) := by
  obtain ⟨s, u, h, r, c, l, -, g, -⟩ := ready ok enter run q small
  exact ⟨s, u, h, c, l, g, fun rs ops rd ra _ =>
    ServicePilotTableRun.load_word ok exit run small' i r rs ops rd ra⟩

/-- End to end byte load, as `ready_load_word`. -/
theorem ready_load_byte (ok : ServiceCapstone.check b = some uart)
    (enter : ServicePilotEnter.check b)
    {p : Pair b B lsr} {scratch : Sys.X86Trap.St} {gf : Nat → Nat}
    {retire : BootInterrupt.Hook} (run : ServiceLoaded.Result p uart scratch gf retire)
    (q : Request) (small : q.count ≤ 256)
    {q' : Sys.KService.Request} (small' : q'.code.length ≤ 256) (i : Bool) :
    ∃ s u, restorePath b (build p.d.out q).m.mem
        (ServicePilotReadyDerive.supervisor b (build p.d.out q).m.mem .a) = some (s, u) ∧
      s.cr3 = jobCR3 b .a ∧ s.cpl = 3 ∧ (∀ r ∈ regs, s.reg r = arg q r) ∧
      ∀ (rs : Nat) (ops : List (Nat × Nat)) (rd ra : Nat) {pa : Nat},
      let r := bridge s (reuse p.d.out i q').m.mem .a (Scrub.Low.byte (reuse p.d.out i q'))
      r.reg rs = jobCR3 b (peer .a) →
      (afterSwitch r rs ops).reg ra < KBASE →
      (xlate (afterSwitch r rs ops) ((afterSwitch r rs ops).reg ra) false).1 = some pa →
      ¬ privateByte .a pa ∧
      (Shared pa ∨ (privateByte (peer .a) pa ∧
        (step (.ld rd ra) (afterSwitch r rs ops)).1.reg rd =
          Isa.getB (ServiceReuse.expected i q' pa) (pa%8) 1)) := by
  obtain ⟨s, u, h, r, c, l, -, g, -⟩ := ready ok enter run q small
  exact ⟨s, u, h, c, l, g, fun rs ops rd ra _ =>
    ServicePilotTableRun.load_byte ok run small' i r rs ops rd ra⟩

end FormLang.Architecture.ServicePilotGprRestore
