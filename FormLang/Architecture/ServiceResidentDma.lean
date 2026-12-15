import FormLang.Architecture.ServiceResidentDmaRun
import FormLang.Architecture.ServiceResidentWitnessElf

/-! Resident physical RAM after the header-driven `PT_LOAD` interpreter and
any finite sequential trace of checked DMA and resident walks. The protected
interval is [0x100000, 0x800000). All DMA, including failed requests, must be
represented by `ServiceDma.Effective` events, with no bypass or concurrent
memory changes. No loader execution, real IOMMU, stale translation, instruction
stream, timing, or device enforcement is inferred. -/
namespace FormLang.Architecture.ServiceResidentDma
open Hardware ServiceResidentPages
open Backend.X64 (XSt)
open BootByteWalk (Bytes word view)
open Sys.KBootPages (Tenant root privateByte Access)
open ServicePilotLoadedRun (Segment segments installed load loadedSt)
open ServicePilotDenied (TableByte)
open ServiceDma (AgreeOutside Reply)

variable {b : ByteArray} {ram : Bytes} {s : List Event} {z : Bytes × List Reply}

private theorem text_sizes (h : check b) : field b 0 16 ≤ 4096 ∧ field b 3 16 ≤ 4096 := by
  have e := (checked h).1
  simp only [envelope, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨_, _, boot, _, _, _, guest⟩ := e
  exact ⟨boot, guest⟩

/-- Loading the checked image cannot change a device-visible byte. -/
theorem load_outside (h : check b) (ram : Bytes) : AgreeOutside reserved (load b ram) ram := by
  obtain ⟨layout, size, sep, limit⟩ := decoded h
  obtain ⟨boot, guest⟩ := text_sizes h
  intro p hp
  unfold reserved at hp
  simp only [load, layout, List.foldl_cons, List.foldl_nil, installed]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- All four decoded spans are protected and disjoint. Read back file bytes
and zero extension, not an assumed mapping of headers, holes or trailing data. -/
theorem load_byte (h : check b) (ram : Bytes) (g : Segment) (mem : g ∈ segments b)
    (i : Nat) (hi : i < g.memsz) :
    reserved (g.pa+i) ∧ load b ram (g.pa+i) =
      if i < g.filesz then b[g.off+i]?.getD 0 else 0 := by
  obtain ⟨layout, size, sep, limit⟩ := decoded h
  obtain ⟨boot, guest⟩ := text_sizes h
  rw [layout] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  all_goals
    dsimp only at hi ⊢
    refine ⟨by unfold reserved; omega, ?_⟩
    simp only [load, layout, List.foldl_cons, List.foldl_nil, installed]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- Before any walk, arbitrary DMA preserves even the exact file-backed PTEs. -/
theorem handoff (h : check b) {m : Bytes} (dma : ServiceDma.Traffic reserved (load b ram) m) :
    Ready b m ∧ ∀ g ∈ segments b, ∀ i, i < g.memsz →
      m (g.pa+i) = if i < g.filesz then b[g.off+i]?.getD 0 else 0 := by
  refine ⟨(traffic dma).ready (ready h (realizes h ram)), ?_⟩
  intro g mem i hi
  obtain ⟨hp, eq⟩ := load_byte h ram g mem i hi
  exact (traffic dma _ hp).trans eq

/-- The quiet reference starts at the real load. The devices can instead
start at *pre-load* RAM. Neither projection is used to implement `run`. -/
structure Loaded (b : ByteArray) (ram : Bytes) (s : List Event) (z : Bytes × List Reply) : Prop where
  live : Ready b z.1
  comparison : Separated z ((walks s).foldl (advance b) (load b ram))
    (ServiceDma.run (requests s) ram)

/-- The resident page and placement check suffices. No assumption on incoming
RAM, number of events, chosen roots, walk success, or DMA success. -/
theorem loaded (h : check b) (ram : Bytes) (s : List Event) :
    Loaded b ram s (run b s (load b ram)) := by
  have boot := ready h (realizes h ram)
  have comp := factor s boot (fun _ _ => rfl) (load_outside h ram)
  exact ⟨comp.inside.ready (boot.history _), comp⟩

/-- Every reserved byte outside the two four-page table blocks is unchanged.
Inside those blocks `comparison.inside` is exact against the quiet walk history,
not the unmarked file. `live.tables` gives agreement with the file modulo A/D. -/
theorem Loaded.kept (h : Loaded b ram s z) (p : Nat) (hp : reserved p)
    (off : ∀ t, ¬ TableByte t p) : z.1 p = load b ram p :=
  (h.comparison.inside p hp).trans ((ready h.live.image (realizes h.live.image ram)).frame _ p off)

theorem Loaded.snapshot (h : Loaded b ram s z) (g : Segment) (mem : g ∈ segments b)
    (i : Nat) (hi : i < g.memsz) (off : ∀ t, ¬ TableByte t (g.pa+i)) :
    z.1 (g.pa+i) = if i < g.filesz then b[g.off+i]?.getD 0 else 0 := by
  obtain ⟨hp, eq⟩ := load_byte h.live.image ram g mem i hi
  exact (h.kept _ hp off).trans eq

/-- A fresh walk after any prefix has the very same result and entry-read
count as without DMA, including faults. Its protected post-bytes agree too. -/
theorem Loaded.next (h : Loaded b ram s z) (t : Tenant) (v : Nat) :
    WalkEq (walk b z.1 t v) (walk b ((walks s).foldl (advance b) (load b ram)) t v) :=
  h.comparison.inside.walk ((ready h.live.image (realizes h.live.image ram)).history _) t v

/-- A permitted CPL3 read, write or fetch with NXE enabled lands on an
isolated physical target and within the DMA reservation. -/
theorem Loaded.confined (h : Loaded b ram s z) (t : Tenant) (v : Nat) (L : X86.Leaf)
    (cpu : X86.MSt) (k : Access) (cpl : cpu.cpl = 3) (nxe : cpu.nxe)
    (hit : (walk b z.1 t v).1 = some L) (ok : permits cpu k L) :
    Isolated t k (L.frame + v % 4096) ∧ reserved (L.frame + v % 4096) := by
  have iso := h.live.confined t v L cpu k cpl nxe hit ok
  refine ⟨iso, ?_⟩
  rcases iso.target with text | own
  · unfold reserved; omega
  · cases t <;> simp only [privateByte, root, reserved] at own ⊢ <;> omega

/-- The same projection used by `loadedSt`, now with the post-event RAM.
It does not reset the table bytes or assert anything about other CPU fields. -/
def machine (x : XSt) (m : Bytes) : XSt := {x with m := {x.m with mem := word m}}

theorem machine_load (b : ByteArray) (x : XSt) (ram : Bytes) :
    machine x (load b ram) = loadedSt b x ram := rfl

theorem Loaded.source (h : Loaded b ram s z) (x : XSt) :
    ServicePilotFrameMachine.Source b (machine x z.1) := by
  constructor
  · intro t l hl i hi
    have cell := h.live.tables t l hl i hi
    rw [view _ _ i hi] at cell
    exact cell
  · refine Eq.trans ?_ (ServiceResidentPages.source h.live.image x ram).root
    apply read_eq
    intro p lo hi
    change 0x109008 ≤ p at lo
    change p < 0x109010 at hi
    exact h.kept _ (by unfold reserved; omega) (by intro t; cases t <;>
      simp only [TableByte, root] <;> omega)

/-- The supervisor's low identity mapping and the split user data/stack
alias agree on one file-backed arena byte. Allow a further DMA batch *between*
these two walks, using the actual post-DMA memory for the user walk. -/
theorem Loaded.shared (h : Loaded b ram s z) (sup t : Tenant) (i : Nat) (hi : i < 8192)
    (gap : List (ServiceDma.Request reserved)) :
    let pa := arena t + i
    let va := arenaVA t i
    let k := walk b z.1 sup pa
    let d := ServiceDma.run gap k.2.2
    let u := walk b d.1 t va
    ∃ K L : X86.Leaf, k.1 = some K ∧ K.u = false ∧ K.w ∧ K.frame + pa % 4096 = pa ∧
      u.1 = some L ∧ L.u ∧ L.w ∧ L.nx ∧ L.frame + va % 4096 = pa ∧
      z.1 pa = b[0x2000 + (pa - 0x101000)]?.getD 0 ∧
      k.2.2 pa = z.1 pa ∧ d.1 pa = z.1 pa ∧ u.2.2 pa = z.1 pa := by
  dsimp only
  have hp : reserved (arena t + i) := by cases t <;> simp only [arena, root, reserved] <;> omega
  have value := (ServiceResidentPages.resident h.live.image ram (walks s)).2.2 t i hi
  obtain ⟨K,L,kh,ku,kw,ka,uh,uu,uw,un,ua,kb,ub⟩ := h.live.shared sup t i hi
  have live := h.live.after (sup,arena t + i)
  simp only [advance] at live
  have same := traffic (m := (ServiceDma.run gap (walk b z.1 sup (arena t + i)).2.2).1)
    (n := (walk b z.1 sup (arena t + i)).2.2) ⟨gap, rfl⟩
  have eq := same.walk live t (arenaVA t i)
  exact ⟨K,L,kh,ku,kw,ka,eq.leaf.trans uh,uu,uw,un,ua,
    (h.comparison.inside _ hp).trans value, kb, (same _ hp).trans kb, (eq.post _ hp).trans ub⟩

/-- Same initial exterior suffices: the images, protected contents, walk
schedules and walk addresses can differ. Only the device requests are fixed. -/
theorem loaded_replies {b' : ByteArray} (h : check b) (h' : check b') {ram' : Bytes}
    (out : AgreeOutside reserved ram ram') {s' : List Event} (same : requests s = requests s') :
    let left := run b s (load b ram)
    let right := run b' s' (load b' ram')
    AgreeOutside reserved left.1 right.1 ∧ left.2 = right.2 :=
  replies (ready h (realizes h ram)) (ready h' (realizes h' ram'))
    (fun p hp => (load_outside h ram p hp).trans
      ((out p hp).trans (load_outside h' ram' p hp).symm)) same

open ServiceResidentWitnessElf (resident resident_pages) in
/-- Specialization to the checked embedded ELF. Matching a deployed file or
establishing the trace conditions on a real system is a separate obligation. -/
theorem witness (ram : Bytes) (s : List Event) :
    Loaded resident ram s (run resident s (load resident ram)) := loaded resident_pages ram s

private def edge : MemoryAccess.Env := ⟨2, 0x100001, fun a =>
  some ⟨0xfffff+a, decide (a = 0), decide (a = 0), .ram⟩⟩

private theorem allowed (op : MemoryAccess.Access) (a p : Nat)
    (ok : MemoryAccess.check edge op a = .ok p) : p = 0xfffff := by
  cases a with
  | zero => cases op <;> exact (Except.ok.inj ok).symm
  | succ a => cases op <;> cases a <;> contradiction

private def device : ServiceDma.Effective reserved where
  controller := ⟨fun _ => edge, fun _ p => p = 0xfffff, fun _ => allowed .write⟩
  readable := fun _ p => p = 0xfffff
  readConfined := fun _ => allowed .read
  readExcluded := by intro d p hp; unfold reserved at hp; omega
  writeExcluded := by intro d p hp; change p ≠ 0xfffff; unfold reserved at hp; omega

def boundaryEvents : List Event :=
  [.dma (.write device 0 0 1 0x5a), .page .a (arenaVA .a 0),
   .dma (.write device 0 0 2 0), .page .b (arenaVA .b 8191),
   .dma (.read device 0 1 1), .dma (.read device 0 0 1)]

open ServiceResidentWitnessElf (resident) in
/-- Nonempty traffic on the embedded image. The byte just below the reservation
is writable, but a two-byte store straddling 0x100000 fails with no partial
write. A denied read and a successful readback follow the two arena walks. -/
theorem boundary (ram : Bytes) :
    let result := run resident boundaryEvents (load resident ram)
    Loaded resident ram boundaryEvents result ∧ result.1 0xfffff = 0x5a ∧
      result.2 = [.written, .writeFault (.fault .permission 1),
        .read (.error (.fault .permission 1)), .read (.ok 0x5a)] := by
  intro result
  have h := witness ram boundaryEvents
  exact ⟨h, (h.comparison.outside 0xfffff (by unfold reserved; decide)).trans rfl,
    h.comparison.replies.trans rfl⟩

#print axioms factor
#print axioms history
#print axioms handoff
#print axioms loaded
#print axioms Loaded.snapshot
#print axioms Loaded.next
#print axioms Loaded.confined
#print axioms Loaded.source
#print axioms Loaded.shared
#print axioms loaded_replies
#print axioms witness
#print axioms boundary

end FormLang.Architecture.ServiceResidentDma
