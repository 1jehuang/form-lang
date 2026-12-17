import FormLang.Stage2.SimdGuestLinux
import FormLang.Stage2.SimdGuestExecute
import FormLang.Stage2.SimdGuestInputs
import FormLang.Stage2.SimdGuestStage

/-!
# From the checked-in SIMD source to the actual slot-37 RET

Only the legal staged domain is claimed. The remaining dynamic cut `Safe`
is the usual reachable-ISA no-carry and lower-window-access predicate. It
is not a success, loop or port hypothesis. In particular wrapped borrow
steps inside the x86 expansion of SUB are covered, not forbidden. The
application's widened u32 instructions and u64 literals are data here.
-/
namespace FormLang.Stage2.SimdGuest
open Simd.Relocation Simd.Relocation.VectorPlan SelfHost
open Artifact (Bytes)
open LinuxExec (State Steps returnIP)
open Host (Window Entry view Returned)
open ProofDriver (Same RAM)

variable {bs : Bytes} {w : Window} {x y : State} {p : List Row} {raw : List Nat}
  {rows : List (List Nat)} {start n : Nat}

abbrev Safe (w : Window) (x : State) :=
  Backend.Rv64.ReachableSafe program.code LinuxSeed.guestWords 0 (view w x)

/-- An actual, finite invocation. The instruction bounds refer to fetched
x86 instructions before RET, not processor cycles. -/
structure Invocation (bs : Bytes) (w : Window) (x y : State) : Prop where
  entry : Entry w x
  execution : ∃ start n t c,
    LinuxSeed.address bs 37 = some (LinuxSeed.imageBase + start) ∧
    Isa.Steps program.code 0 (view w x) program.code.length t c ∧
    Steps bs w.env start x returnIP y (n+1) ∧ Returned w x t y start ∧
    2*c.get .instr ≤ n ∧ n ≤ 16*c.get .instr

/-- The proof neither needs nor claims an invariant on *all* host RAM.
The compiler's upper guest window, on the other hand, remains intact. -/
theorem Invocation.upper (call : Invocation bs w x y) :
    Same (LinuxExec.view w.toWindow y).mem (LinuxExec.view w.toWindow x).mem := by
  obtain ⟨_,_,_,_,_,_,_,ret,_⟩ := call.execution
  exact fun _ ha => ret.upper ha

/-- Unlike upper-window independence, this lower-window frame uses the
actual image and the legal input. It covers the command word, the proof
header and both caller spans, but excludes all three status cells. -/
theorem Invocation.low_frame (call : Invocation bs w x y) (ok : LinuxSeed.verify bs = true)
    (h : Input p raw) (hit : compact p = some rows)
    (data : At (view w x).mem 8500000 (reservation p raw)) :
    LowFrame (view w x).mem (view w y).mem := by
  have lower : NamedControl.lower B.entry = some program.code := (verified_code ok).1.lowered
  obtain ⟨_,⟨_,path⟩,kept,_⟩ := run_frame (s := NamedScalar.view 22 (view w x)) h hit data
  obtain ⟨_,steps,rfl⟩ := NamedControl.lower_correct lower path
  obtain ⟨_,_,_,_,_,actual,_,ret,_⟩ := call.execution
  obtain ⟨rfl,_⟩ := Isa.Steps.det (Isa.fetch_end _) steps actual
  intro i hi off
  exact (ret.ram i (by unfold LinuxSeed.guestWords; omega)).trans (kept i hi off)

theorem Invocation.unique (call : Invocation bs w x y) (ok : LinuxSeed.verify bs = true)
    {z : State} (addr : LinuxSeed.address bs 37 = some (LinuxSeed.imageBase + start))
    (steps : Steps bs w.env start x returnIP z n) : y = z := by
  obtain ⟨a,_,_,_,found,_,run,_⟩ := call.execution
  have eq : a = start := Nat.add_left_cancel (Option.some.inj (found.symm.trans addr))
  subst a
  obtain ⟨_,_,file⟩ := LinuxSeed.verify_iff.mp ok
  exact (run.boundary_unique file (.inl rfl) steps (.inl rfl)).2.1

/-- `hit` identifies the requested mathematical rows. All executable
paths, including their termination and every output word, are conclusions. -/
theorem verified_run (ok : LinuxSeed.verify bs = true) (entry : Entry w x) (safe : Safe w x)
    (h : Input p raw) (hit : compact p = some rows)
    (data : At (view w x).mem 8500000 (reservation p raw)) :
    ∃ y, Invocation bs w x y ∧ Published rows (patched p raw) (view w y).mem := by
  obtain ⟨start,g⟩ := Host.installed ok
  have lower : NamedControl.lower B.entry = some program.code := (verified_code ok).1.lowered
  obtain ⟨t,c,steps,pub⟩ := form_run (initial := view w x) lower h hit data
  obtain ⟨n,y,path,ret,bounds⟩ := g.complete entry steps safe
  exact ⟨y,⟨entry,start,n,t,c,g.address,steps,path,ret,bounds⟩,
    pub.same (h.output_room hit) ret.ram⟩

/-- No compact image or algorithmic success needs to be supplied. -/
theorem verified_legal (ok : LinuxSeed.verify bs = true) (entry : Entry w x) (safe : Safe w x)
    (h : Input p raw) (data : At (view w x).mem 8500000 (reservation p raw)) :
    ∃ rows y, runWords (reservation p raw) = some (rows,patched p raw) ∧
      Invocation bs w x y ∧ Published rows (patched p raw) (view w y).mem := by
  have admitted := admit_iff.mpr ⟨h.valid,h.fields,rfl,rfl,h.capacity⟩
  obtain ⟨rows,hit⟩ := Option.isSome_iff_exists.mp ((compact_iff_edges admitted).mpr h.edges)
  obtain ⟨y,call,posted⟩ := verified_run ok entry safe h hit data
  exact ⟨rows,y,by rw [reservation,runWords_exact h.valid h.fields h.capacity h.scalar,hit]; rfl,
    call,posted⟩

/-- Any actual return at the extracted address has exactly this RAM
publication, with no success status or final-RAM premise. -/
theorem verified_return (ok : LinuxSeed.verify bs = true) (entry : Entry w x) (safe : Safe w x)
    (h : Input p raw) (hit : compact p = some rows)
    (data : At (view w x).mem 8500000 (reservation p raw))
    (addr : LinuxSeed.address bs 37 = some (LinuxSeed.imageBase + start))
    (steps : Steps bs w.env start x returnIP y n) :
    Published rows (patched p raw) (view w y).mem := by
  obtain ⟨z,call,posted⟩ := verified_run ok entry safe h hit data
  cases call.unique ok addr steps
  exact posted

/-- A physical witness of the required packet agreement for any admitted
caller entry. These are the counted writes, not a claim that `compile.form`
was itself executed in the host machine. -/
theorem install_packet {ws code : List Nat} {m : RAM} {input : Bytes} {len : Nat}
    (entry : Entry w x) (posted : ProofVector.Staged ws m len input rows code) :
    let u := Host.install w x 8500000 (ProofVector.packet ws m)
    Entry w u ∧ Same (view w u).mem (stage (view w x).mem ws m) := by
  have fits := (HostPacking.pack_exact.mp posted.transfer).2.1
  have stored := entry.rel.install (Nat.le_trans posted.room (by decide)) fits
  exact ⟨stored.toEntry,stored.ram⟩

end FormLang.Stage2.SimdGuest
