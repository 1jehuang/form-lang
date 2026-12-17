import FormLang.Stage2.ProofPortRun
import FormLang.Stage2.HostPortRel
import FormLang.Stage2.SimdGuestInputs

/-!
# Put the prepared proof request in actual translated host memory

These counted copies are caller state constructors, not a proof of the
instruction stream in compile.form. The postcondition covers the entire
host arena (including the upper guest), the register homes, ABI and frame.
No global memory equality outside the translated interval is needed.
-/
namespace FormLang.Stage2.ProofGate.Port
open HostPort (Window Entry Rel Mapped)
open LinuxExec (State)
open ProofDriver (RAM write install wire)
open ProofJobs (Cells)
open TermQuote (Snapshot)
open ProofSource (Plan)

variable {w : Window} {x y : State} {p : Plan} {snap : Snapshot} {dirty h : RAM}

def Words (vs : Cells) := ∀ n ∈ vs, n < 2^64

structure Fits (snap : Snapshot) : Prop where
  image : Words snap.image
  payload : Words snap.payload

/-- Six written spans in actual caller order. -/
def stage (w : Window) (x : State) (p : Plan) (snap : Snapshot) :=
  let put := SimdGuest.Host.install w
  let js := wire p.emit.jobs
  let y := put x 12000 [1000000,1000000+js.length,2100000,snap.image.length,p.n]
  let y := put y 12012 [524288,p.emit.program.length,snap.payload.length]
  let y := put y 800000 p.emit.program
  let y := put y 1000000 js
  let y := put y 2100000 snap.image
  put y 3705120 snap.payload

private theorem put {a : Nat} {vs : Cells} {m : Isa.MSt} (rel : Rel w x m y)
    (room : a + vs.length ≤ LinuxSeed.guestWords) (fit : Words vs) :
    Rel w x {m with mem := write m.mem a vs} (SimdGuest.Host.install w y a vs) := by
  induction vs generalizing y m a with
  | nil => exact rel
  | cons z zs ih =>
    rw [List.length_cons] at room
    rw [Words,List.forall_mem_cons] at fit
    have bound : a < LinuxSeed.hostWords := Nat.lt_of_lt_of_le (by omega : a < LinuxSeed.guestWords) (by decide)
    have step := rel.put bound (UInt64.ofNat z)
    rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt fit.1] at step
    exact ih (a := a+1) step (by omega) fit.2

private structure Pack (p : Plan) (snap : Snapshot) (dirty h : RAM) : Prop where
  eq : h = install dirty 524288 p.n p.emit.program (wire p.emit.jobs) snap.image snap.payload
  count : p.n ≤ 131072
  prog : p.emit.program.length ≤ 131072
  jobs : (wire p.emit.jobs).length ≤ 1048576
  image : snap.image.length ≤ 524288
  payload : snap.payload.length ≤ 241664
  text : Words p.emit.program
  ascii : Words (wire p.emit.jobs)

private theorem pack (a : Prepared p snap dirty h) : Pack p snap dirty h := by
  have valid := (ProofJobs.decode_iff.mp a.input.decoded).1
  simp only [ProofJobs.Module.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨_,srcCap,len,countCap,_⟩,ascii⟩,all⟩,_⟩ := valid
  rw [a.count] at countCap
  have sizes := ProofDriver.spans a.input.bounded
  rw [a.same] at sizes
  have parsed : ProofDriver.cut 131073 (p.emit.program ++ 0 :: wire p.emit.jobs) =
      some (p.emit.program,wire p.emit.jobs) := by
    have clean := a.input.clean
    rw [a.input.unpack.1] at clean
    exact ProofDriver.cut_iff.mpr ⟨rfl,clean,Nat.lt_succ_of_le srcCap⟩
  refine ⟨?_,countCap,srcCap,?_,sizes.1,sizes.2.2,?_,?_⟩
  · have setup := a.setup
    unfold ProofDriver.prepare at setup
    obtain ⟨_,_,setup⟩ := Option.bind_eq_some_iff.mp setup
    rw [ProofDriver.bytes] at setup
    obtain ⟨_,_,setup⟩ := Option.bind_eq_some_iff.mp setup
    obtain ⟨_,found,setup⟩ := Option.bind_eq_some_iff.mp setup
    cases Option.some.inj (found.symm.trans parsed)
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp setup
    exact (Option.some.inj eq).symm
  · rw [ProofDriver.bytes,List.length_cons,List.length_append,List.length_cons] at len
    omega
  · intro n mem
    exact Nat.lt_of_le_of_lt (of_decide_eq_true (List.all_eq_true.mp ascii n mem)).2 (by decide)
  · intro n mem
    exact Nat.lt_of_le_of_lt (ProofDriver.wire_ascii all n mem) (by decide)


/-- The exact six writes. A caller that already contains these spans can
use its current RAM as the dirty base and avoid any re-installation. -/
theorem installed (a : Prepared p snap dirty h) :
    h = install dirty 524288 p.n p.emit.program (wire p.emit.jobs) snap.image snap.payload :=
  (pack a).eq

/-- Any initialized host state, with any physically representable dirty
memory, suffices. No test for a passing check is required. -/
theorem staged (a : Prepared p snap dirty h) (fit : Fits snap) (entry : Entry w x)
    (initial : Mapped w x.mem dirty) :
    Rel w x {(HostPort.view w x) with mem := h} (stage w x p snap) := by
  obtain ⟨eq,count,prog,jobs,image,payload,txt,ascii⟩ := pack a
  have first : Words [1000000,1000000+(wire p.emit.jobs).length,2100000,snap.image.length,p.n] := by
    intro n hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    omega
  have second : Words [524288,p.emit.program.length,snap.payload.length] := by
    intro n hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    omega
  have start : Rel w x {(HostPort.view w x) with mem := dirty} x :=
    ⟨entry,fun _ _ => rfl,initial,fun _ _ => rfl,fun _ _ => rfl⟩
  have step := put (a := 12000) start (by change 12000 + 5 ≤ LinuxSeed.guestWords; decide) first
  have step := put (a := 12012) step (by change 12012 + 3 ≤ LinuxSeed.guestWords; decide) second
  have step := put (a := 800000) step (by unfold LinuxSeed.guestWords; omega) txt
  have step := put (a := 1000000) step (by unfold LinuxSeed.guestWords; omega) ascii
  have step := put (a := 2100000) step (by unfold LinuxSeed.guestWords; omega) fit.image
  have step := put (a := 3705120) step (by unfold LinuxSeed.guestWords; omega) fit.payload
  rw [eq]
  exact step

theorem stage_view (a : Prepared p snap (HostPort.view w x).mem h) (fit : Fits snap) (entry : Entry w x) :
    Entry w (stage w x p snap) ∧ Mapped w (stage w x p snap).mem h := by
  have ready := staged a fit entry (fun _ _ => rfl)
  exact ⟨ready.toEntry,ready.ram⟩

end FormLang.Stage2.ProofGate.Port
