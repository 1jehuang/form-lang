import FormLang.Stage2.HostPortNestedStart
import FormLang.Stage2.HostPortNestedIsolation
import FormLang.Stage2.HostPortGuestRestore
import FormLang.Stage2.HostPortRealized

/-!
# Return from an actual nested host execution

The nested program may write either arena and run its own port services.
Only bytes outside its permitted frame are used to recover saved values.
The same physical return state runs the launcher's checked ADD and POPs,
then the fetched C3 and the caller's four padding NOPs. This is the
private launcher ABI, not a claim about SysV callee-saves.
-/
namespace FormLang.Stage2.HostPort.Nested
open Artifact (Bytes)
open LinuxSeed (hostWords)
open LinuxExec (State returnIP)

variable {bs : Bytes} {w : Window} {d : Deep w 256} {ev : Event} {ip start n : Nat}
  {x a b y : State} {out : NamedScalar.State n} {service : Service} {body : Implementation}
  {es : List Event}

/-- Recover the three real stack words, preserved registers and post-RET
stack pointer required by the existing fetched epilogue. -/
theorem Start.back (h : Start bs d ev ip x start a) (iso : Isolated w)
    (ret : Returned d.host a out b) : Invoke.Back d.frame x b := by
  obtain ⟨bp,base,limit⟩ := Invoke.cells d.frame
  have same {i} (hi : Deep.Cell w i) (lo : w.sp-32 ≤ i) :
      d.frame.window.word b.mem i = d.frame.window.word a.mem i :=
    d.frame.equal fun _ hit => ret.frame _ (iso.saved d hi lo hit)
  refine ⟨?_,ret.df,(same bp (by omega)).trans h.saved.bp,
    (same base (by omega)).trans h.saved.base,(same limit (Nat.le_refl _)).trans h.saved.limit,
    (ret.keep .r12 (.inr (.inl rfl))).trans h.keep12,
    (ret.keep .r13 (.inr (.inr (.inl rfl)))).trans h.keep13⟩
  have := w.canonical
  rw [ret.sp,UInt64.toNat_add,h.entry.sp,d.host_sp]
  exact Nat.mod_eq_of_lt (by omega : w.sp-256+8 < 2^64)

theorem Start.off (h : Start bs d ev ip x start a) (iso : Isolated w)
    (ret : Returned d.host a out b) {p : Nat} (ram : OffRAM w p) (fixed : ¬Private w p) :
    b.mem p = x.mem p :=
  (ret.frame p (iso.outside d ram fixed)).trans (h.saved.frame p (fun both => fixed both.1))

/-- `interior` names the service and implementation obligations at every
inner port call. It starts at the exact target and state of `launched`
and ends at the actual input to `restore`. -/
structure Run (bs : Bytes) {w : Window} (d : Deep w 256) (ev : Event) (ip : Nat) (x y : State)
    (service : Service) (body : Implementation) (es : List Event) (start : Nat) (a b : State) : Prop where
  launched : Start bs d ev ip x start a
  interior : Realized bs d.host service body [] start a returnIP b es
  returned : ∃ n, ∃ out : NamedScalar.State n, Returned d.host a out b
  restore : Invoke.Steps bs w.env returnIP b 0x348 y 4
  memory : y.mem = b.mem
  endpoint : CheckedIO.Endpoint bs w ev ip x 0x348 y

/-- From the actual inner trace and its return, no service effect,
control-flow choice or save-slot value is a premise. The comparison is
only for matching a pre-existing answer, and only on mapped words. -/
theorem Start.at_event (h : Start bs d ev ip x start a) (stack : Stack w) (iso : Isolated w)
    (run : Realized bs d.host service body [] start a returnIP b es)
    (ret : Returned d.host a out b) (same : ∀ i, i < hostWords → ev.after i = out.mem i) :
    ∃ y, Run bs d ev ip x y service body es start a b := by
  obtain ⟨y,restore,post⟩ := (h.back iso ret).restore h.verified
  have effect : Effect w x ev y := by
    refine ⟨?_,post.keep,UInt64.toNat_inj.mp (post.sp.trans h.request.sp.symm),post.df,?_⟩
    · rw [post.mem]
      exact fun i hi => (d.host_mapped.mp ret.ram i hi).trans (same i hi).symm
    · rw [post.mem]
      exact fun _ ram fixed => h.off iso ret ram fixed
  exact ⟨y,h,run,⟨n,out,ret⟩,restore,post.mem,
    CheckedIO.endpoint h.request h.verified stack h.landing effect⟩

/-- The answer can instead be obtained directly from this execution. -/
theorem Start.complete (h : Start bs d ev ip x start a) (stack : Stack w) (iso : Isolated w)
    (run : Realized bs d.host service body [] start a returnIP b es)
    (ret : Returned d.host a out b) :
    ∃ y, Run bs d {ev with after := out.mem} ip x y service body es start a b :=
  (h.reply out.mem).at_event stack iso run ret (fun _ _ => rfl)

/-- The answer comparison is also necessary. The ADD and POPs cannot
change a single byte of either half of the nested host's RAM. -/
theorem Run.matches (run : Run bs d ev ip x y service body es start a b)
    (ret : Returned d.host a out b) : ∀ i, i < hostWords → ev.after i = out.mem i := by
  have result := run.endpoint.effect.ram
  rw [run.memory] at result
  exact fun i hi => (result i hi).symm.trans (d.host_mapped.mp ret.ram i hi)

end FormLang.Stage2.HostPort.Nested
