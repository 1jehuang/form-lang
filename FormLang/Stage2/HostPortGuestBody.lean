import FormLang.Stage2.HostPortGuestRestore

/-!
# Project a fetched dispatch, guest and epilogue into the proof port

The body records *only* machine steps on the host environment and the
choice of the derived guest window. It contains no semantic guest input,
reply, ABI, clobber bounds or service hypothesis. The response below is
computed from the actual guest return. Unmapped caller cells are retained
by convention only. The body and its projections can also be recovered
from raw steps, without taking a high-level Nested or Effect as input.
-/
namespace FormLang.Stage2.HostPort.Invoke
open Artifact (Bytes)
open LinuxExec (State returnIP arena)
open LinuxSeed (guestWords hostWords verify)
open ProofDriver (Invocation)
open HostedProof (overlay Nested GuestCommand)

variable {bs : Bytes} {w : Window} {x a b y : State} {d : Deep w 248} {start n ip : Nat}
  {ev : Event} {r : Invocation}

def invocation (d : Deep w 248) (start : Nat) (a : State) (n : Nat) (b : State) : Invocation :=
  ⟨d.window,a,start,n,b⟩

def answer (ev : Event) (r : Invocation) : Event :=
  {ev with after := overlay ev.before (LinuxExec.view r.window r.final).mem}

structure Body (bs : Bytes) {w : Window} (d : Deep w 248) (x y : State) (r : Invocation) : Prop where
  window : r.window = d.window
  dispatch : Dispatch.Steps bs 0x180 x 0x2f0 (route x) 2
  launch : Steps bs w.env 0x2f0 (route x) r.start r.initial 45
  interior : LinuxExec.Steps bs w.env r.start r.initial returnIP r.final r.count
  restore : Steps bs w.env returnIP r.final 0x348 y 4

private theorem Start.output {t} (h : Start bs d x start a) (req : Request bs w ev ip x)
    (ret : LinuxExec.Returned d.window a t b start) :
    Mapped w b.mem (overlay ev.before (LinuxExec.view d.window b).mem) := by
  intro i hi
  by_cases low : i < guestWords
  · rw [overlay,ite_eq_right (by unfold guestWords at low; omega)]
    exact (word_eq (fun _ hit => h.low ret low hit)).trans (req.ram _ hi)
  obtain ⟨j,hj,rfl⟩ : ∃ j, j < guestWords ∧ i = guestWords+j := by
    unfold guestWords hostWords at *; exact ⟨i-16777216,by omega,by omega⟩
  exact (d.ram_word hj b.mem).symm.trans
    (HostedProof.guest_overlay ev.before (LinuxExec.view d.window b).mem j hj).symm

/-- Compute the physical exit at C3, the caller event and its complete
native projection from a returned interior run on this guest entry. -/
theorem Start.finish (h : Start bs d x start a) (req : Request bs w ev ip x)
    (run : LinuxExec.Steps bs w.env start a returnIP b n) :
    let r := invocation d start a n b
    ∃ y, Body bs d x y r ∧ Effect w x (answer ev r) y ∧ Nested bs (answer ev r) r := by
  obtain ⟨t,ret⟩ := h.returned run
  obtain ⟨y,restore,post⟩ := (h.back ret).restore h.verified
  refine ⟨y,⟨rfl,h.dispatch,h.launch,run,restore⟩,
    ⟨?_,post.keep,UInt64.toNat_inj.mp (post.sp.trans req.sp.symm),post.df,?_⟩,
    ⟨h.toEntry,h.input (ev := ev) req,h.slot (ev := ev) req,?_,
      HostedProof.guest_overlay ev.before (LinuxExec.view d.window b).mem⟩⟩
  · rw [post.mem]; exact h.output req ret
  · intro p hp deep
    rw [post.mem]; exact h.off ret hp deep
  · rw [← same_env d] at run
    exact run

theorem Body.entry (body : Body bs d x y r) (req : Request bs w ev ip x) (ok : verify bs = true)
    (cmd : GuestCommand ev) : Start bs d x r.start r.initial := by
  obtain ⟨_,_,h⟩ := req.guest_start ok d cmd
  obtain ⟨eq1,eq2⟩ := h.launch.unique body.launch
  rw [← eq1,← eq2]; exact h

/-- Even if two complete runs report different counts, no alternate
physical dispatcher state, clobber or guest result is possible. -/
theorem Body.unique {z s} (first : Body bs d x y r) (last : Body bs d x z s)
    (ok : verify bs = true) : y = z ∧ r = s := by
  obtain ⟨_,_,file⟩ := LinuxSeed.verify_iff.mp ok
  obtain ⟨start,entry⟩ := first.launch.unique last.launch
  have run := last.interior
  rw [← start,← entry] at run
  obtain ⟨_,out,count⟩ := first.interior.boundary_unique file (.inl rfl) run (.inl rfl)
  have cleanup := last.restore
  rw [← out] at cleanup
  refine ⟨(first.restore.unique cleanup).2,?_⟩
  have win := first.window.trans last.window.symm
  cases r; cases s; congr

/-- Invert a concrete sequence of machine transitions. There is no
inference from a pair of independent guest and host specifications. -/
theorem Body.observe (body : Body bs d x y r) (req : Request bs w ev ip x) (ok : verify bs = true)
    (cmd : GuestCommand ev) : Effect w x (answer ev r) y ∧ Nested bs (answer ev r) r := by
  have h := body.entry req ok cmd
  obtain ⟨z,other,effect,nested⟩ := h.finish req body.interior
  obtain ⟨eq,record⟩ := body.unique other ok
  rw [← eq] at effect
  rw [← record] at effect nested
  exact ⟨effect,nested⟩

end FormLang.Stage2.HostPort.Invoke
