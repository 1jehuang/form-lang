import FormLang.Stage2.HostPortGuestBody
import FormLang.Stage2.HostPortResetEndpoint
import FormLang.Stage2.ProofPortContract

/-!
# One concrete return to the actual caller's continuation

`Start.complete` constructs the event from the guest run with no reply
premise. `Start.at_event` is for a pre-existing trace: compare exactly
the mapped words to the computed event. No assumption that the service
left a particular register or byte intact is needed. The final RET and
the four NOPs are fetched from the same seed.
-/
namespace FormLang.Stage2.HostPort.Invoke
open Artifact (Bytes)
open LinuxExec (State returnIP arena)
open LinuxSeed (guestWords hostWords verify)
open ProofDriver (Invocation RAM Same)
open HostedProof (overlay Nested GuestCommand)

variable {bs : Bytes} {w : Window} {x a b y : State} {d : Deep w 248} {start n ip : Nat}
  {ev : Event} {r : Invocation}

def Matches (ev : Event) (r : Invocation) : Prop :=
  ∀ i, i < hostWords → ev.after i = (answer ev r).after i

theorem matches_iff : Matches ev r ↔
    (∀ i, i < guestWords → ev.after i = ev.before i) ∧
    HostedProof.Guest ev.after (LinuxExec.view r.window r.final).mem := by
  constructor
  · intro h
    constructor
    · intro i hi
      rw [h i (Nat.lt_trans hi (by decide))]
      exact ite_eq_right (by unfold guestWords at hi; omega)
    · intro i hi
      exact (h _ (by unfold hostWords; omega)).trans
        (HostedProof.guest_overlay ev.before (LinuxExec.view r.window r.final).mem i hi)
  · rintro ⟨low,high⟩ i hi
    change ev.after i = overlay _ _ i
    rw [overlay]
    split
    · rename_i valid
      obtain ⟨j,hj,rfl⟩ : ∃ j, j < 16777216 ∧ i = 16777216+j := ⟨i-16777216,by omega,by omega⟩
      rw [Nat.add_sub_cancel_left]; exact high _ hj
    · exact low i (by unfold guestWords hostWords at *; omega)

theorem Matches.of_dispatch {c : Nat} {m g : RAM} (call : HostedProof.Dispatch c m g ev)
    (out : Same g (LinuxExec.view r.window r.final).mem) : Matches ev r := by
  rw [matches_iff,call.after]
  exact ⟨fun _ hi => ite_eq_right (by unfold guestWords at hi; omega),
    fun i hi => (HostedProof.guest_overlay ev.before g i hi).trans (out i hi)⟩

theorem Matches.effect (same : Matches ev r) (h : Effect w x (answer ev r) y) : Effect w x ev y :=
  ⟨fun i hi => (h.ram i hi).trans (same i hi).symm,h.keep,h.sp,h.df,h.frame⟩

theorem answer_request (req : Request bs w ev ip x) (r : Invocation) :
    Request bs w (answer ev r) ip x :=
  ⟨req.site,req.ram,req.issued,req.rax,req.rdx,req.cf,req.zf,req.df,req.bp,req.base,
    req.limit,req.sp,req.resume,req.outer⟩

structure Run (bs : Bytes) {w : Window} (d : Deep w 248) (ev : Event) (ip : Nat)
    (x y : State) (r : Invocation) : Prop extends Body bs d x y r where
  request : Request bs w ev ip x
  launched : Start bs d x r.start r.initial
  endpoint : CheckedIO.Endpoint bs w ev ip x 0x348 y

/-- The observed C3 memory is exactly the guest's physical return memory,
not just some realization of a response. ADD and POP have no stores. -/
theorem Run.memory (run : Run bs d ev ip x y r) : y.mem = r.final.mem := by
  obtain ⟨_,ret⟩ := run.launched.returned run.interior
  obtain ⟨_,restore,post⟩ := (run.launched.back ret).restore run.launched.verified
  rw [(run.restore.unique restore).2]; exact post.mem

/-- Recover the port's logical guest call by reading the *same* bytes
before dispatch and at the actual return. -/
theorem Run.nested (run : Run bs d ev ip x y r) : Nested bs ev r := by
  refine ⟨?_,?_,run.launched.slot run.request,?_,?_⟩
  · rw [run.window]; exact run.launched.toEntry
  · rw [run.window]; exact run.launched.input run.request
  · rw [run.window,same_env]; exact run.interior
  · intro i hi
    rw [run.window]
    change _ = d.window.word r.final.mem (arena i)
    rw [d.ram_word hi,← run.memory]
    exact (run.endpoint.effect.ram _ (by unfold hostWords; omega)).symm

theorem Run.matches (run : Run bs d ev ip x y r) : Matches ev r := by
  obtain ⟨_,ret⟩ := run.launched.returned run.interior
  refine matches_iff.mpr ⟨?_,run.nested.output⟩
  intro i hi
  have here := run.endpoint.effect.ram i (Nat.lt_trans hi (by decide))
  rw [run.memory] at here
  exact here.symm.trans ((word_eq fun _ hit => run.launched.low ret hi hit).trans
    (run.request.ram _ (Nat.lt_trans hi (by decide))))

/-- Only a comparison on the mapped extent is meaningful. It is both
necessary and sufficient, including for an already chosen caller reply. -/
theorem Body.at_event (body : Body bs d x y r) (req : Request bs w ev ip x) (ok : verify bs = true)
    (stack : Stack w) (cmd : GuestCommand ev) : Run bs d ev ip x y r ↔ Matches ev r := by
  refine ⟨Run.matches,fun same => ?_⟩
  have launch := body.entry req ok cmd
  have effect := same.effect (body.observe req ok cmd).1
  exact ⟨body,req,launch,CheckedIO.endpoint req ok stack (launch.landing req) effect⟩

theorem Start.at_event (h : Start bs d x start a) (req : Request bs w ev ip x) (stack : Stack w)
    (run : LinuxExec.Steps bs w.env start a returnIP b n) (same : Matches ev (invocation d start a n b)) :
    ∃ y, Run bs d ev ip x y (invocation d start a n b) := by
  obtain ⟨y,body,effect,_⟩ := h.finish req run
  exact ⟨y,body,req,h,CheckedIO.endpoint req h.verified stack (h.landing req) (same.effect effect)⟩

theorem Start.complete (h : Start bs d x start a) (req : Request bs w ev ip x) (stack : Stack w)
    (run : LinuxExec.Steps bs w.env start a returnIP b n) :
    let r := invocation d start a n b
    ∃ y, Run bs d (answer ev r) ip x y r :=
  h.at_event (answer_request req _) stack run (fun _ _ => rfl)

end FormLang.Stage2.HostPort.Invoke
