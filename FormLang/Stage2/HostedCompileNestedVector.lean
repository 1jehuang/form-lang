import FormLang.Stage2.HostedCompileVector
import FormLang.Stage2.HostedCompileNestedVectorBank
import FormLang.Stage2.HostPortNested

/-!
# The compiler's slot 37 call on its actual nested translation

Replay the SIMD invocation from the dispatcher's cleared homes and the
request RAM. Every store bypasses dispatch. The lower half of the reply
is obtained from the checked trace and the upper half from the physical
frame. Neither the original bank nor any unmapped word must agree.

`Nested.Run` includes the fetched inner RET, launcher epilogue and caller
endpoint. The immutable RX, stable RAM and stack isolation assumptions of
`HostPort.Nested` still apply. No inner service provider is required.
-/
namespace FormLang.Stage2.HostedCompile.VectorCall
open Artifact (Bytes)
open LinuxExec (State)
open LinuxSeed (guestWords hostWords verify)
open HostPort (Window Request Stack Deep Service Implementation)
open SimdGuest.Host.Witness (window)

variable {seed : Bytes} {ev : Event} {w : Window} {ip : Nat} {x : State}

/-- The original SIMD RET preserves the compiler's entire upper arena. -/
theorem upper (call : VectorCall seed ev) (i : Nat) (hi : i < guestWords) :
    ev.after (guestWords+i) = ev.before (guestWords+i) := by
  obtain ⟨a,b,mapped,run,reply⟩ := call.invocation
  rw [reply,HostPort.view_upper,run.upper i hi,← HostPort.view_upper window a i]
  exact mapped _ (by unfold guestWords hostWords at *; omega)

/-- The actual invocation determines a port-free checked path at the
nested logical entry, with agreement at *all* mapped response words. -/
theorem trace (call : VectorCall seed ev) (ok : verify seed = true) :
    ∃ t, HostPort.Trace true SimdGuest.program.code 0 (HostPort.Nested.input ev)
      SimdGuest.program.code.length t [] ∧ ∀ i, i < hostWords → ev.after i = t.mem i := by
  obtain ⟨a,b,mapped,run,reply⟩ := call.invocation
  obtain ⟨_,_,_,_,_,path,_,ret,_⟩ := run.execution
  have low : ProofDriver.Same (HostPort.view window a).mem ev.before :=
    fun i hi => mapped i (Nat.lt_trans hi (by decide))
  obtain ⟨t,replay,ram,frame⟩ := Bank.fresh path (SimdGuest.safe_of_entry ok run.entry) low
  refine ⟨t,replay,?_⟩
  intro i hi
  by_cases lo : i < guestWords
  · rw [reply]; exact (ret.ram i lo).trans (ram i lo)
  rw [frame i (Nat.le_of_not_gt lo)]
  obtain ⟨j,hj,rfl⟩ : ∃ j, j < guestWords ∧ i = guestWords+j := by
    exact ⟨i-guestWords,by unfold guestWords hostWords at *; omega,by omega⟩
  exact call.upper j hj

/-- The inner dialogue is empty, so the result holds for any service and
implementation, including ones that refuse every request. -/
theorem nestedWith (call : VectorCall seed ev) (req : Request seed w ev ip x)
    (ok : verify seed = true) (stack : Stack w) (d : Deep w 256) (iso : HostPort.Nested.Isolated w)
    (service : Service) (body : Implementation) :
    ∃ y start a b, HostPort.Nested.Run seed d ev ip x y service body [] start a b := by
  have cmd := call.command
  obtain ⟨start,a,launch⟩ := req.host_start ok d (by omega) (by omega)
  have get := (SimdGuest.verified_code ok).2
  rw [← cmd] at get
  obtain ⟨t,path,same⟩ := call.trace ok
  have contract : HostPort.Contract service [] := ⟨.nil,by simp,by simp [HostPort.Replies]⟩
  have provide : HostPort.Provides seed d.host body [] [] := by
    intro pre e post eq
    cases pre <;> cases eq
  obtain ⟨b,y,run⟩ := launch.trace stack iso get path contract provide same
  exact ⟨y,start,a,b,run⟩

theorem nested (call : VectorCall seed ev) (req : Request seed w ev ip x)
    (ok : verify seed = true) (stack : Stack w) (d : Deep w 256) (iso : HostPort.Nested.Isolated w) :
    ∃ y service body start a b, HostPort.Nested.Run seed d ev ip x y service body [] start a b := by
  obtain ⟨y,start,a,b,run⟩ := call.nestedWith req ok stack d iso (fun _ _ => False)
    (fun _ _ _ _ _ _ => False)
  exact ⟨y,_,_,start,a,b,run⟩

theorem endpoint (call : VectorCall seed ev) (req : Request seed w ev ip x)
    (ok : verify seed = true) (stack : Stack w) (d : Deep w 256) (iso : HostPort.Nested.Isolated w) :
    ∃ y, HostPort.CheckedIO.Endpoint seed w ev ip x 0x348 y := by
  obtain ⟨y,_,_,_,_,_,run⟩ := call.nested req ok stack d iso
  exact ⟨y,run.endpoint⟩

end FormLang.Stage2.HostedCompile.VectorCall
