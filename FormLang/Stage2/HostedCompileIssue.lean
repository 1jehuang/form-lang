import FormLang.Stage2.HostedCompilePhysical

/-!
# The first outer service actually reached after the module split

The local stretch includes all resets and fetched assembly/compilation
calls. Its next CALL reaches the real dispatch instruction at 0x180 with
either a vector command, or the final proof command on the scalar path.
The suffix is lowered at the actual branch target, not as another program.
-/
namespace FormLang.Stage2.HostedCompile
open SelfHost SelfHost.Stage1 ProofGate
open ProofDriver (RAM)
open Artifact (Bytes)
open HostPort (Fits)
open ProofSource (Plan)
open TermQuote (Snapshot)

variable {seed file : Bytes} {files : Files} {p : Plan} {snap : Snapshot} {s t u z : St}
  {g : RAM} {e : Event} {es fs : List Event} {ws cs : List Nat} {fuel : Nat}
open HostPort (Window Stack Deep Rel Trace Installed Realized)
open LinuxExec (State place returnIP)
open NamedControl (Here offset)
open NamedScalar (view)

variable {initial x y : State} {a b : Isa.MSt} {w : Window} {q r : Code} {start : Nat}

open HostPort (Issued)

/-- The caller has already run the command store and reached the CALL
site. The service's isolated execution and this entry are deliberately
not identified unless a physical host-to-host bridge has been proved. -/
def RequestAt (seed : Bytes) (w : Window) (initial x : State) (q r : Code) (t : St)
    (pre : List Event) (e : Event) (fs : List Event) : Prop :=
  ∃ start b, Installed seed 23 start program.code ∧ view 23 b = t ∧
    Issued seed w (fun _ => Local seed) (fun _ => Body seed w) [] initial program.code start
      (pc q) x (pc r) b pre e fs

theorem Locals.issue (calls : Locals seed es) (ok : LinuxSeed.verify seed = true)
    (path : Run q s r t (es ++ e :: fs)) (reply : HostPort.Replies (es ++ e :: fs))
    (stack : Stack w) (deep : Deep w 248) (here : Here B.entry q)
    (rel : Rel w initial a x) (rep : view 23 a = s) : RequestAt seed w initial x q r t es e fs := by
  have fit : Fits s := rep ▸ rel.fits (by decide : 23 ≤ 26)
  obtain ⟨_,b,trace,last⟩ := path.lower_at ok here rep fit reply
  obtain ⟨_,machine⟩ := HostPort.installed ok (by decide : 20 ≤ 23) (verified_code ok).2
  exact ⟨_,b,machine,last,machine.issue stack trace rel calls.contract.fragment (calls.provide ok stack deep)⟩

theorem Checked.issued (h : Checked seed fuel files p s z es e snap file) (ok : LinuxSeed.verify seed = true)
    (stack : Stack w) (deep : Deep w 248) (rel : Rel w initial a x) (rep : view 23 a = s) :
    Driver seed fuel e ∧
    (RequestAt seed w initial x B.after_242 B.halt z es e [] ∨
      ∃ pre v, es = pre ++ [v] ∧ VectorCall seed v ∧
        RequestAt seed w initial x B.after_242 B.halt z pre v [e]) := by
  obtain ⟨_,b,j⟩ := h.chain
  refine ⟨j.driver,?_⟩
  obtain ⟨_,_,_,_,pre,_,c,tail,_,rfl⟩ := b.chain
  have path := h.path
  have replies := h.replies
  cases tail with
  | scalar =>
    rw [List.append_nil] at path replies ⊢
    exact .inl (c.calls.issue ok path replies stack deep module_here rel rep)
  | @vector v call =>
    rw [List.append_assoc,List.singleton_append] at path replies
    exact .inr ⟨pre,v,rfl,call,c.calls.issue ok path replies stack deep module_here rel rep⟩

/-- An incomplete driver audit does not block execution of earlier local
commands. Without SIMD, the path reaches the actual command-21 store site
without sending that command. -/
theorem Unmeasured.prefix (h : Unmeasured seed fuel files p s z es snap file) (ok : LinuxSeed.verify seed = true)
    (stack : Stack w) (deep : Deep w 248) (rel : Rel w initial a x) (rep : view 23 a = s) :
    (∃ start b y, Installed seed 23 start program.code ∧
      Physical seed w (place start (pc B.after_242)) x (place start (pc B.before_487)) y es ∧
      Rel w initial b y ∧ view 23 b = z) ∨
    ∃ pre v, es = pre ++ [v] ∧ VectorCall seed v ∧
      RequestAt seed w initial x B.after_242 B.before_487 z pre v [] := by
  obtain ⟨_,b,_,_⟩ := h.chain
  obtain ⟨_,_,_,_,pre,_,c,tail,_,rfl⟩ := b.chain
  have path := h.path
  have replies := b.replies
  cases tail with
  | scalar =>
    rw [List.append_nil] at path ⊢
    obtain ⟨_,machine⟩ := HostPort.installed ok (by decide : 20 ≤ 23) (verified_code ok).2
    obtain ⟨_,_,run,last,out⟩ := c.calls.execute path machine stack deep module_here rel rep
    exact .inl ⟨_,_,_,machine,run,last,out⟩
  | @vector v call =>
    exact .inr ⟨pre,v,rfl,call,c.calls.issue ok path replies stack deep module_here rel rep⟩

end FormLang.Stage2.HostedCompile
