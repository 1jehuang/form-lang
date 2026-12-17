import FormLang.Stage2.LinuxStartCommand

/-!
# The Linux command at an incomplete proof audit

Stop at entry to slot 21. The driver and compiler use the actual nested
stacks, and every earlier compiler service runs on its caller's machine.
Neither the proof service nor the compiler is required to return.
-/
namespace FormLang.Stage2.LinuxStart
open Artifact (Bytes)
open LinuxExec (State)
open HostPort (Window Stack Deep Event Mapped push)
open HostedDriver (Build Launch requestState)

/-- The decoded CALL and the selected host entry. Changing the unobserved
reply changes neither the dispatch state nor the entered CPU. -/
structure HostCall (bs : Bytes) {w : Window} (d : Deep w 256) (cmd : Nat) (m : Nat → Nat)
    (ip : Nat) (caller : State) (target : Nat) (entered : State) : Prop where
  call : ∃ disp, HostPort.fetchCall bs (ip+31) = some disp ∧
    HostPort.call w.env (ip+31) caller disp = some (0x180,push w ip caller)
  start : ∀ reply, HostPort.Nested.Start bs d ⟨cmd,m,reply⟩ ip (push w ip caller) target entered

variable {bs : Bytes} {w : Window} {cmd ip target : Nat} {m : Nat → Nat}
  {caller entered : State} {d : Deep w 256}

theorem HostCall.abi (h : HostCall bs d cmd m ip caller target entered) :
    (push w ip caller |>.reg .rax).toNat = 9999 ∧ (push w ip caller |>.reg .rdx).toNat = cmd ∧
    Mapped w (push w ip caller).mem m ∧ Mapped d.host entered.mem m := by
  have a := h.start m
  exact ⟨a.request.rax,a.request.rdx,a.request.ram,a.mapped⟩

/-- The final zero reply is used only to lower the named store. The
provider covers `es` alone. Discard the logical suffix at that CALL. -/
private theorem issue {n id pc : Nat} {p q : List (NamedControl.Cmd n)} {a : State}
    {init : Isa.MSt} {t : NamedScalar.State n} {es : List Event}
    {service : HostPort.Service} {body : HostPort.Implementation}
    (valid : NamedControl.Valid p) (machine : HostPort.Installed bs id pc (NamedControl.render p))
    (stack : Stack w) (d : Deep w 256) (rel : HostPort.Rel w a init a)
    (path : HostPort.SafePath p p (NamedScalar.view n init) q t (es ++ [⟨cmd,m,fun _ => 0⟩]))
    (events : HostPort.Fragment service [] es) (provide : HostPort.Provides bs w body [] es)
    (lo : 20 ≤ cmd) (hi : cmd ≤ 43) :
    ∃ ip caller target entered,
      HostPort.Realized bs w service body [] pc a (ip+31) caller es ∧
      HostCall bs d cmd m ip caller target entered := by
  have replies : HostPort.Replies (es ++ [⟨cmd,m,fun _ => 0⟩]) := by
    refine List.forall_mem_append.mpr ⟨events.replies,?_⟩
    intro ev hit
    obtain rfl := List.mem_singleton.mp hit
    exact fun _ _ _ => show 0 < 2^64 by decide
  obtain ⟨_,_,trace,_⟩ := path.simulate valid ⟨[],rfl⟩ (s := init) rfl (rel.fits valid.homes) replies
  have zero : (NamedControl.offset p p : Int) = 0 := by simp [NamedControl.offset]
  rw [zero] at trace
  obtain ⟨_,_,x,before,_,_,req,call,_⟩ := (machine.issue stack trace rel events provide).call
  obtain ⟨start,b,entry⟩ := req.host_start machine.verified d lo hi
  exact ⟨_,x,start,b,before,call,entry.reply⟩

variable {j : Build} {prog : Bytes} {x y z a b : State} {pc start : Nat}
  {s : HostedDriver.St} {u : HostedCompile.St} {es : List Event}

/-- There are no earlier driver events. The path to this CALL consists
solely of the driver's fetched instructions. -/
theorem Driver.Start.compiler (run : Start j.seed d z pc a) (launch : Launch j (initial w z) s)
    (e : Deep d.host 256) :
    ∃ ip caller start b n, LinuxExec.Steps j.seed d.host.env pc a (ip+31) caller n ∧
      HostCall j.seed e 23 (requestState s).mem ip caller start b := by
  have src := HostedDriver.verified_code run.verified
  have path := launch.path.silentThen (HostedDriver.normal_compile s launch.ready.normal (fun _ => 0))
  have empty : HostPort.Fragment (fun _ _ => False) [] [] :=
    ⟨.nil,by simp,by simp [HostPort.Replies]⟩
  have none : HostPort.Provides j.seed d.host (fun _ _ _ _ _ _ => False) [] [] := by
    intro pre ev post eq; simp at eq
  obtain ⟨ip,caller,start,b,before,call⟩ := issue (cmd := 23) (m := (requestState s).mem)
    (es := []) src.1.valid (run.install src.2) run.stack e run.rel path empty none (by decide) (by decide)
  cases before with
  | silent steps => exact ⟨ip,caller,start,b,_,steps,call⟩

end FormLang.Stage2.LinuxStart
