import FormLang.Stage2.HostedCompileMounted
import FormLang.Stage2.HostedCompileRootFailureRead

/-! A rejected root stops slot 23 before resolution. The file reply is
the actual memory inspected by the compiler, including for an empty file
or an embedded NUL in a successful transfer. -/
namespace FormLang.Stage2.HostedCompile.Resolve
open ProofInbox (Directory Root ReadCall observations)
open ProofInbox.Metadata (Inputs)
open ProofGate.Ingress (Page)
open HostedFile (WriteReplies)

variable {e : Inputs} {world : Directory} {r : Root} {s : St}

private theorem haltMemory (t : St) :
    (RootCopy.haltState t).mem = Isa.upd t.mem 75 (if t.mem 50005 = 1 then 21 else 64) := by
  unfold RootCopy.haltState
  by_cases pass : t.mem 50005 = 1
  · rw [ite_eq_right (fun miss => miss pass),ite_eq_left pass]
    split <;> rfl
  · rw [ite_eq_left pass,ite_eq_right pass]
    rfl

/-- The one slot 20 event determines the diagnosis. A failed service
reports 64, whereas the compiler's empty and NUL checks report 21.
No further memory except the diagnostic word is changed after the call. -/
theorem rootFailureExact (page : Page) (wr : WriteReplies) (mount : Mounted e world)
    (initial : Initial e r s)
    (failed : ProofInbox.source (observations e.env) e.path 3500000 131072 = none) :
    ∃ z ev, Run B.entry s B.halt z [ev] ∧ Arguments s z ∧ BadRead e world e.path ev ∧
      RootCopy.Failed ev.after ∧ z.mem = Isa.upd ev.after 75 (if ev.after 50005 = 1 then 21 else 64) := by
  let g := {page with root := s.mem 70}
  have call : ReadCall (observations e.env) e.path e.path 3500000 131072 := .root initial.valid
  obtain ⟨f,es,service,receipt⟩ := Entry.mounted s initial.toInput g rfl initial.follow mount.honest
    (mount.fits call) (fun _ => 0) wr
  have bad : RootCopy.received f.mem = none := receipt.source.symm.trans failed
  refine ⟨_,_,RootCopy.served_reject service bad,?_,
    ⟨rfl,⟨g,3500000,131072,call,Entry.ingress g initial.toInput rfl initial.follow,receipt,failed⟩,
      wr,f,es,rfl,service.file,service.post,rfl⟩,RootCopy.received_none.mp bad,haltMemory _⟩
  intro i cell
  unfold DriverWord at cell
  rw [haltMemory,Isa.upd,ite_eq_right (show i ≠ 75 by omega)]
  have caller : HostedFile.Caller i := by constructor <;> omega
  exact (service.frame i caller (.inl (by omega))).trans
    (Entry.before_frame _ i ⟨by omega,by omega,by omega⟩ (by omega) (by omega))

theorem rootFailure (page : Page) (wr : WriteReplies) (mount : Mounted e world)
    (initial : Initial e r s)
    (failed : ProofInbox.source (observations e.env) e.path 3500000 131072 = none) :
    ∃ z ev, Run B.entry s B.halt z [ev] ∧ Arguments s z ∧
      (z.mem 75 = 64 ∨ z.mem 75 = 21) ∧ BadRead e world e.path ev := by
  obtain ⟨z,ev,run,args,read,_,mem⟩ := rootFailureExact page wr mount initial failed
  refine ⟨z,ev,run,args,?_,read⟩
  rw [mem,Isa.upd,ite_eq_left rfl]
  split <;> simp

end FormLang.Stage2.HostedCompile.Resolve
