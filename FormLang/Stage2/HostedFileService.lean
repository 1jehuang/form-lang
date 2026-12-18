import FormLang.Stage2.HostedFileResult
import FormLang.Stage2.HostPortContract

/-! The guest's recorded file packets meet the returning-port structural
contract. The local `Allowed` relation describes bounded word responses,
not OS truth, address translation or physical execution of a command. -/
namespace FormLang.Stage2.HostedFile
open HostPort

theorem Allowed.command {e : Event} (ok : Allowed e) : Command e := by
  cases ok with
  | sys s r =>
    change 1 ≤ 4 ∧ 4 ≤ 63 ∧ (4 = 5 ∨ 4 = 6 → _)
    exact ⟨by decide,by decide,fun h => False.elim (by omega)⟩
  | @unpack s dst src n w args _ _ _ _ _ _ width =>
    refine ⟨of_decide_eq_true rfl,of_decide_eq_true rfl,fun _ _ => ?_⟩
    change HostPacking.Width (s.mem 9998)
    exact args.width_eq.symm ▸ width
  | @pack s dst src n w bs args _ _ _ _ _ _ packed =>
    refine ⟨of_decide_eq_true rfl,of_decide_eq_true rfl,fun _ _ => ?_⟩
    change HostPacking.Width (s.mem 9998)
    exact args.width_eq.symm ▸ (HostPacking.pack_exact.mp packed).1

theorem Returned.contract {es : List Event} (ok : Returned es) :
    HostPort.Contract (fun _ => Allowed) es := ⟨ok.dialogue [],fun _ he => (ok _ he).command,ok.replies⟩

theorem Post.contract {m : Mem} {rd : ReadReplies} {wr : WriteReplies} {t : St} {es : List Event}
    (post : Post m rd wr t es) : HostPort.Contract (fun _ => Allowed) es := post.returned.contract

end FormLang.Stage2.HostedFile
