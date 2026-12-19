import FormLang.Machine.BareCPU
import FormLang.Machine.Interior
import FormLang.Machine.FaultSite
import FormLang.Machine.SourceClock

/-! Refinement at source boundaries. A division fault in the native
machine reports the actual faulting RIP, not the PC of the statement's
first operand load. Only this terminal case needs a nonidentity relation. -/
namespace FormLang.Machine.CutPulse
open Proc GateOrigins Supervisor Session Spine

abbrev AtCPU := BareCPU.Registers

def faulted (t : AtCPU) (m : RAM) (ip : Nat) : AtCPU :=
  {t with out := ⟨.outside (.divide ip) m,t.out.bank,[]⟩}

inductive Sync (f : File) (k : Kernel.Image) : AtCPU → AtCPU → Prop where
  | same (t : AtCPU) : Sync f k t t
  | de {t : AtCPU} {d : Site} {ip q : Nat} {m : RAM} :
      d ∈ k.sites → d.pc ≤ ip → ip < d.fall →
      (PhysicalFetch.view f m).fetch ip = some (.plain .div,q) →
      Sync f k (faulted t m d.pc) (faulted t m ip)

variable {i : Inputs} {f : File} {k : Kernel.Image} {sz : Sizes} {top : Nat}
  {x : Out} {d : Site} {p : Native} {j n : Nat} {env : Nat → Input}

private theorem restrict {A B : Nat → CPU → Prop} {ip : Nat} {t : CPU} {m : Nat}
    (pre : PhysicalFetch.Before f A n ip t) (size : m ≤ n) (take : ∀ a u, A a u → B a u) :
    PhysicalFetch.Before f B m ip t := by
  induction m generalizing n ip t with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [PhysicalFetch.Before] at pre ⊢
      exact ⟨take ip t pre.1,fun q u e => ih (pre.2 q u e) (by omega)⟩

theorem block (h : Kernel.Admitted i f k) (sizes : Sized k sz) (sm : Ceiling top)
    (agree : Match f k sz top x p) (loc : At k sz top x (.site d))
    (allow : Spine.Allowed f top x.frame d.stmt) :
    PhysicalFetch.Before f (fun _ u => PhysicalFetch.intact f u.f.mem) d.cost p.1 p.2 ∧
    ∀ n ≤ d.cost, PhysicalFetch.Before f (fun ip _ => (NativeLayout.raw f).base ≤ ip) n p.1 p.2 := by
  have safe := SpineClear.before h sizes sm loc allow agree.agree agree.intact
  have pre := (PhysicalFetch.of_safe agree.intact safe).1
  refine ⟨pre,fun n hn => ?_⟩
  have mem : d ∈ k.sites := loc.valid
  have hit := valid_of_chain h.translated mem
  have pc : p.1 = d.pc := agree.agree.1.trans loc.pc
  rw [pc] at pre ⊢
  refine restrict (Interior.inside (d := d) hit pre) hn ?_
  intro a u atPC
  rw [NativeLayout.layout h]
  exact Nat.le_trans (range_of_chain h.translated mem).1 atPC.1

end FormLang.Machine.CutPulse
