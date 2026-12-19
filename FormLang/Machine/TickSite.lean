import FormLang.Machine.CutPulse
import FormLang.Machine.TickDrive

namespace FormLang.Machine.TickSite
open Proc GateOrigins Supervisor Session Spine CutPulse

variable {i : Inputs} {f : File} {k : Kernel.Image} {sz : Sizes} {top : Nat}
  {x : Out} {d : Site} {p : Native} {t : AtCPU}

/-- The interpreter has no site table. Its first three instructions on a
faulting statement are the two operands and the high-word clear. The next
instruction is the failing DIV; the remaining ticks are quiet. -/
theorem site (h : Kernel.Admitted i f k) (sizes : Sized k sz) (sm : Ceiling top)
    (link : Match f k sz top x p) (loc : At k sz top x (.site d))
    (allow : Spine.Allowed f top x.frame d.stmt) (init : t.out.next = .inside p)
    (env : Nat → Input) (j : Nat) :
    ∃ v, BareCPU.run f env j d.cost t = some v ∧
      Sync f k {t with out := targetAt f k t.saved (env j).sample t.out.bank p (.site d)} v := by
  obtain ⟨pre,lo⟩ := block h sizes sm link loc allow
  cases e : PhysicalFetch.run f d.cost p.1 p.2 with
  | some q =>
    refine ⟨_,TickDrive.go init (lo _ (Nat.le_refl _)) e (positive d.stmt),?_⟩
    rw [targetAt,e]
    exact .same _
  | none =>
    rw [targetAt,e]
    have start : p.1 = d.pc := link.agree.1.trans loc.pc
    have mem : d ∈ k.sites := loc.valid
    rw [start] at pre e
    obtain ⟨ip,u,q,small,first,left,right,frame,_,hit,bad⟩ :=
      FaultSite.fault (valid_of_chain h.translated mem) pre e
    have bot : (NativeLayout.raw f).base ≤ ip := by
      rw [NativeLayout.layout h]
      exact Nat.le_trans (range_of_chain h.translated mem).1 left
    rw [← start] at first
    have run := TickDrive.go (env := env) (j := j) init (lo 3 (by omega)) first (by decide)
    have trap := TickDrive.trap (env := env) (j := j+3) (t := TickDrive.running t (ip,u))
      (n := d.cost-3) rfl bot hit bad (by omega)
    refine ⟨faulted t u.f.mem ip,?_,?_⟩
    · rw [← Nat.add_sub_of_le (Nat.le_of_lt small),BareCPU.add,run,Option.bind_some]
      exact trap
    · rw [start,← frame]
      exact .de (t := t) mem left right hit

end FormLang.Machine.TickSite
