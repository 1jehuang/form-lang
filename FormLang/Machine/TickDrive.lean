import FormLang.Machine.BareCPU

namespace FormLang.Machine.TickDrive
open Proc Supervisor Session

def running (t : BareCPU.Registers) (x : Native) : BareCPU.Registers :=
  {t with out := ⟨.inside x,t.out.bank,[]⟩}

theorem go {f : File} {env : Nat → Input} {t : BareCPU.Registers} {j n : Nat} {p q : Native}
    (init : t.out.next = .inside p)
    (lo : PhysicalFetch.Before f (fun ip _ => (NativeLayout.raw f).base ≤ ip) n p.1 p.2)
    (success : PhysicalFetch.run f n p.1 p.2 = some q) (pos : 0 < n) :
    BareCPU.run f env j n t = some (running t q) := by
  induction n generalizing t j p with
  | zero => cases pos
  | succ n ih =>
    rw [PhysicalFetch.Before] at lo
    rw [PhysicalFetch.run] at success
    obtain ⟨x,h,tail⟩ := Option.bind_eq_some_iff.mp success
    have first : BareCPU.step f (env j) t = some (running t x) := by
      simp [BareCPU.step,init,BareCPU.call,lo.1,BareCPU.ordinary,h,running]
    rw [BareCPU.run,first,Option.bind_some]
    cases n with
    | zero =>
      have eq : x = q := Option.some.inj tail
      subst q
      rfl
    | succ k =>
      exact ih (t := running t x) (j := j+1) (p := x) rfl (lo.2 _ _ h) tail (Nat.succ_pos _)

theorem trap {f : File} {env : Nat → Input} {t : BareCPU.Registers} {j n pc : Nat}
    {u : CPU} {q : Nat} (init : t.out.next = .inside (pc,u))
    (lo : (NativeLayout.raw f).base ≤ pc)
    (op : (PhysicalFetch.view f u.f.mem).fetch pc = some (.plain .div,q))
    (stop : PhysicalFetch.step f pc u = none) (pos : 0 < n) :
    BareCPU.run f env j n t = some {t with out := ⟨.outside (.divide pc) u.f.mem,t.out.bank,[]⟩} := by
  cases n with
  | zero => cases pos
  | succ n =>
    let fault : BareCPU.Registers := {t with out := ⟨.outside (.divide pc) u.f.mem,t.out.bank,[]⟩}
    have first : BareCPU.step f (env j) t = some fault := by
      simp [BareCPU.step,init,BareCPU.call,lo,BareCPU.ordinary,stop,op,fault]
    have idle (k : Nat) : BareCPU.run f env k n fault = some fault := by
      clear pos
      induction n generalizing k with
      | zero => rfl
      | succ m ih =>
        rw [BareCPU.run]
        exact ih (k+1)
    rw [BareCPU.run,first,Option.bind_some]
    exact idle _

end FormLang.Machine.TickDrive
