import FormLang.Machine.LocalRank
import FormLang.Machine.RecordKeep

namespace FormLang.Machine.RankPort
open Proc GateOrigins Spine DepthData DepthGraph StackBound Supervisor LocalRank

private theorem popped {i f k sz top q} {g : Frame} {m : RAM}
    (h : Kernel.Admitted i f k) (fit : Sized k sz) (sm : Ceiling top)
    (inc : Incoming k sz top g q) (p : Pending k g)
    (same : Same g.sp.toNat top g.mem m) (v : Option Word) :
    Here k (pop {g with mem := m} v) := by
  obtain ⟨_,hi,back⟩ := inc
  have tail : Same (g.sp+8).toNat top g.mem m := by
    intro a l
    have bound := sm.small
    simp only [UInt64.toNat_add,UInt64.toNat_ofNat] at l
    exact same a (by omega)
  apply LocalRank.resume h (sz := sz) (top := top) (q := q)
  · change Back k sz top m g.bp (g.sp+8) (readLE m g.sp 8).toNat q
    rw [same.read sm (Nat.le_refl _) hi]
    exact back.keep sm tail
  · change Records k m g.bp (readLE m g.sp 8).toNat
    rw [same.read sm (Nat.le_refl _) hi]
    exact RecordKeep.keep h fit sm back p tail

theorem step {i f k sz top} {x y : Out} {o : Primitives.Op}
    (h : Kernel.Admitted i f k) (fit : Sized k sz) (sm : Ceiling top)
    (loc : At k sz top x (.port o)) (allow : AllowedPort f top x o)
    (p : Needs k x.frame (.port o)) (e : Sample) (b : Ports.Bank)
    (ret : (sourceAt k e b x (.port o)).next = .inside y) : Here k y := by
  have inc : Incoming k sz top x.frame (o.pc k.raw) := loc.frame
  cases ac : (Ports.eval b e.device (Ports.canonical x) o).action with
  | ret v =>
    simp [sourceAt,port,ac] at ret
    subst y
    exact popped h fit sm inc p (fun a l u =>
      PortEffects.frame _ _ _ _ _ (allow.1 a (.inl ⟨l,u⟩))) v
  | stop => simp [sourceAt,port,ac] at ret
  | enter a =>
    simp only [sourceAt,port,ac,release] at ret
    split at ret <;> contradiction
  | idle =>
    simp only [sourceAt,port,ac,idling] at ret
    split at ret <;> try contradiction
    have idle := ReturnIface.idle_spec ac
    subst o
    cases ret
    exact popped h fit sm inc p (SpineIdle.keep h sm (g := x.frame) inc
      (allow.2.1 rfl) e.snapshot e.flags).1 none

end FormLang.Machine.RankPort
