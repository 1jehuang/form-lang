import FormLang.Architecture.ServicePlatformPortTrace

/-! Success under independently chosen world inputs. The second world only
needs to pass the static checks and give the same ready bit at consumed indices. -/
namespace FormLang.Architecture.ServicePlatformPortMatch
open ServicePlatformOnline (meter sound)
open ServicePlatformBootRun (World)
open Backend.X64ShippedImage (shipped)
open ServicePlatformSerialCount (hits)
open BootSerialReturn (thre)

/-- The non-serial admission predicates of the metered template. -/
def admitted (w : World) : Prop :=
  w.file = shipped ∧ ServiceModeSwitch.Ready w.mode ∧ w.s.length = 782

def agrees (w z : World) (n : Nat) : Prop :=
  ∀ i, i < n → (thre (z.lsr i) ↔ thre (w.lsr i))

variable {w z : World} {fuel left : Nat} {u : BootSerialReturn.S} {rs : List Hardware.ServiceDma.Reply}

theorem valid (a : meter w fuel = some ((u,rs),left)) : admitted w := by
  obtain ⟨file,mode,len,_⟩ := (ServicePlatformTemplateRun.accepted w _).mp
    (Option.isSome_of_eq_some (ServicePlatformOnline.exact.mp a).1)
  exact ⟨file,mode,len⟩

private theorem sameHits {n} (bits : agrees w z n) : hits z.lsr n = hits w.lsr n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have pre := ih (fun i hi => bits i (Nat.lt_succ_of_lt hi))
    have atEnd := bits n (Nat.lt_succ_self n)
    simp only [hits,List.range_succ,List.filter_append,List.length_append] at pre ⊢
    rw [pre]
    simp only [List.filter_cons, List.filter_nil, atEnd]

/-- The unconsumed tail can be arbitrary, even if the fuel has slack. This
compares the actual UART log, not a reconstructed successful byte string. -/
theorem move (a : meter w fuel = some ((u,rs),left)) (vld : admitted z)
    (bits : agrees w z u.reads) :
    ∃ v qs, meter z fuel = some ((v,qs),left) ∧ u.reads = v.reads ∧ u.log = v.log := by
  obtain ⟨c,cost,_⟩ := sound a
  have counted := c.complete.first.1
  dsimp only [ServicePlatformTemplateRun.patch] at counted
  have total := (sameHits bits).trans counted
  have yes := (ServicePlatformTemplateRun.accepted z u.reads).mpr
    ⟨vld.1,vld.2.1,vld.2.2,Nat.le_of_eq total.symm⟩
  obtain ⟨⟨v,qs⟩,run⟩ := Option.isSome_iff_exists.mp yes
  have cap := (ServicePlatformTemplateRun.sound run).complete.fits
  have b := ServicePlatformOnline.cutoff run fuel
  rw [ite_eq_left (show 28529 + 3*v.reads ≤ fuel by omega)] at b
  obtain ⟨rd,log⟩ := ServicePlatformPortTrace.same a b bits
  have rest : fuel - (28529 + 3*v.reads) = left := by omega
  rw [rest] at b
  exact ⟨v,qs,b,rd,log⟩

#print axioms valid
#print axioms move
end FormLang.Architecture.ServicePlatformPortMatch
