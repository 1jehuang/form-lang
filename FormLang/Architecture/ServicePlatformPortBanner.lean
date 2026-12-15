import FormLang.Architecture.ServicePlatformDone

/-! The exact OUT cut determines the entire banner history, not just its bytes. -/
namespace FormLang.Architecture.ServicePlatformPortBanner
open Backend.X64ShippedAccept
open BootSerialReturn (Within)
open ServicePlatformDoneLive (start)
open ServicePlatformPortOrder (Ordered)

theorem ordered {B lsr j r u} {p : ServiceRun.Pair staged B lsr}
    (d : ServicePlatformDone.Report p j r u) (w : Within B lsr)
    (ready : ServicePlatformDoneEntry.Ready (start r).x)
    (link : ServicePlatformFinalText.Linked (ServicePlatformInitBytes.byte (start r).x))
    (pc : (start r).pc = 0x101044) (ord : Ordered lsr (start r).reads (start r).log) :
    ∃ es, Ordered lsr u.reads es ∧ u.log = es ++ [.wr 0xf4 16] := by
  have init := (d.before 0 (Nat.lt_of_lt_of_le (by decide) d.bounds.1) _ (.refl _)).1
  obtain ⟨m,n,pre,ip,bx,live,_,_,_,_,order⟩ :=
    ServicePlatformDoneLoop.banner_ordered w ⟨ready,link,init⟩ pc
  obtain ⟨v,_,path,stop,log,rd,_⟩ := ServicePlatformDoneExit.exit lsr live ip bx
  have done : ServicePlatformDoneStop.attempt lsr (n+2) (start r) = some v := by
    simp [ServicePlatformDoneStop.attempt, (pre.append path).exec, guard, stop, log]
  rw [d.exact] at done
  split at done
  · cases Option.some.inj done
    exact ⟨m.log, rd.symm ▸ order ord, log⟩
  · contradiction

#print axioms ordered
end FormLang.Architecture.ServicePlatformPortBanner
