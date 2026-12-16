import FormLang.Architecture.ServiceResidentScrubLinked

/-! Successful prefixes of the sequential resident projection only. -/
namespace FormLang.Architecture.ServiceResidentBus
open BootByteWalk (Bytes)
open Backend.X64
open ServiceResidentWitnessElf
open ServiceResidentWitnessElf renaming resident → elf
open ServicePilotLiveDecode (bytes)
open ServiceResidentPages (Ready)
open ServiceResidentWipe ServiceResidentWipe.Scrub

theorem coverAt {w pc clean k ie rd j u m} (p : Mapped w pc clean k) (txt : Text m)
    (ran : Scrub.run (ram m) rd j (start pc w.r w.zf w.df ie) = some u) :
    Path rd (start pc w.r w.zf w.df ie) u j ∧
    (∃ xs, (writes elf).reverse = xs ++ u.stores) ∧
    ∃ ys, (reads elf).reverse = ys ++ u.probes := by
  have valid := intact txt Return.wipeCode
  obtain ⟨n,t,r⟩ := report Return.wipeCode valid rd w.r clean
  have path := (p.scan ie rd).trans r.path
  have kept : Intact (ram m) t.stores := by rw [r.done]; exact valid
  obtain ⟨ans,hans⟩ : ∃ ans, observe elf clean (rd (writes elf).reverse) = ans := ⟨_,rfl⟩
  have cuts := last_cut (path.execute kept) (Last.stopped (r.last ans hans))
  obtain ⟨v,eq,_,pre,post⟩ := path.prefix_run kept ((cuts.1 j).mp ⟨u,ran⟩)
  obtain rfl := Option.some.inj (ran.symm.trans eq)
  obtain ⟨stores,⟨ys,probes⟩,_⟩ := post.histories
  obtain ⟨zs,part⟩ := r.part
  exact ⟨pre, r.done ▸ stores, zs ++ ys, by rw [part,probes,List.append_assoc]⟩

theorem cover {w pc clean k ie rd j u} (p : Mapped w pc clean k)
    (ran : Scrub.run (ram (bytes w)) rd j (start pc w.r w.zf w.df ie) = some u) :
    Path rd (start pc w.r w.zf w.df ie) u j ∧
    (∃ xs, (writes elf).reverse = xs ++ u.stores) ∧
    ∃ ys, (reads elf).reverse = ys ++ u.probes :=
  coverAt p p.text ran

#print axioms coverAt
#print axioms cover
end FormLang.Architecture.ServiceResidentBus
