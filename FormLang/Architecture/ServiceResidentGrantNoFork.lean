import FormLang.Architecture.ServiceResidentRawUnique

namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident ServiceResidentWitnessElf

private theorem forced_rx {d pre tail} {u : Traffic.Op} (rx : u.transmit = false)
    (h : Raw.Follows d 0 (pre ++ u :: tail)) :
    u.byte = d (Traffic.stream false pre).length := by
  unfold Raw.Follows at h
  rw [Traffic.stream_append] at h
  have atByte := congrArg (fun bs : Bytes => bs[(Traffic.stream false pre).length]?) h
  simpa [List.getElem?_append_right, Raw.window, Traffic.stream, rx] using atByte

/-- A prefix consistent with the input tape cannot cross a divergent RX. -/
theorem follows_prefix {d a b xs p q} (plan : Raw.Compare a p b q)
    (cover : Raw.Follows d 0 b) (read : Raw.Follows d 0 xs)
    (cut : ∃ tail, a = xs ++ tail) : ∃ tail, b = xs ++ tail := by
  rcases plan with ⟨rfl,_⟩ | ⟨pre,u,v,l,r,rfl,rfl,_,ru,rv,ne⟩
  · exact cut
  obtain ⟨tail,eq⟩ := cut
  rcases List.append_eq_append_iff.mp eq.symm with ⟨rest,rfl,_⟩ | ⟨rest,rfl,h⟩
  · exact ⟨rest ++ v :: r,List.append_assoc ..⟩
  cases rest with
  | nil => exact ⟨v :: r,by rw [List.append_nil]⟩
  | cons w ws =>
    cases (List.cons.inj h).1
    exact (ne ((forced_rx ru read).trans (forced_rx rv cover).symm)).elim

#print axioms follows_prefix
end FormLang.Architecture.ServiceResident.Grant
