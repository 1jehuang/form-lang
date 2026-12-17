import FormLang.Architecture.ServiceResidentAnswerDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)

theorem ready {ram f nonce n s t fs x e y w b j}
    (d : Issue.Settled ram f nonce n s t fs x e y w b j) : Ready b e := by
  obtain ⟨_, _, delivery⟩ := d.projected
  refine ⟨d.origin.code.keep (fun a lo _ => d.post.slots a (by omega)),
    d.caller.2.2.1.trans delivery.index, d.issue.parsed.row.owner, ?_⟩
  have service := d.service
  have reply := d.issue.result
  have flag := d.issue.flag
  generalize Issue.choice x e = decision at service reply
  generalize e.response = response at service ⊢
  cases service with
  | reject | cancel => exact reply
  | invoke _ _ done =>
    rw [Guest.Low.Wrapper.response]
    rcases done.canonical with ⟨ax, dx⟩ | ⟨ax, bound⟩
    · rw [ite_eq_right (by omega)]
      exact ⟨ax, dx, done.extra.trans (by rw [flag])⟩
    · rw [ite_eq_left ax]
      exact ⟨ax, (Nat.mod_eq_of_lt bound).symm⟩

#print axioms ready

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
