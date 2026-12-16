import FormLang.Sys.KResidentOffer
import FormLang.Sys.KResidentReservation

namespace FormLang.Architecture.ServiceResident.Grant

open Sys.KResident

/-- Each owner's frames retain submission order across resident rounds. -/
theorem owners {input output h bs es u} (s : Session input output h bs es u) (i : Nat) :
    (owned i es).map Entry.frame = (bs.flatMap Batch.submitted).filter fun f => i == f.owner :=
  s.submitted.2 i

end FormLang.Architecture.ServiceResident.Grant
