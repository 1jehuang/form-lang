import FormLang.Architecture.ServiceResidentInvoice

/- Development calibration only, using the complete public wire capture.
   Both files are inputs. Print the five counters in count.c order or fail. -/
open FormLang.Architecture.ServiceResident

def main : List String → IO Unit
  | [input, output] => do
    let rx ← IO.FS.readBinFile input
    let tx ← IO.FS.readBinFile output
    let some b := invoice rx.data.toList tx.data.toList
      | throw <| IO.userError "invalid resident transcript or reply"
    IO.println s!"{b.ready} {b.stage} {b.scrub} {b.invoke} {b.wrapper}"
  | _ => throw <| IO.userError "usage: Invoice.lean TO_GUEST FROM_GUEST"
