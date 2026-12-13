import FormLang.Architecture.PairedImage

open FormLang.Architecture.PairedProcedures

private def symbol : Role → String
  | .dispatch => "form_dispatch"
  | .invoke => "form_invoke"
  | .reset => "form_reset"
  | .account lane op =>
    let suffix := match op with
      | .reserve => "reserve"
      | .dispatch => "dispatch"
      | .finish => "finish"
    s!"kadmission_{lane.toNat}_0_{suffix}"

def main : IO Unit := do
  for role in roles do
    let .ok text := emit role | throw (IO.userError s!"failed lowering {symbol role}")
    IO.println s!"{symbol role} {offset role} {text.size}"
