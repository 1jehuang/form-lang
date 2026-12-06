import FormLang.Experiments.StrictX86Sum

def main : IO Unit := IO.println (String.intercalate " " (FormLang.StrictX86Sum.certifiedBytes.map (toString ·)))
