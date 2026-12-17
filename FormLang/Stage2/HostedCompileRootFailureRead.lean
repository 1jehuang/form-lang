import FormLang.Stage2.HostedCompileNestedFile

namespace FormLang.Stage2.HostedCompile.Resolve
open ProofInbox (Directory Path ReadCall observations)
open ProofInbox.Metadata (Inputs)
open ProofGate.Ingress (Page)

/-- A mounted read that supplied no usable source. The nested file call
may itself have succeeded, for example on an empty file or a NUL byte. -/
structure BadRead (e : Inputs) (world : Directory) (q : Path) (ev : Event) : Prop where
  command : ev.command = 20
  request : ∃ (g : Page) (d n : Nat), ReadCall (observations e.env) e.path q d n ∧
    HostedFile.Ingress.Request g e q d n ev.before ∧
    HostedFile.Ingress.Result e world q d n ev.after ∧
    ProofInbox.source (observations e.env) q d n = none
  nested : ∃ wr f es,
    HostedCompile.FileCall ev (HostedFile.Ingress.canonical (e.packet q)) wr f es

end FormLang.Stage2.HostedCompile.Resolve
