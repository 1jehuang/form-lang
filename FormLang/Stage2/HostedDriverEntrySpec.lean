import FormLang.Stage2.HostedDriverTable
import FormLang.Stage2.HostedDriverArgvSpec
import FormLang.Stage2.HostedDriverRequest
import FormLang.Stage2.HostedDriverLogCore
import FormLang.Stage2.HostedCompileMounted

/-! The ordinary two-operand invocation at slot 22. The launcher supplies raw
resources, argv and the indicated zero words, not a parsed table. The cut at
`normal` describes the request memory without executing a port command. -/
namespace FormLang.Stage2.HostedDriver.Entry
open ProofInbox (Root)
open ProofInbox.Metadata (Inputs)
open HostPath (Parts)

/-- Both operands, through their first NUL, are in the caller's argv region.
No initial register, exit status, length table or service outcome is assumed. -/
structure Input (e : Inputs) (r : Root) (a : Parts) (x : St) : Prop where
  bounded : HostPort.Bounded x.mem
  text : SelfHost.At x.mem 300000 (Table.codes ++ [0])
  empty : ∀ i, 1000 ≤ i → i < 2000 → x.mem i = 0
  controls : ∀ i, 131 ≤ i → i ≤ 135 → x.mem i = 0
  audit : x.mem 79 = 0
  follow : e.followRoot = true
  argc : x.mem 0 = 3
  src : Operand x.mem (x.mem 2)
  dst : Operand x.mem (x.mem 3)
  root : HostPath.Through x.mem (x.mem 2) e.path
  out : HostPath.Valid x.mem (x.mem 3) 3 a
  valid : r.Valid e.path
  sourceEnd : x.mem 2 + e.path.length < 200000
  targetEnd : x.mem 3 + a.raw.length < 200000

def header (s : St) : Mem := compileRequest s.mem (s.regs R.src)

/-- The mounted compiler input and the live words needed for publication and
reporting all refer to the same request. No reply or later frame is assumed. -/
structure Ready (e : Inputs) (r : Root) (a : Parts) (s : St) : Prop where
  normal : Normal s
  bounded : HostPort.Bounded s.mem
  initial : HostedCompile.Resolve.Initial e r ⟨fun _ => 0,header s⟩
  out : HostPath.Valid (header s) (s.regs R.out) 3 a
  source : LogPath (header s) (s.regs R.src) e.path
  target : LogPath (header s) (s.regs R.out) a.raw
  sourceEnd : s.regs R.src + e.path.length < 200000
  targetEnd : s.regs R.out + a.raw.length < 200000
  sourceNonempty : e.path ≠ []
  targetNonempty : a.raw ≠ []
  static : ∀ i, 3000 ≤ i → i ≤ 3004 → header s i < 256
  elf : LogLiteral (header s) 10
  bytes : LogLiteral (header s) 141
  status : header s 64 = 1

end FormLang.Stage2.HostedDriver.Entry
