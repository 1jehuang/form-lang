import FormLang.Stage2.HostedProofOutput
import FormLang.Stage2.HostPortWindow

/-! The three unsigned comparisons made by the print handler. The public
slot-21 `Print` relation is not strengthened: the span, nonempty count and
byte sizes are separate goals derived from the reporting path. -/
namespace FormLang.Stage2.HostPort.Print
open LinuxSeed (hostWords)
open ProofJobs (Cells)

structure Span (a n : Nat) : Prop where
  cap : n ≤ 0x20000
  start : a < hostWords
  limit : a + n ≤ hostWords

structure Bounds (a : Nat) (data : Cells) : Prop extends Span a data.length where
  positive : 0 < data.length
  bytes : ∀ v ∈ data, v < 256

/-- The second descriptor (command 3) is admitted by the same code, even
though slot 21 uses only descriptor 1 (command 2). -/
structure Packet (a : Nat) (data : Cells) (ev : Event) : Prop where
  command : ev.command = 2 ∨ ev.command = 3
  addr : ev.before 9996 = a
  len : ev.before 9997 = data.length
  dataAt : SelfHost.At ev.before a data
  after : ev.after = ev.before

theorem packet {a data ev} (cmd : HostedProof.Print a data ev) : Packet a data ev :=
  ⟨.inl cmd.command,cmd.addr,cmd.len,cmd.data,cmd.after⟩

end FormLang.Stage2.HostPort.Print
