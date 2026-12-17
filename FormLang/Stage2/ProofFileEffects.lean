import FormLang.Stage2.ProofFilePublication

/-!
# Interpreting raw register and byte arguments under a local OS contract

A file service selects the mode-3 sequence. This interpreter sees neither
that sequence, the logical events, the requested file and names, nor the
report. Instead it consumes live registers, caller bytes and the observed
post-write contents. Restriction to a single pinned parent and exclusive
stage is essential. Other modes are not interpreted here.
-/
namespace FormLang.Stage2.HostedFile.Journal
open Artifact (Bytes)
open HostPort (Event)
open HostPath (Parts key)
open HostFile (Directory)
open Install (Device)
open HostPort (Window view)
open LinuxExec (State returnIP)
open LinuxSeed (hostWords address imageBase)
open ProofGate.FileSlot (service impl Native Body)

/-- Read precisely the virtual prefix, in byte order. All particular
pointers below are shown to be aligned host words in the mapped arena. -/
def span (w : Window) (x : State) (ptr len : Nat) : Bytes :=
  (List.range len).map (physicalByte w x.mem ((ptr - 268435456) / 8))

def nameAt (w : Window) (x : State) (ptr : Nat) : List Char :=
  key ((span w x ptr 4096).takeWhile (· != 0))

/-- Syscall parameters and the *observed* RAX, not a prediction of success.
The source and destination parent registers are independent here. -/
inductive Effect where
  | create (dir : Nat) (name : List Char) (flags mode rc : Nat)
  | write (fd : Nat) (data : Bytes) (rc : Nat)
  | rename (dir : Nat) (src : List Char) (other : Nat) (dst : List Char) (rc : Nat)
  | unlink (dir : Nat) (name : List Char) (flags rc : Nat)
  | close (fd rc : Nat)
  deriving DecidableEq

def Exchange.effect (w : Window) (s : Exchange) : Option Effect :=
  let r := s.args
  match r.number with
  | 257 => if r.arg3 = 524482 then
      some (.create r.arg1 (nameAt w s.input r.arg2) r.arg3 r.arg4 s.rc) else none
  | 1 => some (.write r.arg1 (span w s.input r.arg2 r.arg3) s.rc)
  | 264 => some (.rename r.arg1 (nameAt w s.input r.arg2) r.arg3 (nameAt w s.input r.arg4) s.rc)
  | 263 => some (.unlink r.arg1 (nameAt w s.input r.arg2) r.arg3 s.rc)
  | 3 => some (.close r.arg1 s.rc)
  | _ => none

def Row.effect (w : Window) (row : Row) := row.syscall.bind (Exchange.effect w)

def label (a : Parts) (wr : WriteReplies) (bs : Bytes) : CloseStep → Effect
  | .change (.create p rc) => .create p (stage a wr) 524482 384 rc
  | .change (.write fd _ rc) => .write fd bs rc
  | .change (.rename p rc) => .rename p (stage a wr) p (target a) rc
  | .change (.unlink p rc) => .unlink p (stage a wr) 0 rc
  | .close fd rc => .close fd rc

/-- Single exclusive temporary file under a pinned directory. A successful
create binds the returned descriptor. A write affects that binding only.
Close consumes the descriptor even if the close failed, an environmental
choice irrelevant to entries if no later write uses it. Name operations
read the actual name arguments, including both names for rename. Their
synchronous, unambiguous effects require a stable non-interfering directory.
This is neither a durability specification nor a concurrent semantics. -/
structure Local where
  entries : Directory
  binding : Option (Nat × List Char)

def Local.apply (f : Device) (state : Local) : Effect → Local
  | .create _ name _ _ rc =>
      if rc ≤ 2147483647 then ⟨put state.entries name (some []),some (rc,name)⟩ else state
  | .write fd _ _ =>
      match state.binding with
      | none => state
      | some (handle,name) => if handle = fd then
          {state with entries := put state.entries name (some f.contents)} else state
  | .rename _ src _ dst rc => if rc = 0 then
      {state with entries := put (put state.entries src none) dst (state.entries src)} else state
  | .unlink _ name _ rc => if rc = 0 then {state with entries := put state.entries name none} else state
  | .close fd _ =>
      match state.binding with
      | none => state
      | some (handle,_) => if handle = fd then {state with binding := none} else state

def localRun (w : Window) (d : Directory) (f : Device) (rs : List Row) :=
  (rs.filterMap (Row.effect w)).foldl (Local.apply f) ⟨d,none⟩

end FormLang.Stage2.HostedFile.Journal
