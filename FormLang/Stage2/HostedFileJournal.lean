import FormLang.Stage2.HostedFileInstall

/-!
# Name and data mutations in a regular publication

This is a projection of the actual slot-20 events, not a second publisher.
It uses syscall numbers, arguments and returned word 9987, not the service
report. The pinned parent and stable bindings of created descriptor and
stage name are OS conditions. In a synchronous local directory an exclusive
create creates an empty inode, the one write leaves the observed contents
(even on a transfer error), unlink and rename are atomic, and failed name
operations have no effect. Other operations do not change entries. These
rules are not claims about asynchronous failure, races or crash durability.
-/
namespace FormLang.Stage2.HostedFile.Journal
open Artifact (Bytes)
open HostPort (Event)
open HostPath (Parts key)
open HostFile (Directory)
open Install (Device)

inductive Mutation where
  | create (parent rc : Nat)
  | write (fd size rc : Nat)
  | unlink (parent rc : Nat)
  | rename (parent rc : Nat)
  deriving DecidableEq

def packet (e : Event) : Option Mutation :=
  if e.command ≠ 4 then none else
  let m := e.before
  let rc := e.after 9987
  match m 9980 with
  | 257 => if m 9982 = LinuxPort.addr 53000 then some (.create (m 9981) rc) else none
  | 1 => some (.write (m 9981) (m 9983) rc)
  | 263 => some (.unlink (m 9981) rc)
  | 264 | 316 => some (.rename (m 9981) rc)
  | _ => none

def mutation : Action → Option Mutation
  | .meta (.create p) r => some (.create p r.rc)
  | .io .write fd n r => some (.write fd n r.rc)
  | .meta (.unlink p) r => some (.unlink p r.rc)
  | .meta (.rename p _) r => some (.rename p r.rc)
  | _ => none

def creating (o : OpenReplies) := Write.named 3 o && o.random.rc == 16

def moving (bs : Bytes) (w : WriteReplies) :=
  Write.started 3 w.opening && Write.staged 3 bs w && w.clean.close.rc == 0 &&
    Commit.eligible (Write.handles 3 bs w.opening) w.commit

/-- A known, conflicting regular identity at the first sibling check
skips cleanup. Otherwise a saved identity requires a fresh stat before
unlink. Failed initial fstat has not saved an identity yet. -/
def cleaning (bs : Bytes) (w : WriteReplies) :=
  let o := w.opening
  let clash := Write.staged 3 bs w && w.clean.close.rc == 0 && w.commit.sibling.regular &&
    !Clean.same o.initial.fields.id w.commit.sibling
  Write.opened 3 o && ! (moving bs w && w.commit.rename.rc == 0) &&
    (!o.initial.regular || (!clash && Clean.same o.initial.fields.id w.clean.inspect))

def script (bs : Bytes) (w : WriteReplies) : List Mutation :=
  let o := w.opening
  let p := o.directory.rc
  (if creating o then [.create p o.create.rc] else []) ++
  (if Write.started 3 o then [.write o.create.rc bs.length w.data.write.rc] else []) ++
  (if moving bs w then [.rename p w.commit.rename.rc] else []) ++
  (if cleaning bs w then [.unlink p w.clean.unlink.rc] else [])

def target (a : Parts) := key a.name

def stage (a : Parts) (w : WriteReplies) := key (Write.stage a w.opening)

theorem distinct (a : Parts) (w : WriteReplies) : stage a w ≠ target a := by
  rw [stage,Write.stage,HostPath.key_stageName]
  exact NativeFileProtocol.sibling_ne (key a.name)
    (key (HostPath.hex (bytes w.opening.random.words 55000 16)))

def put (d : Directory) (name : List Char) (data : Option Bytes) : Directory :=
  fun k => if k = name then data else d k

def update (a : Parts) (w : WriteReplies) (f : Device) (d : Directory) : Mutation → Directory
  | .create _ rc => if rc ≤ 2147483647 then put d (stage a w) (some []) else d
  | .write _ _ _ => put d (stage a w) (some f.contents)
  | .rename _ rc => if rc = 0 then put (put d (stage a w) none) (target a) (d (stage a w)) else d
  | .unlink _ rc => if rc = 0 then put d (stage a w) none else d

def replay (d : Directory) (a : Parts) (w : WriteReplies) (f : Device) (es : List Event) :=
  (es.filterMap packet).foldl (update a w f) d

end FormLang.Stage2.HostedFile.Journal
