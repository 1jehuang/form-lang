import FormLang.Stage2.HostedFileWriteSpec

/-! Chronological publication actions from only the request, the exact
packed payload and bounded reply packets. A rejected span or narrowing
reaches none of these commands. The pathname prefix is accounted for
separately, since even an invalid payload can have a valid pathname. -/
namespace FormLang.Stage2.HostedFile.Write
open Artifact (Bytes)
open HostPath (Parts)
open HostPort

def stage (a : Parts) (o : OpenReplies) : Bytes :=
  HostPath.stageName a.name (bytes o.random.words 55000 16)

def nameActions (a : Parts) (o : OpenReplies) : List Action :=
  let src := if a.name.head? = some 46 then 56001 else 56000
  .meta .random o.random :: if o.random.rc ≠ 16 then [] else
    [.unpack 55100 55000 16 1,.pack 53000 src (56042 - src + 1) 1 (stage a o ++ [0])]

def openActions (mode : Nat) (a : Parts) (o : OpenReplies) : List Action :=
  Open.checkActions o ++ if named mode o then nameActions a o ++
    (if o.random.rc ≠ 16 then [] else Open.createActions o) else []

def dataActions (mode : Nat) (bs : Bytes) (w : WriteReplies) : List Action :=
  let fd := w.opening.create.rc
  let d := w.data
  .io .write fd bs.length d.write :: if d.write.rc = bs.length then
    .meta (.chmod fd (writeMode mode)) d.chmod :: if d.chmod.rc = 0 then
      .meta (.sync fd) d.sync :: if d.sync.rc = 0 then
        statActions (.descriptor fd) d.after ++
          if checked mode bs w then [.io .pread fd bs.length d.pread] else []
      else []
    else []
  else []

def afterData (mode : Nat) (bs : Bytes) (w : WriteReplies) : List Action :=
  let a := handles mode bs w.opening
  if staged mode bs w then Commit.actions a w.commit w.clean
  else Clean.abortOps a.parent a.fd a.size (some a.stage) w.clean

def afterOpen (mode : Nat) (bs : Bytes) (w : WriteReplies) : List Action :=
  let o := w.opening
  if started mode o then dataActions mode bs w ++ afterData mode bs w
  else if opened mode o then Clean.abortOps o.directory.rc o.create.rc bs.length none w.clean
  else if o.directory.rc > 2147483647 then [] else Clean.releaseOps o.directory.rc w.clean

def directoryActions (mode : Nat) (a : Parts) (bs : Bytes) (w : WriteReplies) : List Action :=
  openActions mode a w.opening ++ afterOpen mode bs w

def narrowActions (m : Mem) (bs : Bytes) : List Action :=
  let count := m 50003 / m 50004
  if count = 0 then [] else [.pack 10000000 (m 50002) count (m 50004) bs]

def actions (m : Mem) (a : Parts) (bs : Bytes) (w : WriteReplies) : List Action :=
  narrowActions m bs ++ directoryActions (m 50000) a bs w

def result (mode : Nat) (bs : Bytes) (w : WriteReplies) : Report :=
  if started mode w.opening then
    if staged mode bs w then Commit.result (handles mode bs w.opening) w.commit w.clean (.fail 9)
    else .fail (if wrote bs w.data then 9 else 8)
  else .fail (if named mode w.opening then 7 else 6)

theorem result_pass (mode : Nat) (bs : Bytes) (w : WriteReplies) :
    (result mode bs w).pass = 1 ↔ Admit mode bs w := by
  rw [result,Commit.result_eq,Admit]
  split
  · rename_i start; rw [and_iff_right start]
    split
    · rename_i data; rw [and_iff_right data]
      split <;> simp_all [Report.fail,Report.success]
    · rename_i bad; simp [bad,Report.fail]
  · rename_i bad; simp [bad,Report.fail]

theorem result_success {mode : Nat} {bs : Bytes} {w : WriteReplies} (ok : Admit mode bs w) :
    result mode bs w = .success bs.length := by
  rw [result,ite_eq_left ok.1,ite_eq_left ok.2.1,Commit.result_eq,ite_eq_left ok.2.2]; rfl

/-- These calls take the private sibling name in the second argument.
Other calls may have a stale pathname pointer in that slot. -/
def UsesStage (e : Event) : Prop := e.before 9982 = 268859456 ∧
  (e.before 9980 = 257 ∨ e.before 9980 = 262 ∨ e.before 9980 = 263 ∨
   e.before 9980 = 264 ∨ e.before 9980 = 316)

def StageBytes (a : Parts) (o : OpenReplies) (m : Mem) : Prop :=
  bytes m 53000 ((stage a o).length + 1) = stage a o ++ [0]

structure Contents (a : Parts) (bs : Bytes) (w : WriteReplies) (e : Event) : Prop where
  payload : bytes e.before 10000000 bs.length = bs
  sibling : UsesStage e → StageBytes a w.opening e.before
  /-- The inclusive final word is zero on entry to `pread64`, not a
  promise about the returned bytes or the success of the read. -/
  cleared : e.before 9980 = 17 → e.before (12000000 + bs.length/8) = 0

end FormLang.Stage2.HostedFile.Write
