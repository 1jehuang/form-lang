import FormLang.Stage2.HostedFileHeader
import FormLang.Stage2.HostedFileWriteActions
import FormLang.Stage2.HostedFileReadSpec

/-!
# Observable result of an entire file invocation

The request is decoded from the *original* caller RAM. The raw replies do
not include a success bit. `actions` specifies the reached prefix rather
than merely requiring each event to be a permitted operation. On reads,
caller words may change only on success and only in the exact span. On
writes the source, packed names and sibling are identified at syscall time.
-/
namespace FormLang.Stage2.HostedFile
open HostPort
open Artifact (Bytes)
open HostPath (Parts)

/-- A projection for `Read`'s pure guard functions; only the four input
registers are used. The execution itself starts from arbitrary registers. -/
def input (m : Mem) : St := Header.load ⟨fun _ => 0,m⟩

def readReport (m : Mem) (o : ReadReplies) : Report :=
  ⟨if Read.ok (input m) o then 1 else 0,if Read.ok (input m) o then o.entry.fields.size else 0,
    Read.error (input m) o,if o.entry.rc = Stat.enoent then 1 else 0⟩

def actions (m : Mem) (rd : ReadReplies) (wr : WriteReplies) : List Action :=
  match HostPath.request m with
  | none => []
  | some a => Header.packs m a ++ if m 50000 ≤ 2 then Read.actions (input m) rd else
      match HostPath.prepare m with
      | none => []
      | some (_,bs) => Write.actions m a bs wr

def result (m : Mem) (rd : ReadReplies) (wr : WriteReplies) : Report :=
  match HostPath.request m with
  | none => .fail (Header.diag m)
  | some _ => if m 50000 ≤ 2 then readReport m rd else
      match HostPath.prepare m with
      | none => .fail 3
      | some (_,bs) => Write.result (m 50000) bs wr

def Paths (m : Mem) (a : Parts) (e : Event) : Prop :=
  if m 50000 ≤ 2 then bytes e.before 51000 (a.raw.length + 1) = a.raw ++ [0]
  else bytes e.before 51000 (a.parent.length + 1) = a.parent ++ [0] ∧
       bytes e.before 52000 (a.name.length + 1) = a.name ++ [0]

structure Post (m : Mem) (rd : ReadReplies) (wr : WriteReplies) (t : St) (es : List Event) : Prop where
  records : Records es (actions m rd wr)
  status : report t.mem = result m rd wr
  before : ∀ i, Caller i → ∀ e ∈ es, e.before i = m i
  frame : ∀ i, Caller i → (2 < m 50000 ∨ t.mem 50005 ≠ 1 ∨ i < m 50002 ∨
    m 50002 + Read.count (input m) rd ≤ i) → t.mem i = m i
  paths : ∀ a, HostPath.request m = some a → ∀ e ∈ es, e.command = 4 → Paths m a e
  written : ∀ a bs, HostPath.prepare m = some (a,bs) → ∀ e ∈ es, e.command = 4 → Write.Contents a bs wr e
  readCut : ∀ a, HostPath.request m = some a → m 50000 ≤ 2 →
    ∃ s u pre fs, s.mem = m ∧ es = pre ++ fs ∧ Header.Entry s a u pre ∧
      Run B.entry s B.input u pre ∧ Run B.input u B.halt t fs ∧ Read.Post u rd t fs
  cells : m 50000 ≤ 2 → t.mem 50005 = 1 →
    HostPath.cells t.mem (m 50002) (Read.count (input m) rd) =
      HostPacking.unpack (m 50004) (bytes rd.input.words 10000000 rd.entry.fields.size) (Read.count (input m) rd)

variable {m : Mem} {rd : ReadReplies} {wr : WriteReplies} {t : St} {es : List Event}
  {a : Parts} {bs : Bytes}

theorem prepared (prep : HostPath.prepare m = some (a,bs)) :
    HostPath.request m = some a ∧ 2 < m 50000 ∧ bs.length = m 50003 := by
  have h := HostPath.prepare_exact.mp prep
  exact ⟨HostPath.request_exact.mpr ⟨h.header,h.path⟩,h.write,h.length⟩

namespace Post

theorem returned (post : Post m rd wr t es) : Returned es := post.records.returned

theorem pass (post : Post m rd wr t es) : t.mem 50005 = (result m rd wr).pass :=
  congrArg Report.pass post.status

theorem read_pass (post : Post m rd wr t es) (req : HostPath.request m = some a)
    (reading : m 50000 ≤ 2) : t.mem 50005 = 1 ↔ Read.ok (input m) rd = true := by
  rw [post.pass,result,req]
  simp only [ite_eq_left reading,readReport]
  split <;> simp_all

theorem write_pass (post : Post m rd wr t es) (prep : HostPath.prepare m = some (a,bs)) :
    t.mem 50005 = 1 ↔ Write.Admit (m 50000) bs wr := by
  obtain ⟨req,mode,_⟩ := prepared prep
  rw [post.pass,result,req]
  simp only [ite_eq_right (Nat.not_le.mpr mode),prep,Write.result_pass]

theorem write_success (post : Post m rd wr t es) (writing : 2 < m 50000) (hit : t.mem 50005 = 1) :
    ∃ a bs, HostPath.prepare m = some (a,bs) ∧ Write.Admit (m 50000) bs wr ∧
      report t.mem = .success bs.length := by
  have pass := post.pass.symm.trans hit
  cases req : HostPath.request m with
  | none => simp [result,req,Report.fail] at pass
  | some a =>
    cases prep : HostPath.prepare m with
    | none => simp [result,req,Nat.not_le.mpr writing,prep,Report.fail] at pass
    | some pair =>
      obtain ⟨p,bs⟩ := pair
      have ok := (post.write_pass prep).mp hit
      refine ⟨p,bs,rfl,ok,?_⟩
      rw [post.status,result,req]
      simp only [ite_eq_right (Nat.not_le.mpr writing),prep,Write.result_success ok]

theorem read_success (post : Post m rd wr t es) (reading : m 50000 ≤ 2) (hit : t.mem 50005 = 1) :
    ∃ a, HostPath.request m = some a ∧ Read.ok (input m) rd = true := by
  cases req : HostPath.request m with
  | none => have pass := post.pass.symm.trans hit; simp [result,req,Report.fail] at pass
  | some a => exact ⟨a,rfl,(post.read_pass req reading).mp hit⟩

end Post
end FormLang.Stage2.HostedFile
