import FormLang.Stage2.HostedProofOutput
import FormLang.Stage2.HostedProofHeadingData

/-! The `report` loop re-reads the validated host heading. In both the
printing and diagnostic paths the scan stops at the first separator and
`next_name` tests the pointer *after* that separator against `text`. -/
namespace FormLang.Stage2.HostedProof.Report
open SelfHost SelfHost.Stage1 ProofDriver ProofJobs

variable {h m : RAM} {j : Job} {a n p : Nat} {s : St} {name next : Cells} {ns : List Cells}

def initial (s : St) : St := setReg (setReg s R.p (s.regs R.names)) R.index 0

def scanned (s : St) (len : Nat) : St :=
  let t := setReg s R.index (s.regs R.index + 1)
  setReg (setReg t R.start (s.regs R.p)) R.p (s.regs R.p + len)

def advanced (s : St) (m : RAM) (len : Nat) : St :=
  setReg (serve (scanned s len) m) R.p (s.regs R.p + len + 1)

/-- The index cannot overflow: even an empty field would consume at
least its separator, and the entire heading is below the host limit. -/
structure Cursor (s : St) (ns : List Cells) : Prop where
  data : At s.mem (s.regs R.p) (heading ns)
  clean : ∀ w ∈ ns, ∀ x ∈ w, x ≠ 0 ∧ x ≠ 10
  lo : 9999 < s.regs R.p
  idx : s.regs R.index ≤ s.regs R.p
  span : s.regs R.p + (heading ns).length = s.regs R.text
  hi : s.regs R.text ≤ 2048576

theorem beginReport (ctx : Context h j a n) (k : Keep h s.mem)
    (names : s.regs R.names = a+1) (text : s.regs R.text = textAt a j) :
    Run B.report s B.report_name (initial s) [] ∧ Cursor (initial s) j.names := by
  have lo := ctx.lo
  rw [ctx.layout.jobs] at lo
  refine ⟨Run.assign trivial (Run.assign trivial (Run.label Run.refl)),
    ?_,fun _ hw => (ctx.clean hw).2,?_,Nat.zero_le _,?_,?_⟩
  · change At s.mem (s.regs R.names) _
    rw [names]
    exact ctx.names k
  · change 9999 < s.regs R.names
    omega
  · change s.regs R.names + _ = s.regs R.text
    rw [names,text,heading_end]
  · change s.regs R.text ≤ _
    rw [text]
    exact Nat.le_trans (Nat.le_of_lt ctx.text_bound) ctx.layout.end_bound

private theorem resetP (s : St) : setReg s R.p (s.regs R.p) = s := by
  refine NamedScalar.State.ext ?_ rfl
  funext r
  by_cases eq : r = R.p <;> simp [setReg,HostPort.setReg,eq]

private theorem overwrite (s : St) (p q : Nat) :
    setReg (setReg s R.p p) R.p q = setReg s R.p q := by
  refine NamedScalar.State.ext ?_ rfl
  funext r
  by_cases eq : r = R.p <;> simp [setReg,HostPort.setReg,eq]

private theorem scanBytes (s : St) (data : At s.mem p name)
    (clean : ∀ x ∈ name, x ≠ 0 ∧ x ≠ 10)
    (sep : s.mem (p + name.length) = 0 ∨ s.mem (p + name.length) = 10)
    (hi : p + name.length < 33554432) :
    Run B.scan (setReg s R.p p) B.found (setReg s R.p (p + name.length)) [] := by
  induction name generalizing p with
  | nil =>
    have small : p < 33554432 := hi
    rcases sep with nul | lf
    · exact Run.yes (l := .found) (decide_eq_true nul) ⟨trivial,small⟩ trivial Run.refl
    · have nz : s.mem p ≠ 0 := by rw [show s.mem p = 10 from lf]; decide
      exact Run.no (decide_eq_false nz) ⟨trivial,small⟩ trivial
        (Run.yes (l := .found) (decide_eq_true lf) ⟨trivial,small⟩ trivial Run.refl)
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := At_cons.mp data
    obtain ⟨⟨nz,nl⟩,rest⟩ := List.forall_mem_cons.mp clean
    rw [List.length_cons,show p + (xs.length + 1) = p + 1 + xs.length by omega] at hi sep ⊢
    have small : p < 33554432 := by omega
    have inc : p + 1 < 2^64 := by omega
    have ne0 : s.mem p ≠ 0 := head ▸ nz
    have ne10 : s.mem p ≠ 10 := head ▸ nl
    refine Run.no (decide_eq_false ne0) ⟨trivial,small⟩ trivial
      (Run.no (decide_eq_false ne10) ⟨trivial,small⟩ trivial
        (Run.assign ⟨trivial,trivial,inc⟩ (Run.jump (l := .scan) ?_)))
    change Run B.scan (setReg (setReg s R.p p) R.p (p+1)) _ _ _
    rw [overwrite]
    exact ih tail rest sep hi

/-- Includes the single LF/NUL read at the end of this name. -/
theorem Cursor.scan (cur : Cursor s (name :: ns)) :
    Run B.report_name s B.found (scanned s name.length) [] ∧ At s.mem (s.regs R.p) name := by
  have bytes := cur.data
  have span := cur.span
  have hi := cur.hi
  have part : At s.mem (s.regs R.p) name ∧
      (s.mem (s.regs R.p + name.length) = 0 ∨ s.mem (s.regs R.p + name.length) = 10) ∧
      s.regs R.p + name.length < 33554432 := by
    cases ns with
    | nil =>
      rw [heading_single,At_append,At_cons] at bytes
      rw [heading_single,List.length_append,List.length_cons,List.length_nil] at span
      exact ⟨bytes.1,.inl bytes.2.1,by omega⟩
    | cons next ns =>
      rw [heading_cons,At_append,At_cons] at bytes
      rw [heading_cons,List.length_append,List.length_cons] at span
      exact ⟨bytes.1,.inr bytes.2.1,by omega⟩
  have idx := cur.idx
  obtain ⟨data,sep,small⟩ := part
  have inc : s.regs R.index + 1 < 2^64 := by omega
  let t := setReg (setReg s R.index (s.regs R.index + 1)) R.start (s.regs R.p)
  have path := scanBytes t data (cur.clean _ (.head _)) sep small
  rw [show setReg t R.p (s.regs R.p) = t from resetP t] at path
  exact ⟨Run.assign ⟨trivial,trivial,inc⟩ (Run.assign trivial (Run.label path)),data⟩

/-- A print may have changed the port arguments but not any remaining name. -/
theorem Cursor.more (cur : Cursor s (name :: next :: ns))
    (same : ∀ i, 9999 < i → m i = s.mem i) :
    Run B.next_name (serve (scanned s name.length) m) B.report_name (advanced s m name.length) [] ∧
    Cursor (advanced s m name.length) (next :: ns) := by
  have span := cur.span
  rw [heading_cons,List.length_append,List.length_cons] at span
  have hi := cur.hi
  have lo := cur.lo
  have idx := cur.idx
  have pos : 0 < (heading (next :: ns)).length := by simp [heading]
  have more : s.regs R.p + name.length + 1 < s.regs R.text := by omega
  have inc : s.regs R.p + name.length + 1 < 2^64 := by omega
  refine ⟨Run.assign ⟨trivial,trivial,inc⟩ (Run.yes (l := .report_name)
    (decide_eq_true more) trivial trivial Run.refl),?_,
    fun w hw => cur.clean w (.tail _ hw),?_,?_,?_,hi⟩
  · have bytes := cur.data
    rw [heading_cons,At_append,At_cons] at bytes
    change At m (s.regs R.p + name.length + 1) (heading (next :: ns))
    exact At_frame bytes.2.2 (fun i low _ => same i (by omega))
  · change 9999 < s.regs R.p + name.length + 1
    omega
  · change s.regs R.index + 1 ≤ s.regs R.p + name.length + 1
    omega
  · change s.regs R.p + name.length + 1 + _ = s.regs R.text
    omega

theorem Cursor.finish (cur : Cursor s [name]) (m : RAM) :
    Run B.next_name (serve (scanned s name.length) m)
      (if m 12006 = 0 then B.next_job else B.halt) (advanced s m name.length) [] := by
  have span := cur.span
  rw [heading_single,List.length_append,List.length_cons,List.length_nil] at span
  have hi := cur.hi
  have stop : ¬ s.regs R.p + name.length + 1 < s.regs R.text := by omega
  have inc : s.regs R.p + name.length + 1 < 2^64 := by omega
  refine Run.assign ⟨trivial,trivial,inc⟩ (Run.no (decide_eq_false stop) trivial trivial ?_)
  split
  · rename_i ok
    exact Run.no (decide_eq_false fun ne => ne ok) ⟨trivial,show 12006 < 33554432 by decide⟩
      trivial (Run.jump (l := .next_job) Run.refl)
  · rename_i bad
    exact Run.yes (l := .halt) (decide_eq_true bad) ⟨trivial,show 12006 < 33554432 by decide⟩
      trivial Run.refl

end FormLang.Stage2.HostedProof.Report
