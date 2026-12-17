import FormLang.Stage2.HostedCompileJobsCopy

/-! Silent, checked execution between the module service reply and the
language branch in the ELF caller. Neither a successful reply nor an
error permits a call to another service on this segment. -/
namespace FormLang.Stage2.HostedCompile.Jobs
open SelfHost SelfHost.Stage1
open ProofSource (Plan)
open ProofDriver (RAM write wire write_preserves)
open ProofJobs (Cells)
open Copy (scanning saving)

variable {s : St} {p : Plan}

private theorem same {q : Code} {u : St} (eq : s = u) : Run q s q u [] := by
  rw [eq]; exact Run.refl

private def inspected (s : St) (c : Nat) := setReg (store s 75 32) R.code c

private theorem statusRead {c : Nat} (base : s.regs R.base = 16777216 + 524288)
    (status : s.mem (16777216 + 524288 - 2) = c) :
    Isa.upd s.mem 75 32 (s.regs R.base - 2) = c := by
  rw [base]; exact status

/-- Unknown failure codes retain the default diagnostic. -/
def diagnostic (c : Nat) := if c > 4 then 32 else 27 + c

/-- No assumptions on the body, serial, kind or length are needed to
refuse a nonzero module status. Only `code` and word 75 change. -/
theorem error {c : Nat} (base : s.regs R.base = 16777216 + 524288)
    (status : s.mem (16777216 + 524288 - 2) = c) (bad : c ≠ 0) :
    Run B.after_242 s B.halt (setReg (store s 75 (diagnostic c)) R.code c) [] := by
  let code := Isa.upd s.mem 75 32 (s.regs R.base - 2)
  have got : code = c := statusRead base status
  have nz : code ≠ 0 := got ▸ bad
  have fit : s.regs R.base - 2 < 33554432 := by omega
  rw [← got,diagnostic]
  refine Run.slot (Run.assign ⟨⟨trivial,trivial⟩,fit⟩ (Run.no (decide_eq_false nz) trivial trivial ?_))
  split
  · rename_i high
    exact Run.yes (l := .halt) (decide_eq_true high) trivial trivial Run.refl
  · rename_i small
    have add : 27 + code < 2^64 := by omega
    refine Run.no (decide_eq_false small) trivial trivial ?_
    refine Run.slot (safe := ⟨trivial,trivial,add⟩) (Run.jump (l := .halt) (same ?_))
    refine NamedScalar.State.ext rfl ?_
    change Isa.upd (Isa.upd s.mem 75 32) 75 (27 + code) = Isa.upd s.mem 75 (27 + code)
    funext a
    by_cases hit : a = 75 <;> simp [Isa.upd,hit]

private theorem proceed (input : Input p s) : Run B.after_242 s B.jobs (inspected s 0) [] := by
  have got := statusRead input.base input.status
  have fit : s.regs R.base - 2 < 33554432 := by rw [input.base]; decide
  rw [← got]
  exact Run.slot (Run.assign ⟨⟨trivial,trivial⟩,fit⟩
    (Run.yes (l := .jobs) (decide_eq_true got) trivial trivial Run.refl))

private def initial (p : Plan) (s : St) :=
  store (setReg (inspected s 0) R.w p.emit.bytes.length) 12004 p.n

private theorem header (b : Bounds p) (input : Input p s) :
    Run B.jobs (inspected s 0) B.find_end (scanning (initial p s) (initial p s).mem 0) [] := by
  let m := Isa.upd s.mem 75 32
  let w := m (s.regs R.base - 1)
  let n := m (s.regs R.base - 3)
  let tag := Isa.upd m 12004 n (s.regs R.serial)
  have len : w = p.emit.bytes.length := by unfold w; rw [input.base]; exact input.size
  have num : n = p.n := by unfold n; rw [input.base]; exact input.count
  have lang : tag = p.source.language := by
    have data := input.bytes
    rw [ProofDriver.bytes] at data
    unfold tag
    rw [input.serial]
    exact (At_cons.mp data).1
  have enough : ¬ w < 2 := by rw [len,size]; omega
  have limit : ¬ w > 1048576 := by rw [len]; exact Nat.not_lt.mpr b.total
  have count : ¬ n > 131072 := by rw [num]; exact Nat.not_lt.mpr b.count
  have range := b.language
  have lo : ¬ tag < 1 := by omega
  have hi : ¬ tag > 2 := by omega
  have sw : s.regs R.base - 1 < 33554432 := by rw [input.base]; decide
  have sn : s.regs R.base - 3 < 33554432 := by rw [input.base]; decide
  have st : s.regs R.serial < 33554432 := by rw [input.serial]; decide
  refine Run.assign ⟨⟨trivial,trivial⟩,sw⟩ ?_
  refine Run.no (decide_eq_false enough) trivial trivial ?_
  refine Run.no (decide_eq_false limit) trivial trivial ?_
  refine Run.slot (safe := ⟨⟨trivial,trivial⟩,sn⟩) ?_
  refine Run.no (decide_eq_false count) ⟨trivial,show 12004 < 33554432 by decide⟩ trivial ?_
  refine Run.no (decide_eq_false lo) ⟨trivial,st⟩ trivial ?_
  refine Run.no (decide_eq_false hi) ⟨trivial,st⟩ trivial ?_
  refine Run.assign trivial (Run.label (same ?_))
  change setReg (store (setReg (inspected s 0) R.w w) 12004 n) R.p 1 = _
  rw [len,num]; rfl

private def pointers (m : RAM) (n : Nat) := Isa.upd (Isa.upd m 12013 n) 12000 1000000

private theorem splitPath (s : St) (m : RAM) {n : Nat} (cap : n ≤ 131072) :
    Run B.split (scanning s m n) B.save_job
      (saving (setReg s R.n n) (pointers m n) (n+2) 1000000) [] := by
  have inc : n+1+1 < 2^64 := by omega
  refine Run.assign ⟨trivial,trivial⟩ (Run.slot (Run.assign ⟨trivial,trivial,inc⟩ ?_))
  refine Run.slot (Run.assign trivial (Run.label (same ?_)))
  change setReg (store (setReg (store (setReg (scanning s m n) R.n n) 12013 n)
    R.p (n+2)) 12000 1000000) R.q 1000000 = _
  refine NamedScalar.State.ext ?_ rfl
  funext r
  by_cases hp : r = R.p <;> simp [scanning,saving,setReg,store,serve,HostPort.setReg,
    HostPort.store,HostPort.serve,hp]

private def dual (m : RAM) (text : Cells) := write (write m 800000 text) 3500000 text

private def assembled (p : Plan) (s : St) :=
  let a := initial p s
  let n := p.source.program.length
  let h := pointers (dual a.mem p.source.program) n
  let js := wire p.emit.jobs
  saving (setReg a R.n n) (write h 1000000 js) p.emit.bytes.length (1000000 + js.length)

private theorem sections (input : Input p s) :
    let a := initial p s
    At a.mem (a.regs R.serial + 1) (p.source.program ++ [0]) ∧
    At a.mem (a.regs R.serial + (p.source.program.length+2)) (wire p.emit.jobs) := by
  let a := initial p s
  have data : At a.mem (a.regs R.serial) p.emit.bytes := by
    change At (Isa.upd (Isa.upd s.mem 75 32) 12004 p.n) (s.regs R.serial) _
    rw [input.serial]
    exact At_upd_out (At_upd_out input.bytes (.inl (by decide))) (.inl (by decide))
  rw [ProofDriver.bytes,At_cons,At_append,At_cons] at data
  obtain ⟨_,prog,nul,jobs⟩ := data
  refine ⟨At_append.mpr ⟨prog,At_cons.mpr ⟨nul,At_nil _ _⟩⟩,?_⟩
  change At a.mem (a.regs R.serial + (p.emit.program.length+2)) _
  rw [show a.regs R.serial + (p.emit.program.length+2) =
    a.regs R.serial + 1 + p.emit.program.length + 1 by omega]
  exact jobs

private theorem copies (b : Bounds p) (input : Input p s) :
    Run B.find_end (scanning (initial p s) (initial p s).mem 0) B.assembled (assembled p s) [] := by
  let a := initial p s
  let n := p.source.program.length
  let h := pointers (dual a.mem p.source.program) n
  have serial : a.regs R.serial = 16777216 + 1048576 := input.serial
  have total : n + 2 + (wire p.emit.jobs).length ≤ 1048576 := (size p) ▸ b.total
  obtain ⟨prog,jobs⟩ := sections input
  have inside : 0 + n + 1 < a.regs R.w := by
    change 0 + p.source.program.length + 1 < p.emit.bytes.length
    rw [size]; omega
  have scan := Copy.scan (s := a) (i := 0) serial prog b.text inside (by rw [Nat.zero_add]; exact b.program)
  rw [Nat.zero_add] at scan
  have data : At h (a.regs R.serial + (n + 2)) (wire p.emit.jobs) := by
    have cap := b.program
    apply At_upd_out _ (.inl (by omega))
    apply At_upd_out _ (.inl (by omega))
    apply write_preserves _ (.inr (by omega))
    exact write_preserves jobs (.inr (by omega))
  have saved := Copy.save (s := setReg a R.n n) (i := n+2) (q := 1000000)
    serial data b.jobs (size p).symm b.total (Nat.le_refl _) (by omega)
  rw [show n + 2 + (wire p.emit.jobs).length = p.emit.bytes.length from (size p).symm] at saved
  exact scan.thenSilent ((splitPath a _ b.program).thenSilent saved)

private def finish (s : St) := store (store s 12001 (s.regs R.q)) 75 34

private theorem dispatch (kind : s.regs R.kind = 1) :
    Run B.assembled s (if s.regs R.n = 0 then B.halt else B.language) (finish s) [] := by
  have notSealed : s.regs R.kind ≠ 5 := by omega
  have notCheck : s.regs R.kind ≠ 4 := by omega
  refine Run.slot (Run.no (decide_eq_false notSealed) trivial trivial ?_)
  refine Run.yes (l := .program) (decide_eq_true notCheck) trivial trivial (Run.slot ?_)
  split
  · rename_i empty
    exact Run.yes (l := .halt) (decide_eq_true empty) trivial trivial Run.refl
  · rename_i more
    exact Run.no (decide_eq_false more) trivial trivial Run.refl

/-- Concrete state reached at either exit. -/
def result (p : Plan) (s : St) := finish (assembled p s)

theorem path (b : Bounds p) (input : Input p s) :
    Run B.after_242 s (if p.source.program = [] then B.halt else B.language) (result p s) [] := by
  have last := dispatch (s := assembled p s) input.kind
  change Run B.assembled (assembled p s)
    (if p.source.program.length = 0 then B.halt else B.language) (result p s) [] at last
  simp only [List.length_eq_zero_iff] at last
  exact (proceed input).thenSilent ((header b input).thenSilent ((copies b input).thenSilent last))

end FormLang.Stage2.HostedCompile.Jobs
