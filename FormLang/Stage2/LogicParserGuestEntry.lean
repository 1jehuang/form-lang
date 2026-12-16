import FormLang.Stage2.LogicParserGuestSource
import FormLang.Stage2.ProofDriverCall

/-! Slot 12, guest words. The entry prefix initializes its own trie and
status, independently of stale registers, scratch RAM and the selector. The
port observation is a separate premise rather than a claim that the host
invoked a particular guest or performed the RAM reset correctly. -/
namespace FormLang.Stage2.LogicParserGuest
open SelfHost SelfHost.Stage1
open ProofDriver ProofJobs

/-- Exact register and memory interface at the first dispatch. -/
structure Started (s : St) (text : Cells) : Prop where
  input : At s.mem 524288 (text ++ [0])
  pc : s.regs R.pc = 524288
  tok : s.regs R.tok = 2600000
  heap : s.regs R.heap = 3000000
  root : s.mem 5000 = 0
  separator : s.mem 5001 = 0
  status : s.mem 524286 = 1 ∧ s.mem 524287 = 0

variable {s : St} {text : Cells} {h : RAM} {j : Job} {io : Ports}

private def init (s : St) : St :=
  let s := store (store s 524287 0) 524286 1
  let s := setReg (setReg (setReg s R.pc 524288) R.tok 2600000) R.heap 3000000
  store (store s 5000 0) 5001 0

theorem entry (input : At s.mem 524288 (text ++ [0])) :
    ∃ t, Run B.entry s B.lex t ∧ Started t text := by
  refine ⟨init s, .store (.store (.assign (.assign (.assign (.store (.store (.label .refl))))))),
    ?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact At_upd_out (At_upd_out (At_upd_out (At_upd_out input
    (.inl (by decide))) (.inl (by decide))) (.inl (by decide))) (.inl (by decide))

/-- The driver uses `load`, not a separately chosen parser input. -/
theorem driver_entry (kind : j.kind = 4) (regs : Fin 23 → Nat) :
    parser j.kind = 12 ∧ Fresh (parserInput h j) (h 12012) (j.text ++ [0]) ∧
    ∃ t, Run B.entry ⟨regs,parserInput h j⟩ B.lex t ∧ Started t j.text := by
  refine ⟨by rw [kind]; rfl,?_,entry (special_input.1 kind)⟩
  simpa [packet,kind] using (parser_fresh (h := h) (j := j))

/-- A concrete boundary for the named parser proof: the same output RAM
that `precheck` observes must come from the verified slot on this packet. -/
structure Fetched (bs : Artifact.Bytes) (h : RAM) (io : Ports) (j : Job)
    (s t : Isa.MSt) : Prop where
  input : s.mem = parserInput h j
  output : t.mem = parsed h io j
  trace : ∃ code mem base cost, LinuxSeed.extract bs (parser j.kind) = some code ∧
    Isa.StepsF (Isa.fetchW (Isa.loadImg mem base (Isa.assemble code)) base code.length)
      0 s code.length t cost

theorem Fetched.run {bs : Artifact.Bytes} {s t : Isa.MSt}
    (call : Fetched bs h io j s t) (verified : LinuxSeed.verify bs = true)
    (kind : j.kind = 4) :
    At s.mem 524288 (j.text ++ [0]) ∧
    Run B.entry (NamedScalar.view 23 s) B.halt (NamedScalar.view 23 t) := by
  obtain ⟨code,mem,base,cost,get,trace⟩ := call.trace
  rw [kind] at get
  exact ⟨call.input.symm ▸ special_input.1 kind,cost,verified_path verified get trace⟩

theorem Fetched.success {bs : Artifact.Bytes} {s t : Isa.MSt}
    (call : Fetched bs h io j s t) (verified : LinuxSeed.verify bs = true)
    (kind : j.kind = 4) (pre : precheck h io j = 0) :
    At s.mem 524288 (j.text ++ [0]) ∧
    Success B.entry (NamedScalar.view 23 s) (NamedScalar.view 23 t) := by
  obtain ⟨input,path⟩ := call.run verified kind
  exact ⟨input,path,show t.mem 524286 = 0 by rw [call.output]; exact (precheck_iff.mp pre).2.1⟩

end FormLang.Stage2.LogicParserGuest
