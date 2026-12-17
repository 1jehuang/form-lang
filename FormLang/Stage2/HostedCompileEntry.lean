import FormLang.Stage2.HostedCompileEntryPath
import FormLang.Stage2.HostedFileIngressRequest

/-! Slot 23 through its first port call. The service sees the post-store
snapshot, not the incoming driver RAM. `first` identifies the continuation
for any reply. It does not authorize that reply or assume a successful read. -/
namespace FormLang.Stage2.HostedCompile.Entry
open HostPath (Memory)
open ProofInbox (Path Root suffix)

private def fileArgs (m : Memory) (p : Nat) : Memory :=
  let m := Isa.upd (Isa.upd m 50000 (1 + m 79)) 50001 p
  Isa.upd (Isa.upd (Isa.upd m 50002 3500000) 50003 131072) 50004 1

def prepared (m : Memory) := fileArgs (Isa.upd (initialMemory m) 75 97) (m 70)

def ready (s : St) (path : Path) (r : Root) :=
  serve (marked (scanned s path r)) (prepared s.mem)

def before (m : Memory) : Memory := Isa.upd (prepared m) 9999 20

def event (m reply : Memory) : Event := ⟨20,before m,reply⟩

def resume (s : St) (path : Path) (r : Root) (reply : Memory) :=
  serve (ready s path r) reply

private theorem local_root (s : St) (kind : s.regs R.kind = 1) :
    Run B.read_source s B.read_root (store s 75 97) [] := by
  have localKind : s.regs R.kind < 6 := by omega
  have notCheck : s.regs R.kind ≠ 4 := by omega
  refine Run.yes (l := .local_source) (decide_eq_true localKind) trivial trivial ?_
  exact Run.slot (Run.yes (l := .read_root) (decide_eq_true notCheck) trivial trivial Run.refl)

private theorem arguments (s : St) (audit : s.mem 79 ≤ 1) :
    Run B.read_root s B.before_80 (serve s (fileArgs s.mem (s.regs R.path))) [] := by
  have safe : 1 + s.mem 79 < 2^64 := by omega
  refine Run.slot (safe := ⟨trivial,⟨trivial,show 79 < 33554432 by decide⟩,safe⟩) ?_
  iterate 4 refine Run.slot ?_
  exact Run.refl

variable {path : Path} {r : Root} {m : Memory}

/-- No service or reply is needed to reach the dispatch instruction. -/
theorem prepare (s : St) (h : Input s.mem path r) :
    Run B.entry s B.before_80 (ready s path r) [] := by
  have init := (start s h.kind).thenSilent (scan s h)
  have found := init.thenSilent (extension s h)
  exact (found.thenSilent (local_root _ h.kind)).thenSilent (arguments _ h.audit)

theorem handoff (s : St) (path : Path) (r : Root) (reply : Memory) :
    Run B.before_80 (ready s path r) B.after_80 (resume s path r reply) [event s.mem reply] :=
  Run.call reply Run.refl

/-- Exactly one command, with no earlier ports. The reply becomes memory
at `[75] = 64` without replacing the caller's named registers. -/
theorem first (s : St) (h : Input s.mem path r) (reply : Memory) :
    Run B.entry s B.after_80 (resume s path r reply) [event s.mem reply] :=
  Run.silentThen (prepare s h) (handoff s path r reply)

structure Registers (m : Memory) (path : Path) (r : Root) (t : St) : Prop where
  pathPtr : t.regs R.path = m 70
  kind : t.regs R.kind = 1
  base : t.regs R.base = 17301504
  serial : t.regs R.serial = 17825792
  image : t.regs R.image = 18874368
  budget : t.regs R.budget = 786432
  bound : t.regs R.bound = 2497152
  name : t.regs R.name = m 70 + r.dir.length
  ext : t.regs R.ext = m 70 + r.dir.length + r.stem.length
  p : t.regs R.p = m 70 + path.length
  ch : t.regs R.ch = 0
  q : t.regs R.q = m 1013
  i : t.regs R.i = 5

theorem registers (s : St) (h : Input s.mem path r) (reply : Memory) :
    Registers s.mem path r (resume s path r reply) :=
  ⟨rfl,h.kind,rfl,rfl,rfl,rfl,rfl,rfl,offset h.valid _,rfl,rfl,rfl,rfl⟩

theorem before_frame (m : Memory) (i : Nat) (away : Outside i) (port : i ≠ 9999)
    (args : i < 50000 ∨ 50004 < i) : before m i = m i := by
  have diag : i ≠ 75 := by unfold Outside at away; omega
  simp only [before,prepared,fileArgs,Isa.upd,ite_eq_right port,ite_eq_right diag]
  repeat rw [ite_eq_right (by omega)]
  exact initial_frame m i away

/-- The incoming register bank is irrelevant to the file-service argument.
Use the proved silent path on a zero bank to transfer the word bound. -/
theorem before_bounded (h : Input m path r) (bounded : HostPort.Bounded m) :
    HostPort.Bounded (before m) := by
  let s : St := ⟨fun _ => 0,m⟩
  have fits : HostPort.Fits s := ⟨fun _ => show 0 < 2^64 by decide,bounded⟩
  have readyFits := (prepare s h).fits fits (by intro _ he; contradiction)
  exact readyFits.mem.upd 9999 (v := 20) (by decide)

structure Request (m : Memory) (path : Path) (a : Memory) : Prop where
  mode : a 50000 = 1 + m 79
  reading : a 50000 ≤ 2
  pathPtr : a 50001 = m 70
  data : a 50002 = 3500000
  limit : a 50003 = 131072
  width : a 50004 = 1
  command : a 9999 = 20
  flags : Flags a 97
  accepted : HostPath.request a = some (HostPath.parts path)
  args : LinuxPath.readRequest a = ⟨m 79 == 0,3500000,131072,1⟩

theorem request (h : Input m path r) : Request m path (before m) := by
  have reading : 1 + m 79 ≤ 2 := by have := h.audit; omega
  have words : HostPath.Through (before m) (m 70) path :=
    h.root.keep fun i lo off => before_frame m i ⟨.inr (by omega),off,.inr (by omega)⟩
      (by omega) (.inr (by omega))
  have parts : HostPath.parts path = ⟨r.dir,r.stem ++ suffix⟩ :=
    HostPath.parts_exact.mpr ⟨h.valid.raw.symm,h.valid.split⟩
  refine ⟨rfl,reading,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · rw [parts,HostPath.request_exact]
    have header : HostPath.Header (before m) :=
      ⟨show 1 ≤ 1 + m 79 by omega,show 1 + m 79 ≤ 5 by omega,
        show 131072 ≤ 8388608 by decide,.inl rfl⟩
    exact ⟨header,HostPath.pathname_exact.mp (h.valid.abi reading words h.root.low h.root.high)⟩
  · change LinuxMetadata.Request.mk (1 + m 79 == 1) 3500000 131072 1 = _
    have follow : (1 + m 79 == 1) = (m 79 == 0) := by
      rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]; omega
    rw [follow]

/-- Compatibility with a mounted request needs only the same driver
pointer and link policy, not equality of unrelated scratch or any reply. -/
theorem ingress {e : ProofInbox.Metadata.Inputs} (g : ProofGate.Ingress.Page)
    (h : Input m e.path r) (root : g.root = m 70) (follow : e.followRoot = (m 79 == 0)) :
    HostedFile.Ingress.Request g e e.path 3500000 131072 (before m) := by
  have req := request h
  refine ⟨?_,req.pathPtr.trans root.symm,req.data,req.limit,req.width,req.accepted,?_⟩
  · rw [req.mode,ProofGate.Ingress.op,follow]
    have audit := h.audit
    simp only [true_and,beq_iff_eq]
    split <;> omega
  · rw [req.args,ProofInbox.Metadata.Inputs.request,ProofInbox.Metadata.Inputs.follow,follow]
    simp

end FormLang.Stage2.HostedCompile.Entry
