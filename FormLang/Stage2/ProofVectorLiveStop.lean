import FormLang.Stage2.ProofVectorLiveRun

/-!
# Outcomes of live mixed execution

No normal successor is a property of fetch and issue, not an assertion
of trap delivery. Even at such a stop we prove that the four instruction
bytes are fetched and decoded. No external timing bound is used.
-/
namespace FormLang.Stage2.ProofVector.Live
open Backend.Rv64 NativePhysical NativeTrapRun
open Simd (Word Regs Lane Reg Vec)
open Simd.VectorPatch (Machine Env Op)
open Simd.VectorMixed (execute)
open Boot (Input Start)
open Simd.VectorMixed (Path ScalarRAM unpack native observe Unbounded)
open Boot (Launch code bytes)
variable {file isa : Artifact.Bytes} {d : Input} {t : NativeBootStub.State} {e : Env}
  {i j k n : Nat} {c u b : CPU} {op : Op} {v : Machine} {p : NamedVector.Program}

def Stuck (d : Input) (t : NativeBootStub.State) (e : Env) (i : Nat) (c : CPU) : Prop :=
  ∀ op, fetch t c.ram i = some op → ∀ j u, ¬ Exec d t e op i c j u

structure Stop (d : Input) (t : NativeBootStub.State) (e : Env) (i : Nat) (c : CPU) (n : Nat) : Prop where
  path : Prefix d t e i c n
  stuck : Stuck d t e i c

theorem stuck_iff (launch : Launch p isa file d t) (safe : ScalarRAM (unpack 8 isa) 0 d.source)
    (run : Prefix d t e i c n) :
    Stuck d t e i c ↔ native e (code file (bytes t)) i (c.project d) = none := by
  obtain ⟨image,_,op,f,hit⟩ := next launch safe run
  rw [native,hit,Option.bind_some,Exec.none_iff launch.toStart image]
  refine ⟨fun h => h op f.decoded, ?_⟩
  intro h other eq
  cases Option.some.inj (f.decoded.symm.trans eq)
  exact h

theorem Stop.unique {m} (launch : Launch p isa file d t) (safe : ScalarRAM (unpack 8 isa) 0 d.source)
    (l : Stop d t e i c n) (r : Stop d t e j u m) : i = j ∧ c = u ∧ n = m := by
  obtain ⟨_,_,rfl⟩ := stopped_unique (project launch safe l.path)
    ((stuck_iff launch safe l.path).mp l.stuck) (project launch safe r.path)
    ((stuck_iff launch safe r.path).mp r.stuck)
  have eq := l.path.unique r.path
  exact ⟨eq.1,eq.2,rfl⟩

theorem Stop.cause (launch : Launch p isa file d t) (safe : ScalarRAM (unpack 8 isa) 0 d.source)
    (h : Stop d t e i c n) : Resident file c.ram ∧ ∃ w op, Fetched t c.ram i w op ∧
      Boot.Cause p isa d e i (observe (c.project d)) op := by
  obtain ⟨op,hit,why,_⟩ := launch.stopped safe (project launch safe h.path)
    ((stuck_iff launch safe h.path).mp h.stuck)
  have image := h.path.resident launch.toStart launch.resident
  obtain ⟨w,f⟩ := fetched launch.toStart image hit
  exact ⟨image,w,op,f,why⟩

/-- A pending ECALL exactly characterizes a capable compact program exit
with that observation. The program need not be known to terminate. -/
theorem halt_iff (launch : Launch p isa file d t) (safe : ScalarRAM (unpack 8 isa) 0 d.source)
    (e : Env) (out : Simd.VectorMixed.Source) :
    (∃ i c n, Stop d t e i c n ∧ fetch t c.ram i = some (.rv .ecall) ∧ observe (c.project d) = out) ↔
      Boot.Capable e d ∧ ∃ k, Path (Simd.VectorMixed.source (unpack 8 isa))
        0 d.source p.image.length out k := by
  rw [← launch.halt_iff e safe out]
  constructor
  · rintro ⟨i,c,n,h,last,rfl⟩
    obtain ⟨_,_,_,f,hit⟩ := next launch safe h.path
    cases Option.some.inj (f.decoded.symm.trans last)
    exact ⟨_,_,_,project launch safe h.path,hit,rfl⟩
  · rintro ⟨i,v,n,path,last,rfl⟩
    obtain ⟨c,run,rfl⟩ := lift launch.toStart path
    refine ⟨i,c,n,⟨run,?_⟩,fetch_eq launch.toStart (run.resident launch.toStart launch.resident) last,rfl⟩
    rw [stuck_iff launch safe run,native,last]; rfl

/-- Arbitrarily many retired instructions of this same launch. -/
def Continues (d : Input) (t : NativeBootStub.State) (e : Env) : Prop :=
  ∀ k, ∃ i c n, k ≤ n ∧ Prefix d t e i c n

theorem continues_iff (launch : Launch p isa file d t) (safe : ScalarRAM (unpack 8 isa) 0 d.source)
    (e : Env) : Continues d t e ↔ Boot.Capable e d ∧
      Unbounded (Simd.VectorMixed.source (unpack 8 isa)) 0 d.source := by
  rw [← launch.unbounded_iff e safe]
  constructor
  · intro h k
    obtain ⟨_,_,_,le,run⟩ := h k
    exact ⟨_,_,_,le,project launch safe run⟩
  · intro h k
    obtain ⟨_,_,_,le,path⟩ := h k
    obtain ⟨_,run,_⟩ := lift launch.toStart path
    exact ⟨_,_,_,le,run⟩

/-- No extra stop after two runs that wrote different words, and no
postulated instruction stream in the unbounded case. -/
theorem consume (launch : Launch p isa file d t) (safe : ScalarRAM (unpack 8 isa) 0 d.source) (e : Env) :
    (Continues d t e ∧ Boot.Capable e d ∧ Unbounded (Simd.VectorMixed.source (unpack 8 isa)) 0 d.source ∧
      ∀ i c n, ¬ Stop d t e i c n) ∨
    (¬ Continues d t e ∧ ∃ i c n, Stop d t e i c n ∧ Resident file c.ram ∧
      ∃ w op, Fetched t c.ram i w op ∧ Boot.Cause p isa d e i (observe (c.project d)) op) := by
  have excl : Continues d t e → ∀ i c n, ¬ Stop d t e i c n := by
    intro h i c n stop
    have inf := (launch.unbounded_iff e safe).mpr ((continues_iff launch safe e).mp h)
    exact inf.continues (project launch safe stop.path) ((stuck_iff launch safe stop.path).mp stop.stuck)
  rcases launch.consume e safe with ⟨ok,src,_⟩ | ⟨_,_,_,_,path,stuck,_⟩
  · have inf := (continues_iff launch safe e).mpr ⟨ok,src⟩
    exact .inl ⟨inf,ok,src,excl inf⟩
  obtain ⟨_,run,rfl⟩ := lift launch.toStart path
  have stop : Stop d t e _ _ _ := ⟨run,(stuck_iff launch safe run).mpr stuck⟩
  exact .inr ⟨fun h => excl h _ _ _ stop,_,_,_,stop,stop.cause launch safe⟩

end FormLang.Stage2.ProofVector.Live
