import FormLang.Hardware.Avx2Call
import FormLang.Hardware.IntelSDM.PackedLogic
import FormLang.Levenshtein.Vertical
import FormLang.Runtime

/-! One complete SysV leaf for the Myers vertical update. Inputs YMM0..2 =
(A = ~PH, B = MH, X = Eq | Mv). Return P in YMM0 and write M to [RDI].
Unlike the inline profile, all YMM registers may be clobbered. Competitors
may place the store anywhere, including before a destructive register use.
Only instruction count and encoded size are ranked. -/
namespace FormLang.Levenshtein.VerticalCall
open Hardware.RegisterFile Hardware.Avx2Logic Hardware.Avx2Leaf
open Hardware.IntelSDM.PackedLogic Hardware.LogicBlock FormLang.Runtime

structure Input where
  frame : Frame
  regs : Vectors
  valid : ∀ i, regs 1 i &&& regs 0 i = regs 1 i

def sample : Input := ⟨Frame.sample, fun _ _ => 0, fun _ => rfl⟩

/-- Statement over the two observable outputs, not a compiler trace. -/
def Result (s : Vectors) (m p : Ymm) := ∀ i,
  m i = s 2 i &&& ~~~(s 0 i) ∧ p i = (~~~(s 2 i ||| ~~~(s 0 i)) ||| s 1 i)

def Returns (features : Features) (i : Input) (bs : Bytes) (P : Ymm → Ymm → Prop) :=
  ∃ t, invoke features bs i.frame i.regs = some t ∧ boundary i.frame t ∧
    P (negative i.frame t) (t.vec 0)

/-- Every admitted instruction stream really stores, returns and satisfies
the frame condition. Test `P` on the bytes read back after the return. -/
theorem returns_iff (features : Features) (on : enabled features = true) (i : Input)
    (bs : Bytes) (P : Ymm → Ymm → Prop) : Returns features i bs P ↔
    ∃ c, Hardware.Avx2Leaf.decode bs = some c ∧ P (c.stored i.regs) (c.final i.regs 0) := by
  cases h : Hardware.Avx2Leaf.decode bs with
  | none => simp [Returns,invoke,on,h]
  | some c =>
    obtain ⟨t,run,abi,m,v⟩ := invoke_ok features on bs i.frame i.regs c h
    simp [Returns,run,abi,m,v]

structure World where
  features : Features
  cycles : Input → Artifact → Nat

def allowed (w : World) := enabled w.features = true

def exampleWorld : World := ⟨⟨true,true,true,true,true,true⟩, fun _ _ => 0⟩

abbrev profile (w : World) : Profile where
  Case := Input
  nonempty := ⟨sample⟩
  correct bs := ∃ c, Hardware.Avx2Leaf.decode bs = some c
  cycles := w.cycles

/-- The store and RET are charged as boundary instructions (4 + 1 bytes).
VEX3 extras are retained in the body, never normalized away. -/
def overhead : Resource → Nat
  | .instructions => 2
  | .bytes => 5

def body (bs : Bytes) : Resource → Nat
  | .instructions => ((Hardware.Avx2Leaf.decode bs).map Code.logic).getD 0
  | .bytes => bs.length - 5

def bill (bs : Bytes) : Resource → Nat
  | .instructions => body bs .instructions + 2
  | .bytes => bs.length

/-- The reference uses independent per-bit truth tables, sampling the store
source in the intermediate state. Successful admission promises normal
return and exactly the two stated accesses under the caller preconditions.
Byte framing, opcodes, admissible environments and prices are shared. -/
def referenceView (w : World) : WorldView Resource where
  profile := profile w
  behaves i bs := ∃ c, Hardware.Avx2Leaf.decode bs = some c ∧ ∃ mid last,
    Trace c.pre i.regs mid ∧ Trace c.post mid last ∧ Result i.regs (mid c.src) (last 0)
  boundaryOK _ bs := (profile w).correct bs
  attempted i bs e := (profile w).correct bs ∧ (e = i.frame.output ∨ e = i.frame.pop)
  addressLimit := limit
  cost _ := bill
  body _ := body
  glue _ _ := overhead

abbrev policy : ReleaseContract where
  World := World
  allowed := allowed
  consistent := ⟨exampleWorld,rfl⟩
  profile := profile
  Metric := Resource
  metricsNonempty := ⟨.instructions⟩
  behaves w i bs := Returns w.features i bs (Result i.regs)
  boundaryOK w i bs := Returns w.features i bs (fun _ _ => True)
  attempted w i bs := Attempted w.features bs i.frame i.regs
  addressLimit _ := limit
  cost _ _ := bill
  body _ _ := body
  glue _ _ _ := overhead
  runtimeMinimum := false
  reference v := ∃ w, allowed w ∧ referenceView w = v

/-- Equality for every artifact (including malformed input), not just the
winning byte string. No cost or timing observations are removed. -/
theorem view_exact (w : World) (on : allowed w) : policy.view w = referenceView w := by
  have behavior : policy.behaves w = (referenceView w).behaves := by
    funext i bs
    apply propext
    change Returns w.features i bs (Result i.regs) ↔ _
    rw [returns_iff _ on]
    simp [referenceView,exact_trace,Code.stored,Code.final]
  have abi : policy.boundaryOK w = (referenceView w).boundaryOK := by
    funext i bs
    apply propext
    change Returns w.features i bs (fun _ _ => True) ↔ ∃ c, Hardware.Avx2Leaf.decode bs = some c
    rw [returns_iff _ on]; simp
  have accesses : policy.attempted w = (referenceView w).attempted := by
    funext i bs e
    exact propext (attempts_exact w.features on bs i.frame i.regs e)
  unfold ReleaseContract.view
  rw [behavior,abi,accesses]; rfl

theorem exact_scope : policy.Exact := by
  intro v
  constructor
  · rintro ⟨w,on,rfl⟩; exact ⟨w,on,view_exact w on⟩
  · rintro ⟨w,on,rfl⟩; exact ⟨w,on,(view_exact w on).symm⟩

def code : Code :=
  ⟨[⟨.andNot,3,0,2⟩, ⟨.andNot,1,1,2⟩, ⟨.andNot,0,1,0⟩],3,[]⟩

def bytes := assembleLeaf code

theorem literal : bytes = [0xc5,0xfd,0xdf,0xda, 0xc5,0xf5,0xdf,0xca, 0xc5,0xf5,0xdf,0xc0,
    0xc5,0xfe,0x7f,0x1f, 0xc3] := rfl

theorem result (i : Input) : Result i.regs (code.stored i.regs) (code.final i.regs 0) := by
  intro j
  change ~~~(i.regs 0 j) &&& i.regs 2 j = _ ∧
    ~~~(~~~(i.regs 1 j) &&& i.regs 2 j) &&& i.regs 0 j = _
  have bits (b : Nat) (hb : b < 64) :=
    MyersEncoding.reverse_bit (i.regs 0 j)[b] (i.regs 1 j)[b] (i.regs 2 j)[b]
      (by simpa only [BitVec.getElem_and] using congrArg (fun x : Word => x[b]) (i.valid j))
  constructor
  · apply BitVec.eq_of_getElem_eq; intro b hb
    simpa [MyersEncoding.backward] using congrArg Prod.fst (bits b hb)
  · apply BitVec.eq_of_getElem_eq; intro b hb
    simpa [MyersEncoding.backward] using congrArg Prod.snd (bits b hb)

theorem executed (w : World) (on : allowed w) (i : Input) :
    Returns w.features i bytes (Result i.regs) :=
  (returns_iff _ on _ _ _).mpr ⟨code,Hardware.Avx2Leaf.roundtrip _,result i⟩

/-- Bridge a returned lane to the mathematical edit cell, with the caller's
horizontal and merged-match encoding premises stated explicitly. -/
theorem cell_bit (i : Input) (m p : Ymm) (ok : Result i.regs m p)
    (lane : Fin 4) (b : Nat) (hb : b < 64) (v h : Int) (e : Bool)
    (hv : -1 ≤ v ∧ v ≤ 1) (hh : -1 ≤ h ∧ h ≤ 1)
    (ha : (i.regs 0 lane)[b] = (MyersEncoding.horizontal h).1)
    (hm : (i.regs 1 lane)[b] = (MyersEncoding.horizontal h).2)
    (hx : (i.regs 2 lane)[b] = (e || (MyersEncoding.vertical v).1)) :
    ((m lane)[b], (p lane)[b]) = MyersEncoding.vertical (MyersEncoding.cell v h e - h) := by
  have valid := congrArg (fun x : Word => x[b]) (i.valid lane)
  simp only [BitVec.getElem_and,ha,hm] at valid
  rw [(MyersEncoding.transition v h e hv hh).2.1, MyersEncoding.reverse_bit _ _ _ valid,
    (ok lane).1, (ok lane).2]
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, ha, hm, hx]

/-- The two mask expressions used by the C caller satisfy the input
invariant for *any* horizontal match mask. Initial Mv = 0 suffices. -/
theorem masks_valid (pv mv xh : Word) (h : pv &&& mv = 0) :
    let ph := ((mv ||| ~~~(xh ||| pv)) <<< 1) ||| 1
    let mh := (pv &&& xh) <<< 1
    mh &&& ~~~ph = mh := by
  have bit : ∀ p m x : Bool, (p && m) = false →
      ((p && x) && !(m || !(x || p))) = (p && x) := by decide
  dsimp
  apply BitVec.eq_of_getElem_eq
  intro j hj
  cases j with
  | zero => simp [BitVec.getElem_shiftLeft]
  | succ j =>
    have hj' : j < 64 := by omega
    have disjoint := congrArg (fun y : Word => y[j]) h
    simp only [BitVec.getElem_and] at disjoint
    have hbit := disjoint.trans (BitVec.getElem_zero hj')
    simpa [BitVec.getElem_shiftLeft] using bit (pv[j]) (mv[j]) (xh[j]) hbit

theorem masks_preserved (i : Input) (m p : Ymm) (ok : Result i.regs m p) (j : Fin 4) :
    p j &&& m j = 0 := by
  rw [(ok j).1,(ok j).2]
  have bit : ∀ a b x : Bool, (b && a) = b → ((!(x || !a) || b) && (x && !a)) = false := by decide
  apply BitVec.eq_of_getElem_eq
  intro k hk
  have valid := congrArg (fun y : Word => y[k]) (i.valid j)
  simp only [BitVec.getElem_and] at valid
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not]
  exact (bit (i.regs 0 j)[k] (i.regs 1 j)[k] (i.regs 2 j)[k] valid).trans
    (BitVec.getElem_zero hk).symm

theorem correct (w : World) (on : allowed w) : policy.Correct w bytes :=
  ⟨⟨code,Hardware.Avx2Leaf.roundtrip _⟩, executed w on, fun _ _ h => safe h⟩

/-- One fixed legal caller plus arbitrary vector inputs suffices to rule out
shorter competitors. No restriction on the other YMM registers or store split. -/
theorem lower (w : World) (on : allowed w) (bs : Bytes) (h : policy.Functional w bs) :
    5 ≤ bill bs .instructions ∧ 17 ≤ bill bs .bytes := by
  obtain ⟨c,parsed⟩ := h.1
  have gates : 3 ≤ c.logic := by
    apply Vertical.callable_minimum c.pre c.post c.src
    intro s valid
    let i : Input := ⟨Frame.sample,s,valid⟩
    obtain ⟨c',ok,answer⟩ := (returns_iff w.features on i bs (Result s)).mp (h.2 i)
    have eq := Option.some.inj (ok.symm.trans parsed)
    subst c'; exact answer
  have width := Hardware.Avx2Leaf.length_floor bs c parsed
  simp only [bill,body,parsed,Option.map_some,Option.getD_some]; omega

theorem costs : bill bytes .instructions = 5 ∧ bill bytes .bytes = 17 := ⟨rfl,rfl⟩

theorem certificate : Released policy bytes where
  hardwareExact := exact_scope
  correct := correct
  pareto := by
    intro w on _ b h _ m
    obtain ⟨ins,size⟩ := lower w on b ⟨h.1,h.2.1⟩
    cases m
    · exact Nat.not_lt_of_ge ins
    · exact Nat.not_lt_of_ge size
  boundary := by
    intro w on i
    obtain ⟨t,run,abi,_⟩ := executed w on i
    exact ⟨t,run,abi,trivial⟩
  accounted := by intro w on i m; cases m <;> rfl
  runtime := by intro h; contradiction
  safetyFree := fun _ _ b h => ⟨b, ⟨h.1,h.2,fun _ _ e => safe e⟩,
    fun _ _ => Nat.le_refl _,fun _ => Nat.le_refl _⟩

/-- This excludes even correct alternatives with an extra VEX byte. -/
theorem reject_larger (bs : Bytes) (longer : 17 < bs.length) : ¬ Released policy bs := by
  intro h
  have ok := h.correct exampleWorld rfl
  have floor := lower exampleWorld rfl bs ⟨ok.1,ok.2.1⟩
  apply h.pareto exampleWorld rfl sample bytes (correct exampleWorld rfl) _ .bytes longer
  intro m; cases m
  · exact floor.1
  · exact floor.2

/-- Releasing the same function with a cycle target is *impossible* under
these assumptions. A correct longer implementation can be faster. -/
theorem no_runtime_upgrade : ¬ Released {policy with runtimeMinimum := true} bytes := by
  intro h
  let alt : Code := {code with post := [⟨.bor,2,2,2⟩]}
  let w : World := {exampleWorld with cycles := fun _ b => if b.length = 17 then 2 else 1}
  have legal : policy.Correct w (assembleLeaf alt) := by
    refine ⟨⟨alt,Hardware.Avx2Leaf.roundtrip _⟩, ?_, fun _ _ seen => safe seen⟩
    intro i
    exact (returns_iff w.features rfl i _ (Result i.regs)).mpr
      ⟨alt,Hardware.Avx2Leaf.roundtrip _,result i⟩
  have better := h.runtime rfl w rfl sample _ legal
  exact (by decide : ¬ (2 : Nat) ≤ 1) better

end FormLang.Levenshtein.VerticalCall
