import FormLang.Sys.ByteMem

/-!
Serialized datagrams. Trusted ingress selects the directed channel and GP,
and supplies independent live send/read and receive/write credits (r2,r3,
zero revokes). Neither credit can enlarge the installed window. r0 is the
untrusted declared byte length, r1 the actual frame extent. r16 returns the
exact delivered length or zero. r0 and r16..21 are private clobbers.
-/
namespace FormLang.Sys.KPacket
open Isa ByteMem

abbrev Tenant := Fin 65536

def Own (j : Tenant) (x : Nat) := 4096*j.val ≤ x ∧ x < 4096*j.val + 4096

structure Grant where
  owner : Tenant
  offset : Nat
  size : Nat
  fits : offset + size ≤ 4096

structure Channel where
  src : Grant
  dst : Grant
  apart : src.owner ≠ dst.owner

def Grant.base (g : Grant) := 4096*g.owner.val + g.offset
def Grant.allows (g : Grant) (x : Nat) := g.base ≤ x ∧ x < g.base + g.size

theorem Grant.owned {g : Grant} {x} (h : g.allows x) : Own g.owner x := by
  have := g.fits
  unfold allows base at h
  unfold Own
  omega

theorem exclusive {i j : Tenant} {x} (ne : i ≠ j) (a : Own i x) : ¬ Own j x := by
  have : i.val ≠ j.val := fun e => ne (Fin.ext e)
  unfold Own at *
  omega

def Valid (p : Channel) (s : MSt) :=
  0 < s.regs 0 ∧ s.regs 0 = s.regs 1 ∧ s.regs 0 ≤ 1500 ∧
  s.regs 0 ≤ p.src.size ∧ s.regs 0 ≤ p.dst.size ∧
  s.regs 0 ≤ s.regs 2 ∧ s.regs 0 ≤ s.regs 3
instance (p s) : Decidable (Valid p s) := by unfold Valid; infer_instance

private def setup (p : Channel) : Stmt :=
  .seq (.basic (.li 16 0)) <|
  .seq (.basic (.li 17 (min 1500 (min p.src.size p.dst.size)))) <|
  -- Clamp with a - (a - b) = min a b. Never sum untrusted lengths.
  .seq (.basic (.sub 18 17 2)) <|
  .seq (.basic (.sub 17 17 18)) <|
  .seq (.basic (.sub 18 17 3)) <|
  .seq (.basic (.sub 17 17 18)) <|
  .seq (.basic (.sub 17 0 17)) <|
  .seq (.basic (.sub 18 0 1)) <|
  .seq (.basic (.sub 19 1 0)) <|
  .seq (.basic (.li 20 p.src.base)) (.basic (.li 21 p.dst.base))

private def moveByte : Stmt :=
  .seq (.basic (.ldw .b1 18 20)) <|
  .seq (.basic (.stw .b1 21 18)) <|
  .seq (.basic (.add 20 20 17)) <|
  .seq (.basic (.add 21 21 17)) (.basic (.sub 0 0 17))

private def deliver : Stmt :=
  .seq (.basic (.add 16 0 16)) <|
  .seq (.basic (.li 17 1)) (.whilenz 0 moveByte)

private def check : Stmt :=
  .ifz 0 .skip (.ifz 17 (.ifz 18 (.ifz 19 deliver .skip) .skip) .skip)

def transfer (p : Channel) : Sys Exp := do
  emit (setup p)
  emit check
  return arg 16

abbrev code (p : Channel) := compile (gen (transfer p))

/-- A rejected call cannot even load and discard a byte. -/
def Safe (p : Channel) (s : MSt) : Basic → MSt → Prop
  | .ldw .b1 _ a, t => Valid p s ∧ p.src.allows (t.regs a) ∧ t.regs a < p.src.base + s.regs 0
  | .stw .b1 a _, t => Valid p s ∧ p.dst.allows (t.regs a) ∧ t.regs a < p.dst.base + s.regs 0
  | .ld .., _ | .st .., _ | .ldw .., _ | .stw .., _ => False
  | _, _ => True

abbrev Bytes := Nat → Nat

def copied (p : Channel) (m : Bytes) (n x : Nat) :=
  if p.dst.base ≤ x ∧ x < p.dst.base + n then m (p.src.base + (x - p.dst.base)) else m x

private theorem packed (m : Bytes) (x v : Nat) (hv : v < 256) :
    upd (wordView m) (x/8) (putB (wordView m (x/8)) (x%8) 1 v) = wordView (upd m x v) := by
  have e : wrLE SW.b1.bytes m x v = upd m x v := by
    change upd m x (v % 256) = _
    rw [Nat.mod_eq_of_lt hv]
  rw [← e]
  funext w
  unfold wordView upd
  rw [rdLE_wrLE_sub .b1 m x v w (by change x % 1 = 0; omega)]
  split
  · subst w; rfl
  · rfl

private theorem nextByte (p : Channel) (m : Bytes) (wf : WF m) (i : Nat)
    (a : i < p.src.size) (b : i < p.dst.size) :
    let w := wordView (copied p m i)
    let x := p.src.base + i
    let y := p.dst.base + i
    upd w (y/8) (putB (w (y/8)) (y%8) 1 (getB (w (x/8)) (x%8) 1)) =
      wordView (copied p m (i+1)) := by
  intro w x y
  have good : WF (copied p m i) := by intro z; unfold copied; split <;> apply wf
  have read : getB (w (x/8)) (x%8) 1 = copied p m i x := (byte_of_wordView _ good x).symm
  have own : p.src.allows x := by unfold Grant.allows x; omega
  have outside := exclusive p.apart (Grant.owned own)
  have unchanged : copied p m i x = m x := by
    unfold copied
    split
    · exact False.elim (outside (Grant.owned (g := p.dst) (by unfold Grant.allows; omega)))
    · rfl
  rw [read, unchanged, packed _ _ _ (wf x)]
  congr 1
  funext z
  by_cases h : z = y
  · subst z; simp [upd,copied,y,x]
  · have e : (p.dst.base ≤ z ∧ z < p.dst.base + (i+1)) ↔ (p.dst.base ≤ z ∧ z < p.dst.base + i) := by
      unfold y at h; omega
    simp [upd,h,copied,e]

private def Inv (p : Channel) (m : Bytes) (n k : Nat) (t : MSt) :=
  k ≤ n ∧ t.regs 0 = k ∧ t.regs 16 = n ∧ t.regs 17 = 1 ∧
  t.regs 20 = p.src.base + (n-k) ∧ t.regs 21 = p.dst.base + (n-k) ∧
  t.mem = wordView (copied p m (n-k))

private theorem step {p s m} (ok : Valid p s) (wf : WF m) (k : Nat) (t : MSt)
    (h : Inv p m (s.regs 0) (k+1) t) : t.regs 0 ≠ 0 ∧
    ∃ u, GEval (Safe p s) moveByte t u (scost moveByte) ∧ Inv p m (s.regs 0) k u := by
  obtain ⟨le,r,v,one,x,y,mem⟩ := h
  have a := ok.2.2.2.1
  have b := ok.2.2.2.2.1
  refine ⟨by omega,_,gstraight _ _ ?_,?_⟩
  · simp [moveByte,GOk,Safe,srun,execB,upd,ok,x,y,Grant.allows]; omega
  · have e : s.regs 0 - k = s.regs 0 - (k+1) + 1 := by omega
    simp [Inv,moveByte,srun,execB,upd,r,v,one,x,y,mem,SW.bytes,e,Nat.add_assoc,
      show k ≤ s.regs 0 by omega]
    exact nextByte p m wf _ (by omega) (by omega)

private def pass (t : MSt) := t.regs 0 ≠ 0 ∧ t.regs 17 = 0 ∧ t.regs 18 = 0 ∧ t.regs 19 = 0

private theorem validation (p : Channel) (s : MSt) : pass (srun (setup p) s) ↔ Valid p s := by
  simp [pass,setup,srun,execB,upd,Valid]
  omega

private theorem reject {p s t} (bad : ¬ pass t) : ∃ c, GEval (Safe p s) check t t c := by
  by_cases a : t.regs 0 = 0
  · exact ⟨_,.ifz_z a .skip⟩
  by_cases b : t.regs 17 = 0
  · by_cases d : t.regs 18 = 0
    · have e : t.regs 19 ≠ 0 := fun h => bad ⟨a,b,d,h⟩
      exact ⟨_,.ifz_nz a (.ifz_z b (.ifz_z d (.ifz_nz e .skip)))⟩
    · exact ⟨_,.ifz_nz a (.ifz_z b (.ifz_nz d .skip))⟩
  · exact ⟨_,.ifz_nz a (.ifz_nz b .skip)⟩

def count (p : Channel) (s : MSt) := if Valid p s then s.regs 0 else 0

private theorem empty (p : Channel) (m : Bytes) : copied p m 0 = m := by
  funext x; unfold copied; split <;> first | rfl | omega

/-- Total execution, including failed calls, with a guard at every executed basic. -/
theorem transfer_run (p : Channel) (s : MSt) {m : Bytes} (wf : WF m) (view : s.mem = wordView m) :
    ∃ t c, GEval (Safe p s) (gen (transfer p)) s t c ∧ t.regs 16 = count p s ∧
      t.mem = wordView (copied p m (count p s)) := by
  have pre := gstraight (g := Safe p s) (setup p) s (by simp [setup,GOk,Safe])
  change ∃ t c, GEval _ (.seq (setup p) check) s t c ∧ _
  by_cases ok : Valid p s
  · obtain ⟨a,b,d,e⟩ := (validation p s).mpr ok
    let u := execB (.li 17 1) (execB (.add 16 0 16) (srun (setup p) s))
    have init : Inv p m (s.regs 0) (s.regs 0) u := by
      simp [Inv,u,setup,srun,execB,upd,empty,view]
    obtain ⟨t,loop,fin⟩ := gwhile_exact (Inv p m (s.regs 0)) (fun _ h => h.2.1)
      (step ok wf) _ u init
    have run : GEval (Safe p s) check (srun (setup p) s) t _ :=
      .ifz_nz a (.ifz_z b (.ifz_z d (.ifz_z e (.seq (.basic trivial) (.seq (.basic trivial) loop)))))
    refine ⟨_,_,.seq pre run,?_,?_⟩
    · simpa [count,ok] using fin.2.2.1
    · simpa [count,ok] using fin.2.2.2.2.2.2
  · obtain ⟨_,no⟩ := reject (p := p) (s := s) (mt (validation p s).mp ok)
    refine ⟨_,_,.seq pre no,?_,?_⟩ <;> simp [count,ok,setup,srun,execB,upd,view,empty]

theorem terminates (p : Channel) (s : MSt) {m} (wf : WF m) (view : s.mem = wordView m) :
    ∃ t c, Steps (code p) 0 s (code p).length t c := by
  obtain ⟨_,_,h,_⟩ := transfer_run p s wf view
  exact ⟨_,_,sys_correct _ h.eval⟩

theorem contract {p s t c m} (run : Steps (code p) 0 s (code p).length t c)
    (wf : WF m) (view : s.mem = wordView m) :
    GEval (Safe p s) (gen (transfer p)) s t c ∧ t.regs 16 = count p s ∧
      t.mem = wordView (copied p m (count p s)) := by
  obtain ⟨_,_,e,h⟩ := transfer_run p s wf view
  obtain ⟨rfl,rfl⟩ := Steps.det (by simp [fetch]) run (sys_correct _ e.eval)
  exact ⟨e,h⟩

theorem no_partial {p s t c m} (run : Steps (code p) 0 s (code p).length t c)
    (wf : WF m) (view : s.mem = wordView m) (bad : ¬ Valid p s) :
    t.regs 16 = 0 ∧ t.mem = s.mem := by
  simpa [count,bad,empty,view] using (contract run wf view).2

/-- Pointwise postcondition including sub-word neighbors, not just a word frame. -/
theorem byte_result {p s t c m} (run : Steps (code p) 0 s (code p).length t c)
    (wf : WF m) (view : s.mem = wordView m) (x : Nat) :
    getB (t.mem (x/8)) (x%8) 1 = copied p m (count p s) x := by
  rw [(contract run wf view).2.2]
  exact (byte_of_wordView _ (by intro z; unfold copied; split <;> apply wf) x).symm

theorem delivered {p s t c m} (run : Steps (code p) 0 s (code p).length t c)
    (wf : WF m) (view : s.mem = wordView m) (ok : Valid p s) {i} (hi : i < s.regs 0) :
    let x := p.dst.base + i
    getB (t.mem (x/8)) (x%8) 1 = m (p.src.base + i) := by
  intro x; rw [byte_result run wf view]; simp [copied,x,count,ok,hi]

theorem frame {p s t c m} (run : Steps (code p) 0 s (code p).length t c)
    (wf : WF m) (view : s.mem = wordView m) {x} (outside : ¬ p.dst.allows x) :
    getB (t.mem (x/8)) (x%8) 1 = m x := by
  rw [byte_result run wf view]
  have le : count p s ≤ p.dst.size := by
    unfold count; split
    · exact ‹Valid p s›.2.2.2.2.1
    · omega
  unfold Grant.allows at outside
  unfold copied; split <;> first | rfl | omega

/-- Even a discarded access must be in the proper owner's live slice.
The guard is checked on the intermediate state, against the original credits. -/
def Confined (p : Channel) (s : MSt) : Basic → MSt → Prop
  | .ldw .b1 _ a, t => ∃ i, t.regs a = p.src.base + i ∧ i < s.regs 2 ∧
      i < p.src.size ∧ ∀ j, j ≠ p.src.owner → ¬ Own j (t.regs a)
  | .stw .b1 a _, t => ∃ i, t.regs a = p.dst.base + i ∧ i < s.regs 3 ∧
      i < p.dst.size ∧ ∀ j, j ≠ p.dst.owner → ¬ Own j (t.regs a)
  | .ld .., _ | .st .., _ | .ldw .., _ | .stw .., _ => False
  | _, _ => True

theorem confinement {p s t c m} (run : Steps (code p) 0 s (code p).length t c)
    (wf : WF m) (view : s.mem = wordView m) :
    GEval (Confined p s) (gen (transfer p)) s t c := by
  apply GEval.mono _ (contract run wf view).1
  intro b u h
  cases b <;> try exact h
  all_goals
    rename_i k _ _
    cases k <;> try exact h
    obtain ⟨ok,grant,lt⟩ := h
    have own := Grant.owned grant
    unfold Grant.allows at grant
    unfold Valid at ok
    simp only [Confined]
    obtain ⟨i,eq⟩ := Nat.exists_eq_add_of_le grant.1
    refine ⟨i, eq, ?_, ?_, fun j ne => exclusive ne.symm own⟩
    all_goals omega

/-- Changing any bytes outside the granted source cannot influence the
receipt or any byte delivered, even with different initial destination data. -/
theorem read_isolation {p s t s' t' c c' m m'}
    (left : Steps (code p) 0 s (code p).length t c)
    (right : Steps (code p) 0 s' (code p).length t' c')
    (wf : WF m) (view : s.mem = wordView m) (wf' : WF m') (view' : s'.mem = wordView m')
    (args : ∀ r, r < 4 → s.regs r = s'.regs r)
    (agree : ∀ i, i < p.src.size → i < s.regs 2 → m (p.src.base+i) = m' (p.src.base+i)) :
    t.regs 16 = t'.regs 16 ∧ ∀ i, i < t.regs 16 →
      let x := p.dst.base + i
      getB (t.mem (x/8)) (x%8) 1 = getB (t'.mem (x/8)) (x%8) 1 := by
  have same : Valid p s ↔ Valid p s' := by
    simp only [Valid,args 0 (by decide),args 1 (by decide),args 2 (by decide),args 3 (by decide)]
  rw [(contract left wf view).2.1,(contract right wf' view').2.1]
  constructor
  · simp only [count,same,args 0 (by decide)]
  intro i hi x
  unfold count at hi
  split at hi
  · rename_i ok
    have hi' := hi
    rw [args 0 (by decide)] at hi'
    rw [delivered left wf view ok hi,delivered right wf' view' (same.mp ok) hi']
    unfold Valid at ok
    exact agree i (by omega) (by omega)
  · omega

end FormLang.Sys.KPacket
