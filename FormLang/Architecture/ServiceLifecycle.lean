import FormLang.Architecture.BootQuotaChain
import FormLang.Backend.X64RetirePair

/-!
`end_service` in scripts/serverless/lifecycle.inc at the call boundaries.
Model the forward REPE SCASQ over readable, identity-mapped physical words
(DF clear, no wrap), TCB selection and ordered guards. The reset and quota
bodies have XSteps witnesses. The caller instructions, address translations
for the scan, and the handler at `failed` are not simulated.
-/
namespace FormLang.Architecture.ServiceLifecycle
open Backend.X64 Sys.KBootQuota BootPair

/-- ZF after comparing against zero, stopping on the first mismatch.
The empty suffix retains ZF = 1, including when the final word matched. -/
def scan (mem : Nat → Nat) (p : Nat) : Nat → Bool
  | 0 => true
  | n+1 => if mem p = 0 then scan mem (p+8) n else false

theorem scan_iff (mem : Nat → Nat) (p n : Nat) :
    scan mem p n = true ↔ ∀ k, k < n → mem (p+8*k) = 0 := by
  induction n generalizing p with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan]
    split
    · rename_i eq
      rw [ih]
      constructor
      · intro h k hk
        cases k with
        | zero => exact eq
        | succ k => rw [show p+8*(k+1) = p+8+8*k by omega]; exact h k (by omega)
      · intro h k hk
        rw [show p+8+8*k = p+8*(k+1) by omega]; exact h _ (by omega)
    · rename_i ne
      exact ⟨by intro h; contradiction,fun h => False.elim (ne (h 0 (by omega)))⟩

def lane (rbx : Nat) : Option Bool :=
  if rbx = token false then some false else if rbx = token true then some true else none

/-- `none` is the branch to `failed`, before either quota call. -/
def route (mem : Nat → Nat) (rbx : Nat) : Option Bool :=
  if scan mem (mem (rbx+24)) 1024 then lane rbx else none

theorem dirty {mem : Nat → Nat} {rbx k : Nat} (hk : k < 1024)
    (bad : mem (mem (rbx+24)+8*k) ≠ 0) : route mem rbx = none := by
  unfold route
  exact ite_eq_right fun ok => bad ((scan_iff _ _ _).mp ok k hk)

theorem unknown {mem : Nat → Nat} {rbx : Nat} (a : rbx ≠ token false)
    (b : rbx ≠ token true) : route mem rbx = none := by simp [route,lane,a,b]

/-- RBX is a saved register. The data pointer is *reloaded* after reset. -/
theorem routed {i : Bool} {x y : XSt} (res : Scrub.Low.Result (job i) x y)
    (df : x.df = false) (rbx : x.r 3 = token i)
    (ptr : x.m.mem (token i + 24) = 8*data i) :
    y.df = false ∧ route y.m.mem (y.r 3) = some i := by
  have saved := (res.savedRegs 3 (by decide)).trans rbx
  have base : data i = Scrub.Low.first (job i) := by cases i <;> rfl
  have sep : Scrub.Low.outside (job i) (token i+24) ∧
      8*(Scrub.Low.first (job i)+1024) ≤ token i+24 := by unfold Scrub.Low.outside; cases i <;> decide
  have read := (res.frame _ sep.1 (by intros; omega)).trans ptr
  have clear : scan y.m.mem (8*data i) 1024 = true := by
    apply (scan_iff _ _ _).mpr
    intro k hk
    rw [base,← Nat.mul_add]; exact res.clear k hk
  refine ⟨res.df.trans df,?_⟩
  rw [route,saved,read,ite_eq_left clear]
  cases i <;> rfl

/-- Physical observations after `finish` and the stale `reserve` respectively. -/
def guards (i : Bool) (f z : XSt) : Bool :=
  f.r 0 == 1 && f.m.mem (8*(addr i+1)) == 0 && f.m.mem (8*(addr i+2)) == 1 &&
    f.m.mem (8*(addr i+3)) == 0 && z.r 0 == 0

theorem guards_fail (i : Bool) (f z : XSt) : guards i f z = false ↔
    f.r 0 ≠ 1 ∨ f.m.mem (8*(addr i+1)) ≠ 0 ∨ f.m.mem (8*(addr i+2)) ≠ 1 ∨
    f.m.mem (8*(addr i+3)) ≠ 0 ∨ z.r 0 ≠ 0 := by
  simp only [guards, Bool.and_eq_false_iff, or_assoc]
  simp

/-- Partial observations of a failed path need not describe successful calls:
only observations after matching guards affect the branch. -/
def endService (mem : Nat → Nat) (rbx : Nat) (f z : XSt) : Option Bool := do
  let i ← route mem rbx
  if guards i f z then some i else none

theorem failed (mem : Nat → Nat) (rbx : Nat) (f z : XSt) :
    endService mem rbx f z = none ↔ route mem rbx = none ∨
      ∃ i, route mem rbx = some i ∧ guards i f z = false := by
  cases h : route mem rbx <;> simp [endService,h]

theorem guards_pass {i : Bool} {x f z : XSt} {n fuel}
    (done : Held n i fuel true) (finish : Quota.Low.Post x f i n 1)
    (replay : Quota.Low.Post (Quota.Low.reenter i f) z i n 0) : guards i f z = true := by
  have row (k : Nat) (hk : k ≤ 3) : f.m.mem (8*(addr i+k)) = n (addr i+k) := by
    apply finish.view
    have bounds : 0xc0040 ≤ addr i ∧ addr i + 3 < 0xc0040 + 14 := by cases i <;> decide
    exact .inr (by omega)
  rw [guards,finish.decision,replay.decision,row 1 (by decide),row 2 (by decide),
    row 3 (by decide),done.2.2.phase,done.2.2.epoch,done.2.2.charge]
  rfl

/-- Recover the exact intermediate row from the native pair, whose interface
quantifies existentially over the first call's logical post-state. -/
private theorem finish_post {b r m i n x f u} (gate : PairedImage.accept b)
    (entry : Quota.Low.Entry x m i) (call : Call r i .finish m n 1)
    (effect : Quota.Low.Effect b i .finish x f u 1) : Quota.Low.Post x f i n 1 := by
  obtain ⟨body,k,dec,run,stop,_⟩ := effect
  obtain ⟨other,y,_,dec',run',_,post⟩ := Quota.Low.execute gate entry call
  have eq : body = other := by injection dec.1.symm.trans dec'.1
  subst other
  obtain ⟨rfl,_⟩ := ret_det stop run run'
  exact post

/-- For either lane, obtain a successful path from a live reservation and
the reset result, not from hypotheses on the observed decisions. At quota
entry the caller must establish the selected CUR and the native ABI. -/
theorem complete {b i x y m fuel} (gate : PairedImage.accept b) (r : Nat → Nat)
    (live : Held m i fuel false) (res : Scrub.Low.Result (job i) x y)
    (df : x.df = false) (rbx : x.r 3 = token i)
    (ptr : x.m.mem (token i + 24) = 8*data i)
    (same : ∀ k, Scrub.Low.outside (job i) (8*k) → x.m.mem (8*k) = m k) :
    ∃ w n, Reset r m (data i) 1024 w ∧
      (∀ k, Scrub.Low.outside (job i) (8*k) → y.m.mem (8*k) = w k) ∧
      Held n i fuel true ∧ Same (!i) m n ∧ BootQuotaChain.NoReplay n i ∧
      y.df = false ∧ route y.m.mem (y.r 3) = some i ∧
      ∀ a, Quota.Low.Entry a (select w i) i → ∃ f z,
        Quota.Low.Effect b i .finish a f n 1 ∧
        Quota.Low.Effect b i .reserve (Quota.Low.reenter i f) z n 0 ∧
        endService y.m.mem (y.r 3) f z = some i := by
  obtain ⟨df',ok⟩ := routed res df rbx ptr
  obtain ⟨n,retired,done,peer,_⟩ := retire r live
  obtain ⟨w,reset,pair⟩ := Quota.Low.retire gate retired
  refine ⟨w,n,reset,Scrub.Low.quota_reset res same reset,done,peer,
    BootQuotaChain.noReplay done,df',ok,?_⟩
  intro a entry
  obtain ⟨f,z,u,first,_,second,_⟩ := pair a entry
  obtain ⟨w',reset',call,_⟩ := retired
  obtain ⟨_,_,_,eq⟩ := reset
  obtain ⟨_,_,_,eq'⟩ := reset'
  have heq : w = w' := funext fun j => (eq j).trans (eq' j).symm
  rw [← heq] at call
  have post := finish_post gate entry call first
  refine ⟨f,z,?_,second,?_⟩
  · obtain ⟨p,k,d,e,s,_⟩ := first
    exact ⟨p,k,d,e,s,post⟩
  · obtain ⟨_,_,_,_,_,replay⟩ := second
    simp [endService,ok,guards_pass done post replay]

/-- Non-vacuity at the call boundaries: a reset entry suffices. Use the
existing quota seed to stage a supervisor context for the selected logical
memory. This is not continuous execution of the intervening assembly. -/
theorem run {b i x fuel} (gate : PairedImage.accept b) (r : Nat → Nat)
    (call : Scrub.Low.Call (job i) x) (df : x.df = false) (rbx : x.r 3 = token i)
    (ptr : x.m.mem (token i + 24) = 8*data i)
    (live : Held (fun k => x.m.mem (8*k)) i fuel false)
    (fits : Quota.Low.Fits (fun k => x.m.mem (8*k))) :
    ∃ y w n f z, XSteps Scrub.reset 0 x 28 y 11283 ∧
      Reset r (fun k => x.m.mem (8*k)) (data i) 1024 w ∧
      Quota.Low.Effect b i .finish (Quota.Low.seed (select w i) i) f n 1 ∧
      Quota.Low.Effect b i .reserve (Quota.Low.reenter i f) z n 0 ∧
      endService y.m.mem (y.r 3) f z = some i ∧ Held n i fuel true ∧
      Same (!i) (fun k => x.m.mem (8*k)) n ∧ BootQuotaChain.NoReplay n i := by
  obtain ⟨y,path,_,res⟩ := Scrub.Low.wrapped call
  obtain ⟨w,n,reset,_,done,peer,reject,_,_,pair⟩ :=
    complete gate r live res df rbx ptr (fun _ _ => rfl)
  have entry : Quota.Low.Entry (Quota.Low.seed (select w i) i) (select w i) i := by
    obtain ⟨_,_,_,eq⟩ := reset
    apply Quota.Low.witness
    · intro k hk
      unfold select Isa.upd
      split
      · cases i <;> decide
      rw [eq]
      split
      · decide
      exact fits k hk
    · have off : Sys.KBootQuota.saved i ≠ base + Sys.Kernel.CUR ∧
          Sys.KBootQuota.saved i < data i := by cases i <;> decide
      rw [select,Isa.upd,ite_eq_right off.1,eq,ite_eq_right (by omega),live.1]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right live.2.1 1) (by decide)
  obtain ⟨f,z,finish,replay,ok⟩ := pair _ entry
  exact ⟨y,w,n,f,z,path,reset,finish,replay,ok,done,peer,reject⟩

end FormLang.Architecture.ServiceLifecycle
