import FormLang.Sys.TsoSC
import FormLang.Sys.TsoRust

/-!
# M4.3: structural certification and exact fence-deletion witnesses

Failure of a fast sufficient condition is NOT proof of necessity. For a finite
litmus, `Site.witnesses` reports precisely the new observations from deleting
one fence, holding all other code fixed. It does not minimize a program or
justify simultaneously deleting multiple individually redundant fences.
-/
namespace FormLang.Sys.Tso.SC

/-- Do not silently drop a branch, loop, or unsupported width. -/
def checkSys (m : Sys α) : Bool := ((thread m).map (scan .clean)).getD false

theorem checkSys_iff (m : Sys α) : checkSys m ↔ ∃ p, thread m = some p ∧ scan .clean p := by
  unfold checkSys
  cases thread m <;> simp

theorem init_iff (ps : List (List TOp)) : check (init ps) ↔ ∀ p ∈ ps, scan .clean p := by
  simp [check,init]

/-- Lift the scan through the same projected-block contract as Rust.reachClaim. -/
def rustClaim (sc : Rust.ScStore) (emit : Rust.Emitter) (ps : List (List Rust.Atomic))
    (ok : check (init (ps.map (Rust.model sc)))) (d : Cfg) : Claim where
  ledger := [(Rust.contract sc emit).assumption]
  concl := Final d → (Reach (init (ps.map emit)) d ↔ Runs (init (ps.map emit)) d)
  proof h := by
    rw [(Rust.contract_iff sc emit).mp (h _ (by simp))]
    exact final_iff ok

/-- Sufficient at the projected machine boundary, not a Rust source-order rule.
No ordinary store can leave a buffer pending at a later load. -/
def drainsStore : Rust.Atomic → Prop
  | .store .seqCst .. => True
  | .store .. => False
  | _ => True

theorem rust_drained (sc : Rust.ScStore) (ps : List (List Rust.Atomic))
    (ok : ∀ p ∈ ps, ∀ op ∈ p, drainsStore op) : check (init (ps.map (Rust.model sc))) := by
  apply (init_iff _).mpr
  intro code h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  have a := ok p hp
  clear hp h
  induction p with
  | nil => rfl
  | cons x p ih =>
    have hx := a x (by simp)
    have tail := ih (fun y hy => a y (by simp [hy]))
    unfold Rust.model at *
    rw [List.flatMap_cons]
    cases x with
    | store o _ _ _ => cases o <;> cases sc <;> first | exact tail | contradiction
    | fence o => cases o <;> exact tail
    | _ => exact tail

theorem rust_drained_iff (sc : Rust.ScStore) (ps : List (List Rust.Atomic))
    (ok : ∀ p ∈ ps, ∀ op ∈ p, drainsStore op) {d : Cfg} (fin : Final d) :
    Reach (init (ps.map (Rust.model sc))) d ↔ Runs (init (ps.map (Rust.model sc))) d :=
  final_iff (rust_drained sc ps ok) fin

/-- One distinguished MFENCE insertion point, with arbitrary initial registers,
other threads, and memory. Require a terminating baseline to avoid vacuity. -/
structure Site where
  left : List Th
  pre : List TOp
  post : List TOp
  right : List Th
  regs : M := r0
  mem : M := fun _ => 0

def Site.cfg (s : Site) (keep : Bool) : Cfg :=
  ⟨s.left ++ ⟨s.pre ++ (if keep then [.mfence] else []) ++ s.post,s.regs,[]⟩ :: s.right,s.mem⟩

def outcomes (obs : Cfg → α) (c : Cfg) : List α :=
  ((reachList (measure c) c).filter fun d => decide (Final d)).map obs

theorem mem_outcomes {obs : Cfg → α} {c : Cfg} {x : α} :
    x ∈ outcomes obs c ↔ ∃ d, Reach c d ∧ Final d ∧ obs d = x := by
  simp only [outcomes,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨d,⟨h,f⟩,e⟩; exact ⟨d,reach_of_mem h,f,e⟩
  · rintro ⟨d,h,f,e⟩; exact ⟨d,⟨reach_mem_reachList h _ (Nat.le_refl _),f⟩,e⟩

def Site.witnesses [DecidableEq α] (s : Site) (obs : Cfg → α) : List α :=
  let baseline := outcomes obs (s.cfg true)
  if baseline.isEmpty then [] else
    (outcomes obs (s.cfg false)).filter fun x => decide (x ∉ baseline)

theorem Site.witness_iff [DecidableEq α] (s : Site) (obs : Cfg → α) (x : α) :
    x ∈ s.witnesses obs ↔ (∃ d, Reach (s.cfg true) d ∧ Final d) ∧
      (∃ d, Reach (s.cfg false) d ∧ Final d ∧ obs d = x) ∧
      ∀ d, Reach (s.cfg true) d → Final d → obs d ≠ x := by
  have nonempty : (outcomes obs (s.cfg true)).isEmpty = false ↔
      ∃ d, Reach (s.cfg true) d ∧ Final d := by
    have aux (l : List α) : l.isEmpty = false ↔ ∃ x, x ∈ l := by cases l <;> simp
    rw [aux]
    simp only [mem_outcomes]
    constructor
    · rintro ⟨_,d,h,f,_⟩; exact ⟨d,h,f⟩
    · rintro ⟨d,h,f⟩; exact ⟨_,d,h,f,rfl⟩
  rw [← nonempty]
  cases h : (outcomes obs (s.cfg true)).isEmpty <;> simp [witnesses,h,mem_outcomes]

def sbSite (first : Bool) : Site :=
  let x : Th := ⟨[stX,.mfence,ldY 4],r0,[]⟩
  let y : Th := ⟨[stY,.mfence,ldX 4],r0,[]⟩
  if first then ⟨[],[stX],[ldY 4],[y],r0,fun _ => 0⟩
  else ⟨[x],[stY],[ldX 4],[],r0,fun _ => 0⟩

def pair (c : Cfg) := (reg c 0 4, reg c 1 4)

/-- Each fence independently excludes a real forbidden outcome. -/
theorem dekker_both_needed (first : Bool) :
    (0,0) ∈ (sbSite first).witnesses pair := by cases first <;> decide +kernel

theorem regression :
    checkSys sbSys = true ∧ check (sb [] []) = false ∧
    check (sb [.mfence] []) = false ∧ check sbX ∧ check sbC ∧
    scan .clean [stX,ldX 4] ∧
    scan .clean [stX,.basic (.li 1 1),ldX 4] = false ∧
    scan .clean [stX,ldX 1,ldX 4] = false ∧
    scan .clean [stX,.xadd 5 1 3,ldY 4] := by decide +kernel

/-- The same syntactic hazard in isolation does not require a fence. -/
theorem solo_redundant :
    (Site.mk [] [stX] [ldY 4] [] r0 (fun _ => 0)).witnesses pair = [] := by decide +kernel

end FormLang.Sys.Tso.SC
