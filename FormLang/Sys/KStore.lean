import FormLang.Sys.Core

/-!
Volatile word store. Trusted dispatch selects the code specialized to a grant,
not from the claimed owner. GP names a protected, initialized 256 × 64 word
arena. Serialize calls and scrub rows before reuse. No durable state.
Inputs r0..3: claimed owner, word offset, operation (0 read / 1 write), data.
Outputs r16,r2 (SysV RAX,RDX): success bit and read value (otherwise zero).
-/
namespace FormLang.Sys.KStore
open Isa

abbrev Tenant := Fin 256
structure Cap where
  owner : Tenant
  limit : Fin 65
  writable : Bool

def base (j : Tenant) := 64 * j.val
def Own (j : Tenant) (w : Nat) := base j ≤ w ∧ w < base j + 64
def Granted (g : Cap) (w : Nat) := base g.owner ≤ w ∧ w < base g.owner + g.limit.val

theorem bounded {g : Cap} {w} (h : Granted g w) : Own g.owner w ∧ w < 256 * 64 := by
  unfold Granted base at h
  unfold Own base
  omega

theorem disjoint {j k : Tenant} (ne : j ≠ k) {w} (a : Own j w) : ¬ Own k w := by
  have : j.val ≠ k.val := fun e => ne (Fin.ext e)
  unfold Own base at a ⊢
  omega

private def access (g : Cap) : Stmt :=
  .seq (.basic (.li 18 (base g.owner))) <|
  .seq (.basic (.add 18 18 1)) <|
  .ifz 17 (.seq (.basic (.ld 2 18)) (.basic (.li 16 1))) <|
  if g.writable then
    .seq (.basic (.li 19 1)) <|
    .seq (.basic (.sub 17 17 19)) <|
    .ifz 17 (.seq (.basic (.st 18 3)) (.basic (.li 16 1))) (.asm [])
  else .asm []

private def body (g : Cap) : Stmt :=
  .seq (.basic (.li 16 0)) <|
  .seq (.basic (.sub 17 2 16)) <|
  .seq (.basic (.li 2 0)) <|
  .seq (.basic (.li 18 g.owner.val)) <|
  .seq (.basic (.sub 19 0 18)) <|
  .seq (.basic (.sub 20 18 0)) <|
  -- Sum of two saturating differences is the absolute difference.
  .seq (.basic (.add 19 19 20)) <|
  .ifz 19
    (.seq (.basic (.li 18 g.limit.val)) <|
     .seq (.basic (.sub 19 18 1)) <|
     .ifz 19 (.asm []) (access g)) (.asm [])

def syscall (g : Cap) : Sys (Exp × Exp) := do
  emit (body g)
  return (arg 16, arg 2)

abbrev code (g : Cap) := compile (gen (syscall g))
abbrev Run (g : Cap) (s t : MSt) (c : Cost Res) := Steps (code g) 0 s (code g).length t c

def Valid (g : Cap) (s : MSt) := s.regs 0 = g.owner.val ∧ s.regs 1 < g.limit.val

def spec (g : Cap) (s : MSt) : Nat × Nat × (Nat → Nat) :=
  let w := base g.owner + s.regs 1
  if s.regs 0 = g.owner.val ∧ s.regs 1 < g.limit.val then
    if s.regs 2 = 0 then (1,s.mem w,s.mem)
    else if s.regs 2 = 1 ∧ g.writable then (1,0,upd s.mem w (s.regs 3))
    else (0,0,s.mem)
  else (0,0,s.mem)

private theorem execute (g : Cap) (s : MSt) :
    ∃ p, exec 24 (body g) s = some p ∧ (p.1.regs 16,p.1.regs 2,p.1.mem) = spec g s := by
  suffices (match exec 24 (body g) s with
    | none => False
    | some (t,_) => (t.regs 16,t.regs 2,t.mem) = spec g s) by
    cases h : exec 24 (body g) s with
    | none => simp [h] at this
    | some p => exact ⟨p,rfl,by simpa [h] using this⟩
  simp [body,access,exec,execB,upd,spec]
  by_cases a : s.regs 0 = g.owner.val
  case neg =>
    have e : ¬ (s.regs 0 - g.owner.val = 0 ∧ g.owner.val - s.regs 0 = 0) := by omega
    simp [a,e,upd]
  simp [a]
  by_cases b : s.regs 1 < g.limit.val
  case neg =>
    have e : g.limit.val - s.regs 1 = 0 := by omega
    simp [b,e,upd]
  have e : g.limit.val - s.regs 1 ≠ 0 := by omega
  simp [b,e]
  by_cases r : s.regs 2 = 0
  · simp [r,upd]
  by_cases f : g.writable = true
  case neg => simp [r,f,exec,upd]
  by_cases d : s.regs 2 = 1
  · simp [d,f,exec,execB,upd]
  have n : s.regs 2 - 1 ≠ 0 := by omega
  simp [r,f,d,n,exec,execB,upd]

theorem terminates (g : Cap) (s : MSt) : ∃ t c, Run g s t c := by
  obtain ⟨⟨t,c⟩,he,_⟩ := execute g s
  exact ⟨t,c,sys_correct (syscall g) (exec_sound _ _ _ _ _ he)⟩

theorem contract {g s t c} (run : Run g s t c) :
    (t.regs 16,t.regs 2,t.mem) = spec g s := by
  obtain ⟨⟨u,d⟩,he,h⟩ := execute g s
  obtain ⟨rfl,rfl⟩ := Steps.det (by simp [fetch]) run
    (sys_correct (syscall g) (exec_sound _ _ _ _ _ he))
  exact h

theorem reject {g s t c} (run : Run g s t c)
    (bad : s.regs 0 ≠ g.owner.val ∨ g.limit.val ≤ s.regs 1 ∨ 1 < s.regs 2 ∨
      (s.regs 2 = 1 ∧ g.writable = false)) :
    t.regs 16 = 0 ∧ t.regs 2 = 0 ∧ t.mem = s.mem := by
  have h := contract run
  have e : spec g s = (0,0,s.mem) := by
    unfold spec
    repeat' first | rfl | split | omega | simp_all
  simpa [e] using h

theorem read_word {g s t c} (run : Run g s t c) (ok : Valid g s) (op : s.regs 2 = 0) :
    t.regs 16 = 1 ∧ t.regs 2 = s.mem (base g.owner + s.regs 1) ∧ t.mem = s.mem := by
  simpa [spec,ok.1,ok.2,op] using contract run

theorem write_word {g s t c} (run : Run g s t c) (ok : Valid g s)
    (op : s.regs 2 = 1) (rw : g.writable = true) :
    t.regs 16 = 1 ∧ t.regs 2 = 0 ∧ t.mem = upd s.mem (base g.owner + s.regs 1) (s.regs 3) := by
  simpa [spec,ok.1,ok.2,op,rw] using contract run

private theorem inside {g : Cap} {s : MSt} (ok : Valid g s) :
    Granted g (base g.owner + s.regs 1) :=
  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ok.2 _⟩

theorem frame {g s t c} (run : Run g s t c) {w} (out : ¬ Granted g w) :
    t.mem w = s.mem w := by
  by_cases ok : Valid g s
  · have ne : w ≠ base g.owner + s.regs 1 := fun e => out (e.symm ▸ inside ok)
    have h := contract run
    simp only [spec,ok.1,ok.2,and_self,ite_true] at h
    split at h
    · rw [(Prod.mk.inj (Prod.mk.inj h).2).2]
    · split at h <;> rw [(Prod.mk.inj (Prod.mk.inj h).2).2] <;> simp [upd,ne]
  · unfold Valid at ok
    rw [(reject run (by omega)).2.2]

theorem write_isolation {g s t c} (run : Run g s t c) {k w}
    (other : k ≠ g.owner) (peer : Own k w) : t.mem w = s.mem w :=
  frame run fun h => disjoint other peer (bounded h).1

/-- Changing any memory outside the grant cannot affect either reply word. -/
theorem read_isolation {g s t c s' t' c'} (run : Run g s t c) (run' : Run g s' t' c')
    (args : ∀ i, i < 4 → s.regs i = s'.regs i)
    (localEq : ∀ w, Granted g w → s.mem w = s'.mem w) :
    (t.regs 16,t.regs 2) = (t'.regs 16,t'.regs 2) := by
  let reply : Nat × Nat × (Nat → Nat) → Nat × Nat := fun p => (p.1,p.2.1)
  change reply (t.regs 16,t.regs 2,t.mem) = reply (t'.regs 16,t'.regs 2,t'.mem)
  rw [contract run,contract run']
  simp only [spec,args 0 (by decide),args 1 (by decide),args 2 (by decide)]
  split
  · next ok =>
      rw [localEq _ (inside (g := g) (s := s') ok)]
      split <;> first | rfl | split <;> rfl
  · rfl

end FormLang.Sys.KStore
