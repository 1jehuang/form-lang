import FormLang.Machine.ObjNatural
import FormLang.Machine.Target

namespace FormLang.Machine.NaturalTrace
open Isa ObjNatural

/-- Stack separation only consults addresses, never memory contents. -/
def addresses (s : MSt) : Obj.State :=
  ⟨fun i => UInt64.ofNat (s.regs i), fun _ => 0⟩

/-- Check only instructions fetched along finite source prefixes. -/
def Defined (C : List Instr) (m : Obj.Mode) (c : Obj.Call) (N : Nat)
    (p : Int) (s : MSt) : Prop :=
  ∀ ⦃q u k i⦄, Steps C p s q u k → fetch C q = some i →
    Obj.safe c m.words (addresses u) i ∧
    (match i with | .basic b => Safe N u b | _ => True)

variable {C : List Instr} {m : Obj.Mode} {c : Obj.Call} {N : Nat}
  {p q : Int} {s u : MSt} {t : Obj.State} {k : Cost Res}

theorem path (cap : N ≤ 2^61) (run : Steps C p s q u k)
    (init : Rel c.gp N s t) (safe : Defined C m c N p s) :
    ∃ z n, Obj.Path C m c p.toNat t q.toNat z n ∧ Rel c.gp N u z := by
  induction run generalizing t with
  | refl => exact ⟨_, _, .refl, init⟩
  | @step pc a i j b d last final rest hf hs _ ih =>
    obtain ⟨sep,ok⟩ := safe .refl hf
    have tail : Defined C m c N j b := fun _ _ _ _ pre f =>
      safe (.step hf hs pre) f
    have row : C[pc.toNat]? = some i := by
      unfold fetch at hf
      split at hf <;> simp_all only [reduceCtorEq]
    have ar : (addresses a).r = t.r := by
      funext x
      simp [addresses, ← init.regs]
    have guard : Obj.safe c m.words t i := by
      cases i with
      | basic op => cases op <;> simp only [Obj.safe, Obj.State.addr, ar] at sep ⊢ <;> exact sep
      | _ => trivial
    have pos : (pc.toNat : Int) = pc := by
      unfold fetch at hf
      split at hf
      · exact Int.toNat_of_nonneg (by assumption)
      · contradiction
    have sim : Obj.next t pc.toNat i = j ∧ Rel c.gp N b (Obj.effect c.gp t i) := by
      cases i with
      | basic op =>
        simp only [stepI, Prod.mk.injEq] at hs
        exact ⟨by simpa [Obj.next, pos] using hs.1, hs.2.1 ▸ simulate init cap op ok⟩
      | jmp off =>
        simp only [stepI, Prod.mk.injEq] at hs
        exact ⟨by simpa [Obj.next, pos] using hs.1, hs.2.1 ▸ init⟩
      | bz x off =>
        have zero : t.r x = 0 ↔ a.regs x = 0 := by
          rw [← init.regs]
          exact ⟨fun e => by rw [e]; rfl, fun e => UInt64.toNat_inj.mp e⟩
        simp only [stepI, Prod.mk.injEq] at hs
        exact ⟨by simpa [Obj.next, pos, zero] using hs.1, hs.2.1 ▸ init⟩
    obtain ⟨z,n,h,r⟩ := ih sim.2 tail
    exact ⟨z,_,.step row guard (by rw [sim.1]; exact h : Obj.Path C m c _ _ _ z n),r⟩

/-- The ABI exposes only the requested registers. -/
def results (u : MSt) (r : Obj.HW) : Obj.Result → Prop
  | .void => True
  | .one a => (r.r 0).toNat = u.regs a
  | .pair a b => (r.r 0).toNat = u.regs a ∧ (r.r 2).toNat = u.regs b

/-- Forward refinement of checked SysV objects for terminating natural runs.
Native retirements count operations, not cycles. Guest addresses are modular,
but natural addition and constants must fit, as required by `Safe`. -/
theorem sysv {rows file : ByteArray} {name out}
    (ok : Target.check rows file (.sysv name c.gp out) = some C)
    (cap : N ≤ 2^61) (run : Steps C 0 s C.length u k) :
    let mode := ObjectMap.assign C out.regs
    Rel c.gp N s (Obj.inputs mode c) → Defined C mode c N 0 s →
    ∃ (code : Obj.Bytes), ∃ z n r,
      file = Backend.X64.elfObj name ⟨code⟩ ∧
      code = file.data.extract 64 (64+code.size) ∧
      Obj.Path C mode c 0 (Obj.inputs mode c) C.length z n ∧
      Obj.Exit code 0 c.caller ((Obj.lead mode c.gp).length + n + (Obj.epilogue mode out).length) r ∧
      Obj.Returned c mode out z r ∧ Rel c.gp N u z ∧ results u r.2 out ∧
      ∀ i < N, Obj.Apart c mode.words (base c.gp i) 8 →
        (Proc.readLE r.2.mem (base c.gp i) 8).toNat = u.mem i := by
  intro mode init safe
  obtain ⟨code,elf,bytes,forward,_⟩ := Target.sysv (c := c) ok
  obtain ⟨z,n,h,rel⟩ := path cap run init safe
  simp only [Int.toNat_natCast, Int.toNat_zero] at h
  obtain ⟨r,exit,ret⟩ := forward h
  refine ⟨code,z,n,r,elf,bytes,h,exit,ret,rel,?_,?_⟩
  · have v := ret.values
    cases out <;> simp only [Obj.values,results] at v ⊢
    · rw [v,rel.regs]
    · rw [v.1,v.2,rel.regs,rel.regs]; exact ⟨rfl,rfl⟩
  · intro i hi sep
    rw [ret.data.read sep,rel.cells i hi]

end FormLang.Machine.NaturalTrace
