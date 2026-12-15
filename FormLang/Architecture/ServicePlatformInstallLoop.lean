import FormLang.Architecture.ServicePlatformInstallCall
import FormLang.Architecture.ServicePlatformInstallHeader
import FormLang.Architecture.ServicePlatformInstallSource

/-! Every exception descriptor, including the final fallthrough, comes from a live source read. -/
namespace FormLang.Architecture.ServicePlatformInstallLoop
open BootByteWalk ServicePlatformInstallDecode ServicePlatformInstallStore
open ServicePlatformFirstWrites (put)
open ServicePlatformInstallStep (State Text Path)
open ServicePlatformInstallStep (act fetch)
open ServicePlatformInstallCall (back)
open ServicePlatformInstallMemory (entries save)

private theorem source (m : Bytes) (j : Nat) (lt : j < 32) :
    readLE (entries m j) (0x100d14+4*j) 4 = readLE m (0x100d14+4*j) 4 := by
  have cut (a k : Nat) (hi : a+k ≤ 0x102000) :
      readLE (entries m j) a k = readLE m a k := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih => rw [readLE,readLE.eq_2 m,ServicePlatformInstallMemory.early _ _ _ (by omega),
        ih (a+1) (by omega)]
  exact cut _ _ (by omega)

def args (s : State) := {s with pc := 0x100092, ax := readLE s.ram s.si 4, si := s.si+4, dx := 0x8e00}

private theorem issue {s : State} (txt : Text s.ram) (pc : s.pc = 0x10008c)
    (lo : 0x102000 ≤ s.di) (hi : s.di < 0x102820) (sp : s.sp = 0x10cf50) :
    Path s (back (args s)) 10 := by
  have load : fetch s.ram s.pc = some (.lods,1) := by
    rw [pc,fetch,ite_eq_left (by decide),txt.setup]
    have e := (ServicePlatformInstallDecode.setup []).2.2.2.1
    rw [List.append_nil] at e
    exact e
  have set : fetch s.ram 0x10008d = some (.mov 2 0x8e00,5) := by
    rw [fetch,ite_eq_left (by decide),txt.setup]
    have e := (ServicePlatformInstallDecode.setup []).2.2.2.2.1
    rw [List.append_nil] at e
    exact e
  have call : fetch s.ram 0x100092 = some (.call 142,5) := by
    rw [fetch,ite_eq_left (by decide),txt.setup]
    have e := (ServicePlatformInstallDecode.setup []).2.2.2.2.2.1
    rw [List.append_nil] at e
    exact e
  have pa : Path s (args s) 2 := by
    refine .step load ?_
    simp only [act,pc]
    exact .step set (.refl _)
  exact pa.trans (ServicePlatformInstallCall.call (s := args s) txt call rfl lo hi sp
    (ServicePlatformInstallSource.word32 _ _))

/-- Induct on completed calls, not the evaluator. At iteration 32 the LOOP
instruction has taken its fallthrough, with DX still holding 0x8e00. -/
theorem rows {s : State} (txt : Text s.ram) (pc : s.pc = 0x10008c)
    (cx : s.cx = 32) (si : s.si = 0x100d14) (di : s.di = 0x102000) (sp : s.sp = 0x10cf50)
    (j : Nat) (le : j ≤ 32) :
    ∃ r, Path s r (11*j) ∧ r.pc = (if j = 32 then 0x100099 else 0x10008c) ∧
      r.cx = 32-j ∧ r.si = 0x100d14+4*j ∧ r.di = 0x102000+16*j ∧ r.sp = 0x10cf50 ∧
      r.ram = entries s.ram j ∧ (j ≠ 0 → r.dx = 0x8e00) := by
  induction j with
  | zero => exact ⟨s,.refl _,pc,cx,si,di,sp,rfl,fun h => (h rfl).elim⟩
  | succ j ih =>
    obtain ⟨r,path,loc,c,a,b,p,m,_⟩ := ih (by omega)
    rw [ite_eq_right (by omega)] at loc
    have tx : Text r.ram := m.symm ▸ ServicePlatformInstallMemory.text txt j
    have step := issue tx loc (by omega) (by omega) p
    have mem : (back (args r)).ram = entries s.ram (j+1) := by
      change save r.ram r.di (readLE r.ram r.si 4) 0x8e00 0x100097 = _
      rw [m,a,b,source _ j (by omega),entries]
    have loop := ServicePlatformInstallHeader.loop (s := back (args r))
      (mem.symm ▸ ServicePlatformInstallMemory.text txt (j+1)) rfl (show 0 < r.cx by omega)
    rw [Nat.mul_succ]
    refine ⟨_,path.trans (step.trans loop),?_,?_,?_,?_,p,mem,fun _ => rfl⟩
    · change (if r.cx = 1 then (0x100099 : Nat) else 0x10008c) = _
      split <;> split <;> omega
    · change r.cx - 1 = _; omega
    · change r.si + 4 = _; omega
    · change r.di + 16 = _; omega

#print axioms rows
end FormLang.Architecture.ServicePlatformInstallLoop
