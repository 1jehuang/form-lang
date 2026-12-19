import FormLang.Machine.ExecLink

namespace FormLang.Machine.ExecUnits
open ExecLink ExecSource

private theorem sequence {α β : Type} {f : α → Except String β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) : xs.length = ys.length ∧
    ∀ i (a : i < xs.length) (b : i < ys.length), f xs[i] = .ok ys[i] := by
  induction xs generalizing ys with
  | nil => cases h; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hx : f x <;> rw [hx] at h
    · cases h
    cases ht : xs.mapM f <;> rw [ht] at h <;> cases h
    obtain ⟨len, step⟩ := ih ht
    refine ⟨by simp [len], ?_⟩
    intro i a b
    cases i with
    | zero => exact hx
    | succ i => exact step i (Nat.lt_of_succ_lt_succ a) (Nat.lt_of_succ_lt_succ b)

variable {src : Sources} {k : Image}

theorem length (u : units src = .ok k.modules) : src.length = k.modules.length :=
  (sequence u).1

def Origin (x : List String × String) (m : UnitInfo) : Prop :=
  readWith x.1 x.2 = .ok m ∧
  ∃ initial rows a, dependencies x.1 = .ok initial ∧
    (lines x.2).dropWhile isImport = "system" :: rows ∧
    parsed initial rows = .ok a ∧ m.m = a.output ∧
    m.raw = rows.filterMap rawLabel ∧ m.gaps = windows a rows ∧ (names m).Nodup

theorem index (u : units src = .ok k.modules) (i : Nat)
    (a : i < src.length) (b : i < k.modules.length) : Origin src[i] k.modules[i] := by
  have h := (sequence u).2 i a b
  exact ⟨h, readWith_exact h⟩

theorem moduleSource (u : units src = .ok k.modules) {m : UnitInfo} (hm : m ∈ k.modules) :
    ∃ (i : Nat) (a : i < src.length) (b : i < k.modules.length), k.modules[i] = m ∧ Origin src[i] m := by
  obtain ⟨i,b,rfl⟩ := List.getElem_of_mem hm
  have a : i < src.length := by rwa [length u]
  exact ⟨i,a,b,rfl,index u i a b⟩

theorem source (u : units src = .ok k.modules) {d} (hd : d ∈ functions k.modules) :
    ∃ m ∈ k.modules, d ∈ m.m.functions ∧ ∃ x ∈ src, Origin x m := by
  obtain ⟨m,hm,hd'⟩ := List.mem_flatMap.mp hd
  obtain ⟨i,a,_,_,o⟩ := moduleSource u hm
  exact ⟨m,hm,hd',src[i],List.getElem_mem a,o⟩

theorem helperLength (e : helpers k.symbols k.modules = .ok k.external) :
    (k.modules.flatMap UnitInfo.raw).length = k.external.length := (sequence e).1

theorem helperIndex (e : helpers k.symbols k.modules = .ok k.external) (i : Nat)
    (a : i < (k.modules.flatMap UnitInfo.raw).length) (b : i < k.external.length) :
    let r := (k.modules.flatMap UnitInfo.raw)[i]
    ∃ pc, ExecNames.resolve k.symbols (symbol r.1 r.2) = some pc ∧
      k.external[i] = (r.1,r.2,pc) := by
  have h := (sequence e).2 i a b
  dsimp only
  generalize (k.modules.flatMap UnitInfo.raw)[i] = r at *
  cases r with
  | mk name n =>
    cases hr : ExecNames.resolve k.symbols (symbol name n) <;> simp [hr] at h ⊢
    exact Except.ok.inj h.symm

theorem converse (e : helpers k.symbols k.modules = .ok k.external) {m : UnitInfo}
    (hm : m ∈ k.modules) {name n} (hr : (name,n) ∈ m.raw) :
    ∃ pc, ExecNames.resolve k.symbols (symbol name n) = some pc ∧ (name,n,pc) ∈ k.external := by
  have mem : (name,n) ∈ k.modules.flatMap UnitInfo.raw := List.mem_flatMap.mpr ⟨m,hm,hr⟩
  obtain ⟨i,a,hi⟩ := List.getElem_of_mem mem
  have b : i < k.external.length := by rwa [← helperLength e]
  obtain ⟨pc,hp,hx⟩ := helperIndex e i a b
  rw [hi] at hp hx
  exact ⟨pc,hp,hx ▸ List.getElem_mem b⟩

theorem raw (u : units src = .ok k.modules) (e : helpers k.symbols k.modules = .ok k.external)
    {name n pc} (he : (name,n,pc) ∈ k.external) :
    ExecNames.resolve k.symbols (symbol name n) = some pc ∧
    ∃ m ∈ k.modules, (name,n) ∈ m.raw ∧ ∃ x ∈ src, Origin x m := by
  obtain ⟨i,b,hi⟩ := List.getElem_of_mem he
  have a : i < (k.modules.flatMap UnitInfo.raw).length := by rwa [helperLength e]
  obtain ⟨p,hp,hx⟩ := helperIndex e i a b
  rw [hi] at hx
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj hx |>.imp_right Prod.mk.inj
  obtain ⟨m,hm,hr⟩ := List.mem_flatMap.mp (List.getElem_mem a)
  obtain ⟨j,c,_,_,o⟩ := moduleSource u hm
  exact ⟨hp,m,hm,hr,src[j],List.getElem_mem c,o⟩

end FormLang.Machine.ExecUnits
