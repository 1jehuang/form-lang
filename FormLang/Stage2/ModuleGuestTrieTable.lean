import FormLang.Stage2.ModuleGuestTrieHeap

/-!
The map of declared names and the map of usable statements are distinct.
A fresh name joins the first at the +3 store. Only the two stores to +4
and +5 after premise expansion publish a new statement. Undeclared
prefixes, nonlogical declarations and the current name have zero at +4,
independently of the contents at +5.
-/
namespace FormLang.Stage2.ModuleGuest.Trie
open ProofJobs ProofSource SelfHost SelfHost.Stage1
open ImportsGuest.Trie (Dict Mem field)

def DataFrame (m m' : Mem) : Prop := ∀ i, 8500000 ≤ i → i < 9286434 → m' i = m i

structure Goal (m : Mem) (lo hi : Nat) (g : Cells) : Prop where
  start : 8500000 ≤ lo
  link : hi = lo + g.length
  bound : hi ≤ 9286434
  nonempty : g ≠ []
  data : At m lo g

structure Facts (prior : List Decl) (d : Dict) (m : Mem) : Prop where
  sound : ∀ x, field d m 4 x ≠ 0 → ∃ g, Earlier prior x g
  lookup : ∀ x g, Earlier prior x g → Goal m (field d m 4 x) (field d m 5 x) g

structure Table (prior : List Decl) (keys : List Cells) (d : Dict) (s : St) : Prop where
  heap : Heap d (s.regs R.heap) s.mem
  budget : s.regs R.heap ≤ 3700000 + 6*(keys.map List.length).sum
  flags : ∀ x, field d s.mem 3 x = if x ∈ keys then 1 else 0
  facts : Facts prior d s.mem

def Live (prior : List Decl) (s : St) : Prop := ∃ d, Table prior (prior.map Decl.name) d s

def Marked (prior : List Decl) (x : Cells) (node : Nat) (s : St) : Prop :=
  ∃ d, Table prior (x :: prior.map Decl.name) d s ∧ x ∉ prior.map Decl.name ∧
    d x ≠ 0 ∧ node = d x

variable {d e : Dict} {m m' : Mem} {prior : List Decl} {keys : List Cells}
  {x y g line : Cells} {s t : St} {lo hi h node k : Nat} {p : Logic}

theorem Goal.frame (a : Goal m lo hi g) (data : DataFrame m m') : Goal m' lo hi g := by
  have := a.start
  have := a.link
  have := a.bound
  exact ⟨a.start,a.link,a.bound,a.nonempty,At_frame a.data fun i l u => data i (by omega) (by omega)⟩

theorem Facts.present (a : Facts prior d m) (old : Earlier prior x g) : d x ≠ 0 := by
  have := (a.lookup x g old).start
  exact field.live (m := m) (k := 4) (by omega)

private theorem Facts.keep (a : Facts prior d m) (starts : field e m' 4 = field d m 4)
    (ends : ∀ x, d x ≠ 0 → field e m' 5 x = field d m 5 x) (data : DataFrame m m') :
    Facts prior e m' := by
  refine ⟨fun x nz => a.sound x (by rwa [←starts]),?_⟩
  intro x g earlier
  rw [starts,ends x (a.present earlier)]
  exact (a.lookup _ _ earlier).frame data

private theorem earlier_logic : Earlier (⟨x,line,.logic p⟩ :: prior) y g ↔
    (y = x ∧ g = p.goal) ∨ Earlier prior y g := by
  simp [Earlier,or_and_right,exists_or,and_assoc]

private theorem Facts.add (a : Facts prior d m) (fresh : x ∉ prior.map Decl.name)
    (goal : Goal m lo hi p.goal) (data : DataFrame m m')
    (starts : ∀ y, field d m' 4 y = if y = x then lo else field d m 4 y)
    (ends : ∀ y, field d m' 5 y = if y = x then hi else field d m 5 y) :
    Facts (⟨x,line,.logic p⟩ :: prior) d m' := by
  constructor
  · intro y nz
    by_cases eq : y = x
    · exact ⟨_,earlier_logic.mpr (.inl ⟨eq,rfl⟩)⟩
    rw [starts,ite_eq_right eq] at nz
    obtain ⟨g,old⟩ := a.sound _ nz
    exact ⟨g,earlier_logic.mpr (.inr old)⟩
  · intro y g old
    rw [starts,ends]
    rcases earlier_logic.mp old with ⟨rfl,rfl⟩ | earlier
    · rw [ite_eq_left rfl,ite_eq_left rfl]; exact goal.frame data
    have ne : y ≠ x := by
      obtain ⟨_,_,mem,_⟩ := earlier
      exact fun eq => fresh (List.mem_map.mpr ⟨_,mem,eq⟩)
    rw [ite_eq_right ne,ite_eq_right ne]
    exact (a.lookup _ _ earlier).frame data

theorem init (root : s.mem 5000 = 0) (heap : s.regs R.heap = 3700000) : Live [] s := by
  refine ⟨fun _ => 0,by rw [heap]; exact Heap.init root,by simp [heap],
    fun x => by simp [field],fun _ nz => (nz rfl).elim,?_⟩
  rintro _ _ ⟨_,_,mem,_⟩; contradiction

theorem Table.frame (a : Table prior keys d s) (f : TableFrame s t) : Table prior keys d t := by
  have cap := a.heap.ceiling
  have same (k : Nat) (small : k ≤ 5) : field d t.mem k = field d s.mem k := by
    funext x
    by_cases nz : d x = 0
    · simp [field,nz]
    have := a.heap.bounds _ nz
    rw [field.eq nz,field.eq nz]
    exact f.nodes _ (by omega) (by omega)
  refine ⟨?_,by rw [f.heap]; exact a.budget,fun x => by rw [same 3 (by decide),a.flags],
    a.facts.keep (same 4 (by decide)) (fun _ _ => congrFun (same 5 (by decide)) _) f.data⟩
  rw [f.heap]
  exact a.heap.frame f.root fun i l u _ => f.nodes i l (by omega)

theorem Live.frame (a : Live prior s) (f : TableFrame s t) : Live prior t := by
  obtain ⟨d,b⟩ := a
  exact ⟨d,b.frame f⟩

theorem Marked.frame (a : Marked prior x node s) (f : TableFrame s t) : Marked prior x node t := by
  obtain ⟨d,b,rest⟩ := a
  exact ⟨d,b.frame f,rest⟩

private theorem Heap.data (a : Heap d h m) (nz : d x ≠ 0) (small : k ≤ 5) (v : Nat) :
    DataFrame m (Isa.upd m (d x + k) v) := by
  have := a.bounds x nz
  have := a.ceiling
  exact fun i l _ => ite_eq_right (by omega)

/-- Mark the interned name, without conferring theorem status. -/
theorem Table.mark (a : Table prior (prior.map Decl.name) d s) (fresh : x ∉ prior.map Decl.name)
    (heap : Heap e (t.regs R.heap) t.mem) (growth : Growth d e s.mem t.mem)
    (bound : t.regs R.heap ≤ s.regs R.heap + 6*x.length) (nz : e x ≠ 0) :
    Marked prior x (e x) (store t (e x + 3) 1) := by
  have facts := a.facts.keep growth.starts growth.ends
    (fun i l _ => growth.frame i (by omega) (.inr l))
  refine ⟨e,⟨heap.write nz (k := 3) (by decide) 1,?_,?_,?_⟩,fresh,nz,rfl⟩
  · simp only [store,List.map_cons,List.sum_cons]
    have := a.budget; omega
  · intro y
    change field e (Isa.upd t.mem (e x + 3) 1) 3 y = _
    rw [heap.write_field nz (by decide) (by decide),growth.flags,a.flags]
    by_cases eq : y = x <;> simp [eq]
  · simp only [store]
    refine facts.keep ?_ ?_ (heap.data nz (k := 3) (by decide) 1)
    · funext y; rw [heap.write_field nz (by decide) (by decide)]; simp
    · intro y _; rw [heap.write_field nz (by decide) (by decide)]; simp

theorem Marked.close {decl : Decl} (a : Marked prior decl.name node s)
    (rule : decl.rule = .term ∨ decl.rule = .affine) : Live (decl :: prior) s := by
  obtain ⟨d,b,_⟩ := a
  have eq (y g : Cells) : Earlier (decl :: prior) y g ↔ Earlier prior y g := by
    obtain ⟨n,l,r⟩ := decl
    change r = .term ∨ r = .affine at rule
    rcases rule with rfl | rfl <;> simp [Earlier]
  refine ⟨d,b.heap,b.budget,b.flags,?_,fun y g old => b.facts.lookup y g ((eq y g).mp old)⟩
  intro y nz
  obtain ⟨g,old⟩ := b.facts.sound y nz
  exact ⟨g,(eq y g).mpr old⟩

/-- Publish the original goal slice, not the expanded output. The old
map is unchanged at every other name, including proper prefixes. -/
theorem Marked.publish (a : Marked prior x node s) (start : 8500000 ≤ lo)
    (link : hi = lo + p.goal.length) (bound : hi ≤ 9286434) (ne : p.goal ≠ [])
    (data : At s.mem lo p.goal) : Live (⟨x,line,.logic p⟩ :: prior)
      (store (store s (node + 4) lo) (node + 5) hi) := by
  obtain ⟨d,b,fresh,nz,rfl⟩ := a
  have u := b.heap.write nz (k := 4) (by decide) lo
  have v := u.write nz (k := 5) (by decide) hi
  have first := b.heap.data nz (k := 4) (by decide) lo
  have second := u.data nz (k := 5) (by decide) hi
  refine ⟨d,v,b.budget,?_,b.facts.add fresh ⟨start,link,bound,ne,data⟩
    (fun i l h => (second i l h).trans (first i l h)) ?_ ?_⟩
  all_goals
    intro y
    simp only [store]
    rw [u.write_field nz (by decide) (by decide),b.heap.write_field nz (by decide) (by decide)]
  · simpa using b.flags y
  · simp
  · simp

end FormLang.Stage2.ModuleGuest.Trie
