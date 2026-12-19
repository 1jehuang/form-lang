import FormLang.Machine.Resolve
import FormLang.Machine.ExecNames

namespace FormLang.Machine.ExecData

structure Span where
  name : String
  addr : Nat
  size : Nat

variable (ro : Nat → Array UInt8 → Bool) (space : Nat → Nat → Bool)
  (ds : List Proc.Module) (symbols : Proc.Names)

def spans : List Span :=
  let address := fun name => (ExecNames.resolve symbols name).getD 0
  let raw : List Span := ds.flatMap fun m =>
    (m.strings.map fun (k,b) => ⟨k,address k,b.size + 1⟩) ++
    (m.spaces.map fun (k,n) => ⟨k,address k,n⟩)
  raw.mergeSort fun x y => x.addr ≤ y.addr

def checked (g : Proc.Names) (k : String) (p : Nat → Bool) : Bool :=
  match ExecNames.resolve symbols k with
  | none => false
  | some a => g.lookup k == some a && p a

theorem checked_ok {g k p} (h : checked symbols g k p = true) :
    ∃ a, ExecNames.resolve symbols k = some a ∧ g.lookup k = some a ∧ p a = true := by
  unfold checked at h
  split at h <;> try contradiction
  rename_i a e
  exact ⟨a,e,by simpa using h⟩

def before (x y : Span) := x.addr + x.size ≤ y.addr
instance : DecidableRel before := fun x y => inferInstanceAs (Decidable (x.addr + x.size ≤ y.addr))

def find : Except String Proc.Names :=
  let xs := spans ds symbols
  let g := xs.map fun x => (x.name,x.addr)
  if (xs.map Span.name).Nodup ∧
      xs.Pairwise before ∧
      ds.all (fun m =>
        m.strings.all (fun (k,b) => checked symbols g k (fun a => ro a (b.push 0))) &&
        m.spaces.all (fun (k,n) => checked symbols g k (fun a => 0 < n && space a n))) = true then
    .ok g
  else .error "invalid global data layout"

theorem find_ok {g : Proc.Names} (h : find ro space ds symbols = .ok g) :
    (∀ m ∈ ds, ∀ k b, (k,b) ∈ m.strings → ∃ a, ExecNames.resolve symbols k = some a ∧
      g.lookup k = some a ∧ ro a (b.push 0) = true) ∧
    (∀ m ∈ ds, ∀ k n, (k,n) ∈ m.spaces → ∃ a, ExecNames.resolve symbols k = some a ∧
      g.lookup k = some a ∧ 0 < n ∧ space a n = true) ∧
    (∀ k a, (k,a) ∈ g → ∃ m ∈ ds, (∃ b, (k,b) ∈ m.strings) ∨ (∃ n, (k,n) ∈ m.spaces)) ∧
    ((spans ds symbols).map Span.name).Nodup ∧
    (spans ds symbols).Pairwise (fun x y => x.addr + x.size ≤ y.addr) := by
  unfold find at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i valid
  obtain ⟨unique,ordered,all⟩ := valid
  simp only [List.all_eq_true, Bool.and_eq_true] at all
  cases h
  refine ⟨?_, ?_, ?_, unique, ordered⟩
  · intro m hm k b hb
    exact checked_ok symbols ((all m hm).1 (k,b) hb)
  · intro m hm k n hn
    simpa using checked_ok symbols ((all m hm).2 (k,n) hn)
  · intro k a ha
    obtain ⟨x,hx,e⟩ := List.mem_map.mp ha
    cases e
    simp only [spans, List.mem_mergeSort, List.mem_flatMap, List.mem_append, List.mem_map] at hx
    obtain ⟨m,hm,hx⟩ := hx
    refine ⟨m,hm,?_⟩
    rcases hx with ⟨⟨k,b⟩,hb,rfl⟩ | ⟨⟨k,n⟩,hn,rfl⟩
    · exact .inl ⟨b,hb⟩
    · exact .inr ⟨n,hn⟩

end FormLang.Machine.ExecData
