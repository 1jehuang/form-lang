import FormLang.Stage2.TermHeapExamples

/-!
# Compact the real three-row result and read the relocated declaration

The tiny example does not trip the production watermark. Here the same
collector is called directly on that heap, first one unit short and then
with exactly its required charge. The witness moves into the dead middle
row. A real opcode-2 read must load the new pointer, not the old one.
-/
namespace FormLang.Stage2.TermHeap.Regression
open TermMemo TermCompact TermKernel

def propDecl : Decl := ⟨.defn,2,.sort 1,.sort 0⟩

private theorem two_live {s : World} (a : s.mem (root 0) = addr 2) (b : s.mem (root 1) = addr 0)
    (cell : Cells s 10000 ⟨.sort 0,.sort 1⟩) {i} (live : Reach s.mem 1 i) : i = 0 ∨ i = 2 := by
  induction live with
  | @seed j i hi eq =>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact .inr (addr_inj.mp (eq.symm.trans a))
    · exact .inl (addr_inj.mp (eq.symm.trans b))
  | @child p i _ edge ih =>
    have atom : s.mem (addr p) = 0 := by
      rcases ih with rfl|rfl
      · rw [← b]; exact cell.type.tag_eq
      · rw [← a]; exact cell.term.tag_eq
    have big : 2 ≤ s.mem (addr p) := edge.1
    omega

private theorem relocated {s : World} {o : Output} (len : s.len = 3)
    (a : s.mem (root 0) = addr 2) (b : s.mem (root 1) = addr 0)
    (cell : Cells s 10000 ⟨.sort 0,.sort 1⟩) (reset : Reset s [propDecl] 18 o) :
    o.world.len = 2 ∧ o.slots = 2 ∧ o.fuel = 0 ∧ o.mem 10000 = addr 1 ∧ o.mem 10001 = addr 0 := by
  let z := mark s.mem s.len 1
  have graph : Graph s.mem z s.len 1 o.mem := reset.collected.graph
  have f0 : z (link 0) ≠ 0 := (graph.flags 0 (by omega)).mpr (.seed (j := 1) (by decide) b)
  have f2 : z (link 2) ≠ 0 := (graph.flags 2 (by omega)).mpr (.seed (j := 0) (by decide) a)
  have f1 : z (link 1) = 0 := by
    by_cases eq : z (link 1) = 0
    · exact eq
    have := two_live a b cell ((graph.flags 1 (by omega)).mp eq)
    omega
  have one : rank z 2 = 1 := by simp [rank,f0,f1]
  have two : rank z s.len = 2 := by rw [len,rank,ite_eq_right f2,one]
  have heap : o.heap = addr 2 := reset.collected.heap.trans (congrArg addr two)
  have charge := reset.collected.charge
  exact ⟨by rw [Output.world,heap,count_addr],
    reset.collected.slots.trans (congrArg (fun n => min n 25000) two),by omega,
    (graph.global (j := 0) (by decide) a).trans (congrArg addr one),graph.global (j := 1) (by decide) b⟩

/-- Real root order, relocation, cold reset and a post-GC global push.
The cleared table also excludes queries using the old numeric address. -/
theorem collect_and_read (m : Mem) :
    ∃ s o, Accept (image m 7) s ((profile (image m 7)).depth-9) ∧
      s.len = 3 ∧ s.mem 10000 = addr 2 ∧ collect s.mem s.len 1 17 = none ∧
      collect s.mem s.len 1 18 = some o ∧ o.world.len = 2 ∧ o.slots = 2 ∧ o.fuel = 0 ∧
      o.mem 10000 = addr 1 ∧ o.mem 10001 = addr 0 ∧
      (∀ x : Key, Ptr capacity x.node → lookup o.mem x = none) ∧
      Layout (copyGlobal o.world 100000 1) ⟨[propDecl],[],[⟨.sort 0,.sort 1⟩]⟩ 0 ∧
      (copyGlobal o.world 100000 1).mem 100000 = addr 1 := by
  obtain ⟨s,run,len,a,b,_,_,cell⟩ := physical_row m
  obtain ⟨ds,h⟩ := run.sound
  have expected : verify (words (image m 7)) = .ok [propDecl] := rfl
  have eq := h.hosted
  rw [expected] at eq
  cases eq
  obtain ⟨o,done,reset⟩ := h.layout.collect_paid (by decide) (fuel := 18) (by omega)
  obtain ⟨sz,slots,fuel,first,second⟩ := relocated len a b cell reset
  obtain ⟨τ,ok,_,layout,_⟩ := global_action reset.layout (by decide) (i := 1) (by decide) (by decide)
  have next : step 0 ⟨[propDecl],[],[]⟩ 2 1 = some ⟨[propDecl],[],[⟨.sort 0,.sort 1⟩]⟩ := rfl
  rw [next] at ok
  cases ok
  exact ⟨s,o,run,len,a,collect_reject (by omega),done,sz,slots,fuel,first,second,
    reset.collected.empty,layout,first⟩

end FormLang.Stage2.TermHeap.Regression
