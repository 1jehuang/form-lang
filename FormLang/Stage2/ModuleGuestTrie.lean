import FormLang.Stage2.ModuleGuestContract
import FormLang.Stage2.ModuleGuestTrieName
import FormLang.Stage2.ModuleGuestTrieTable

/-!
# The module guest's shared name scanner

Construct the slot 16 paths from `name_space` up to `punctuation` on a
successful `readName`. The caller executes the stores for declaration and
publication. Their effects on the table are proved here. These are named
natural-number paths, not a native safety or resource certificate.
-/
namespace FormLang.Stage2.ModuleGuest.Trie
open ProofJobs ProofSource SelfHost
open ImportsGuest.Trie (field)

variable {prior : List Decl} {xs n rest dep g : Cells} {s : St} {node : Nat}

/-- Charge at most one node per name byte. A proper prefix may already
have a node, but no previously declared name shares its +3 field. -/
theorem Live.fresh (a : Live prior s) (unused : n ∉ prior.map Decl.name)
    (size : nameSize prior + n.length ≤ 786432) (parsed : readName xs 58 = some (n,rest))
    (lo : 8500000 ≤ s.regs R.p) (stop : s.regs R.p + xs.length = s.regs R.stop)
    (data : At s.mem (s.regs R.p) xs) :
    ∃ t, Fresh n rest s t ∧ Marked prior n (t.regs R.node) (store t (t.regs R.node + 3) 1) := by
  obtain ⟨d,b⟩ := a
  have used := b.budget
  rw [List.map_map] at used
  change s.regs R.heap ≤ 3700000 + 6*nameSize prior at used
  have room : s.regs R.heap + 6*n.length ≤ 8500000 := by omega
  obtain ⟨e,t,w⟩ := scan b.heap (.inr room) (.inl rfl) parsed lo stop data
  have flag : field e t.mem 3 n = 0 := by rw [w.growth.flags,b.flags,ite_eq_right unused]
  rw [field.eq w.present,←w.node] at flag
  have bounds := w.heap.bounds n w.present
  rw [←w.node] at bounds
  refine ⟨t,⟨w.run,w.regs,w.growth.frame,w.char,Nat.le_trans lo w.pos,w.name,w.link,w.gap,
    w.body,w.stop,⟨bounds.1,Nat.le_trans bounds.2 w.heap.ceiling⟩,flag⟩,?_⟩
  rw [w.node]
  exact b.mark unused w.heap w.growth w.bound w.present

/-- Earlier logical names are already interned, so successful uses do
not change *any* memory and recover precisely the original goal slice. -/
theorem Marked.use (a : Marked prior n node s) (old : Earlier prior dep g)
    (parsed : readName xs 59 = some (dep,rest)) (lo : 8500000 ≤ s.regs R.p)
    (stop : s.regs R.p + xs.length = s.regs R.stop) (data : At s.mem (s.regs R.p) xs) :
    ∃ t, Used g rest s t := by
  obtain ⟨d,b,_⟩ := a
  have nz := b.facts.present old
  obtain ⟨e,t,w⟩ := scan b.heap (.inl nz) (.inr rfl) parsed lo stop data
  obtain ⟨mem,heap⟩ := w.hit nz
  have node := w.node.trans (w.growth.keep _ nz)
  have goal := b.facts.lookup _ _ old
  rw [field.eq nz,field.eq nz,←mem,←node] at goal
  refine ⟨t,w.run,?_,mem,w.char,w.stop,w.body,?_,goal.data,goal.start,goal.link,goal.bound,goal.nonempty⟩
  · intro r p ch node link start
    by_cases h : r = R.heap
    · subst r; exact heap
    · exact w.regs r p ch node link start h
  · have := w.pos; have := w.link; have := w.gap; omega

/-- No prebuilt dictionary or initialized heap contents are inputs. -/
def api : TrieAPI where
  Live := Live
  Marked := Marked
  init := init
  live_frame := Live.frame
  marked_frame := Marked.frame
  fresh := fun a unused size parsed lo stop _ data => a.fresh unused size parsed lo stop data
  use := fun a old parsed lo stop _ data => a.use old parsed lo stop data
  close := Marked.close
  publish := Marked.publish

end FormLang.Stage2.ModuleGuest.Trie
