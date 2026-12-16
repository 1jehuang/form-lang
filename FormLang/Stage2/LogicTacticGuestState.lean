import FormLang.Stage2.LogicTacticGuestMemory

/-! Registers, memory and unconsumed words at the cut points in the script
loop. `v` is the trie address selected by `induction`, zero if absent. -/
namespace FormLang.Stage2.LogicParserGuest.Tactics
open LogicSource (Bytes encode pack pack_length)
open LogicCheck (Tactic)

/-- All other resolved registers, including the lexer heap pointer, survive. -/
def clobbers := [R.tok, R.key, R.name, R.n, R.out, R.indices, R.variableId, R.tag, R.a, R.b]

def Saved (old s : St) := ∀ r, r ∉ clobbers → s.regs r = old.regs r

structure Control (old : St) (v n used : Nat) (s : St) : Prop where
  variableId : s.regs R.variableId = v
  count : s.regs R.n = n
  out : s.regs R.out = 524290 + 3 * n
  indices : s.regs R.indices = used
  saved : Saved old s

structure Machine (old : St) (addr : Bytes → Nat) (stop v : Nat) (pre : List Tactic)
    (names : List Bytes) (xs : List Raw) (s : St) : Prop where
  mem : Memory old addr pre names s.mem
  regs : Control old v pre.length names.length s
  tape : Tape s.mem addr (s.regs R.tok) stop xs

abbrev initRegs (s : St) :=
  setReg (setReg (setReg (setReg s R.out 524290) R.indices 0) R.variableId 0) R.n 0
abbrev directive (s : St) :=
  setReg (setReg s R.variableId (s.mem (s.regs R.tok+1))) R.tok (s.regs R.tok+3)

def emit (s : St) : St :=
  let m := put3 s.mem (s.regs R.out + 524288) (s.regs R.tag) (s.regs R.a) (s.regs R.b)
  setReg (setReg {s with mem := m} R.out (s.regs R.out+3)) R.n (s.regs R.n+1)

variable {old s : St} {addr : Bytes → Nat} {stop v n used : Nat} {pre : List Tactic}
  {names : List Bytes} {xs : List Raw} {x : Raw} {w : Bytes}

theorem Saved.set (h : Saved old s) {r : Fin 23} {a : Nat} (mem : r ∈ clobbers) :
    Saved old (setReg s r a) := by
  intro i hi
  have ne : i ≠ r := fun eq => hi (eq.symm ▸ mem)
  simp only [setReg, ite_eq_right ne, h i hi]

theorem Control.start (s : St) : Control s 0 0 0 (initRegs s) := by
  have h : Saved s s := fun _ _ => rfl
  exact ⟨rfl, rfl, rfl, rfl, (((h.set (by decide)).set (by decide)).set (by decide)).set (by decide)⟩

namespace Machine

variable (h : Machine old addr stop v pre names xs s)

theorem pending (h : Machine old addr stop v pre names xs s) : Pending s := h.mem.pending

theorem start (d : Dictionary s.mem addr) (init : Pending s)
    (tape : Tape s.mem addr (s.regs R.tok) stop xs) :
    Machine s addr stop 0 [] [] xs (initRegs s) :=
  ⟨.start d init, .start s, tape⟩

theorem directive (h : Machine old addr stop 0 [] [] (x :: .good (.name w) :: .good .semi :: xs) s) :
    Machine old addr stop (addr w) [] [] xs (Tactics.directive s) :=
  ⟨h.mem, ⟨h.tape.tail.head, h.regs.count, h.regs.out, h.regs.indices,
    (h.regs.saved.set (by decide)).set (by decide)⟩, h.tape.tail.tail.tail⟩

theorem shift (h : Machine old addr stop v pre names (x :: xs) s) :
    Machine old addr stop v pre names xs (Tactics.shift s) :=
  ⟨h.mem, ⟨h.regs.variableId, h.regs.count, h.regs.out, h.regs.indices,
    h.regs.saved.set (by decide)⟩, h.tape.tail⟩

theorem ask (h : Machine old addr stop v pre names (x :: xs) s) (tag : Nat) :
    Machine old addr stop v pre names xs (Tactics.ask s tag) :=
  ⟨h.mem, ⟨h.regs.variableId, h.regs.count, h.regs.out, h.regs.indices,
    ((h.regs.saved.set (by decide)).set (by decide)).set (by decide)⟩, h.tape.tail⟩

theorem clearArgs (h : Machine old addr stop v pre names xs s) :
    Machine old addr stop v pre names xs (Tactics.clearArgs s) :=
  ⟨h.mem, ⟨h.regs.variableId, h.regs.count, h.regs.out, h.regs.indices,
    (h.regs.saved.set (by decide)).set (by decide)⟩, h.tape⟩

theorem readA (h : Machine old addr stop v pre names (x :: xs) s) :
    Machine old addr stop v pre names xs (Tactics.readA s) :=
  ⟨h.mem, ⟨h.regs.variableId, h.regs.count, h.regs.out, h.regs.indices,
    (h.clearArgs.regs.saved.set (by decide)).set (by decide)⟩, h.tape.tail⟩

theorem readB (h : Machine old addr stop v pre names (x :: xs) s) :
    Machine old addr stop v pre names xs (Tactics.readB s) :=
  ⟨h.mem, ⟨h.regs.variableId, h.regs.count, h.regs.out, h.regs.indices,
    (h.regs.saved.set (by decide)).set (by decide)⟩, h.tape.tail⟩

theorem readName (h : Machine old addr stop v pre names (x :: xs) s) :
    Machine old addr stop v pre names xs (Tactics.readName s) :=
  ⟨h.mem, ⟨h.regs.variableId, h.regs.count, h.regs.out, h.regs.indices,
    (h.regs.saved.set (by decide)).set (by decide)⟩, h.tape.tail⟩

theorem lookup (h : Machine old addr stop v pre names xs s) :
    Machine old addr stop v pre names xs (Tactics.lookup s) :=
  ⟨h.mem, ⟨h.regs.variableId, h.regs.count, h.regs.out, h.regs.indices,
    h.regs.saved.set (by decide)⟩, h.tape⟩

theorem index (h : Machine old addr stop v pre names (.good (.name w) :: xs) s) :
    Tactics.index (Tactics.readName s) = position names w := by
  change s.mem (word s + 4) = _
  rw [show word s = addr w from h.tape.head, h.mem.issued h.tape.live]

theorem insert (h : Machine old addr stop v pre names xs s) (hw : addr w ≠ 0)
    (name : s.regs R.name = addr w) (fresh : w ∉ names) :
    Machine old addr stop v pre (names ++ [w]) xs (insertName s) := by
  have m : Memory old addr pre (names ++ [w]) (insertName s).mem := by
    change Memory _ _ _ _ (Isa.upd s.mem (s.regs R.name + 4) (s.regs R.indices + 1))
    rw [name, h.regs.indices]
    exact h.mem.insert hw fresh
  refine ⟨m, ⟨h.regs.variableId, h.regs.count, h.regs.out, ?_, ?_⟩, ?_⟩
  · change s.regs R.indices + 1 = _
    rw [h.regs.indices, List.length_append]; rfl
  · have keep : Saved old (setReg (setReg (Tactics.lookup s) R.indices (s.regs R.indices+1))
        R.b (s.regs R.indices+1)) := (h.lookup.regs.saved.set (by decide)).set (by decide)
    exact keep
  · exact h.tape.frame fun _ lo hi => (m.tokens lo hi).trans (h.mem.tokens lo hi).symm

theorem emit (h : Machine old addr stop v pre names xs s) (room : pre.length < 8192)
    {t : Tactic} (words : [s.regs R.tag, s.regs R.a, s.regs R.b] = encode t) :
    Machine old addr stop v (pre ++ [t]) names xs (Tactics.emit s) := by
  have m : Memory old addr (pre ++ [t]) names (Tactics.emit s).mem := by
    change Memory _ _ _ _ (put3 s.mem (s.regs R.out + 524288) _ _ _)
    have ptr : s.regs R.out + 524288 = 1048578 + (pack pre).length := by
      rw [h.regs.out, pack_length]; omega
    rw [ptr]
    exact h.mem.emit room words
  refine ⟨m, ⟨h.regs.variableId, ?_, ?_, h.regs.indices, ?_⟩, ?_⟩
  · change s.regs R.n + 1 = _
    rw [h.regs.count, List.length_append]; rfl
  · change s.regs R.out + 3 = _
    rw [h.regs.out, List.length_append, List.length_singleton]; omega
  · have keep : Saved old (setReg (setReg s R.out (s.regs R.out+3)) R.n (s.regs R.n+1)) :=
      (h.regs.saved.set (by decide)).set (by decide)
    exact keep
  · exact h.tape.frame fun _ lo hi => (m.tokens lo hi).trans (h.mem.tokens lo hi).symm

end Machine
end FormLang.Stage2.LogicParserGuest.Tactics
