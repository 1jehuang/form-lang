import FormLang.Stage2.RegisterGuestEmitFields
import FormLang.Stage2.RegisterGuestEmitPatch

/-! A late failure leaves the record prefix and its published length in
place. Only `publish` writes the total. Even a partial output has an exact
cursor, an exact Sys prefix in RAM, and no implied trailing NUL. -/
namespace FormLang.Stage2.RegisterGuest.Emit
open Isa SelfHost SelfHost.Stage1
open NamedControl (ptr)

structure Output (ws text : List Nat) (s : St) : Prop where
  split : s.mem 524285 = ws.length
  cursor : s.regs R.cursor = 1048576 + (ws ++ text).length
  start : s.regs R.start = 1048576 + ws.length + 131072
  bytes : At s.mem 1048576 (ws ++ text)
  room : ws.length ≤ 65536
  fit : text.length ≤ 131072

structure Live (ws text : List Nat) (s : St) : Prop extends Output ws text s where
  total : s.mem 524287 = 0

structure Published (ws text : List Nat) (s : St) : Prop extends Output ws text s where
  total : s.mem 524287 = (ws ++ text).length

structure Finished (ws text : List Nat) (code : List Instr) (s : St) : Prop
    extends Published ws text s where
  p : s.regs R.p = ptr code.length
  pc : s.regs R.pc = ptr code.length
  rows : At s.mem 10000 (assemble code)

/-- `complete` concerns label binding only. `text` covers all fully
resolvable rows before any missing reference, without a capacity cut. -/
inductive Result (ws text : List Nat) (code : List Instr) (complete : Prop) (s : St) : Prop where
  | success (bound : complete) (done : Finished ws text code s)
  | failure (bad : ¬complete ∨ 131072 < text.length) (stop : Live ws (text.take 131072) s)

variable {s t : St} {ws text xs : List Nat} {i : Instr} {code : List Instr} {ok : Prop}

theorem Result.accept (h : Result ws text code ok s) (bound : ok) (fit : text.length ≤ 131072) :
    Finished ws text code s := by
  cases h with
  | success _ done => exact done
  | failure bad => exact False.elim (bad.elim (· bound) (Nat.not_lt_of_ge fit))

theorem Result.reject (h : Result ws text code ok s) (bad : ¬ok ∨ 131072 < text.length) :
    Live ws (text.take 131072) s := by
  cases h with
  | failure _ stop => exact stop
  | success bound done => exact False.elim (bad.elim (· bound) (Nat.not_lt_of_ge done.fit))

theorem Output.records (h : Output ws text s) : At s.mem 1048576 ws := (At_append.mp h.bytes).1

theorem Output.sys (h : Output ws text s) : At s.mem (1048576 + ws.length) text :=
  (At_append.mp h.bytes).2

theorem Output.bounds (h : Output ws text s) :
    1048576 ≤ s.regs R.cursor ∧ s.regs R.cursor ≤ s.regs R.start ∧ s.regs R.start ≤ 1245184 := by
  rw [h.cursor,h.start,List.length_append]; have := h.room; have := h.fit; omega

theorem Output.free_eq (h : Output ws text s) : free s = 131072 - text.length := by
  rw [free,h.start,h.cursor,List.length_append]; omega

namespace Live

theorem frame (h : Live ws text s) (cursor : t.regs R.cursor = s.regs R.cursor)
    (start : t.regs R.start = s.regs R.start) (same : ∀ i, 524285 ≤ i → t.mem i = s.mem i) :
    Live ws text t :=
  ⟨⟨(same _ (by decide)).trans h.split,cursor.trans h.cursor,start.trans h.start,
    At_frame h.bytes (fun i lo _ => same i (by omega)),h.room,h.fit⟩,
    (same _ (by decide)).trans h.total⟩

theorem patch (h : Live ws text s) (step : Patched s t i) (low : s.regs R.p < 75536) :
    Live ws text t := h.frame step.cursor step.start fun a hi => step.same a (by omega) (by omega)

theorem write (h : Live ws text s) (out : Wrote s xs t) :
    Live ws (text ++ xs.take (free s)) t := by
  have lo := h.bounds.1
  refine ⟨⟨(out.same _ (.inl (by omega))).trans h.split,?_,out.start.trans h.start,?_,h.room,?_⟩,
    (out.same _ (.inl (by omega))).trans h.total⟩
  · rw [out.cursor,h.cursor]; simp only [List.length_append,Nat.add_assoc]
  · rw [← List.append_assoc,At_append,← h.cursor]
    exact ⟨At_frame h.bytes fun i _ hi => out.same _ (.inl (by rwa [h.cursor])),out.bytes⟩
  · rw [List.length_append,List.length_take,h.free_eq]; have := h.fit; omega

theorem grow (h : Live ws text s) (out : Wrote s xs t) (fit : xs.length ≤ free s) :
    Live ws (text ++ xs) t := by
  have step := h.write out
  rwa [List.take_of_length_le fit] at step

theorem overflow (h : Live ws text s) (out : Wrote s xs t) (over : free s < xs.length)
    (ys : List Nat) : 131072 < (text ++ xs ++ ys).length ∧
      Live ws ((text ++ xs ++ ys).take 131072) t := by
  rw [h.free_eq] at over
  have long : 131072 < (text ++ xs).length := by rw [List.length_append]; omega
  refine ⟨by rw [List.length_append]; omega,?_⟩
  rw [List.take_append_of_le_length (Nat.le_of_lt long),List.take_append,
    List.take_of_length_le h.fit,← h.free_eq]
  exact h.write out

end Live

/-- A print loop never reaches the trie or changes the instruction rows,
index, powers, or either status cell. -/
theorem Wrote.outside (out : Wrote s xs t) (h : Live ws text s)
    (a : Nat) (away : a < 1048576 ∨ 2000000 ≤ a) : t.mem a = s.mem a := by
  have low := h.bounds.1
  have hi := (h.write out).bounds.2
  exact out.same a (by omega)

end FormLang.Stage2.RegisterGuest.Emit
