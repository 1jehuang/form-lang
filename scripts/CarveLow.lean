import FormLang.Backend.X64CarveLow

open FormLang.Backend.X64.Carve.Low

#print axioms lowers
#print axioms native_program
#print axioms run_sound
#print axioms execute
#print axioms memory_effect
#print axioms frame
#print axioms sys_memory
#print axioms translates
#print axioms bounds
#print axioms execute_contract
#print axioms successive_memory
#print axioms warm_reachable

def snapshot (b : Bool) (stage : Nat) : List Nat :=
  let m := (result b stage (fun _ => 0)).2.m.mem
  [m (pa b), m (pa b+8), m (pa b+16), m (pa b+24)]

-- Full metadata transcripts, including the unchanged output on rejection.
example : snapshot false 0 = [0x201098, 40, 0x201080, 1] := by decide +kernel
example : snapshot false 1 = [0x201098, 40, 0x201080, 0] := by decide +kernel
example : snapshot false 2 = [0x2010c0, 0, 0x201098, 1] := by decide +kernel
example : snapshot true 0 = [0x202090, 80, 0x202080, 1] := by decide +kernel
example : snapshot true 1 = [0x202090, 80, 0x202080, 0] := by decide +kernel
example : snapshot true 2 = [0x2020e0, 0, 0x202090, 1] := by decide +kernel

-- An arbitrary physical background is universally framed by the theorem.
example (b : Bool) (m : Nat → Nat) :
    (result b 0 m).2.m.mem 0x200000 = m 0x200000 := by
  rw [frame b 0 m (Or.inl rfl) 0x200000]
  · cases b <;> rfl
  all_goals cases b <;> decide

#eval "CARVE LOW PASS: six native body paths, physical frame, Sys memory agreement"
