import FormLang.Architecture.ServicePlatform

namespace FormLang.Architecture.ServicePlatformInstallMode
open ServicePlatform ServiceModeSwitch BootByteWalk

/-- Opcode guards of the straight-line projection.
The ECX check belongs to RDMSR, not a separate instruction. -/
private def guards (xs : List UInt8) : List Bool :=
  let op := fun (i : Nat) (bs : List UInt8) => (xs.drop i).take bs.length == bs
  let ecx := ((xs.drop 26).take 4).foldr (fun b hi => b.toNat + 256 * hi) 0
  [op 0 [0xfa], op 1 [0xfc], op 2 [0x0f,1,0x15],
   op 9 [0xb8], op 14 [0x0f,0x22,0xe0], op 17 [0xb8],
   op 22 [0x0f,0x22,0xd8], op 25 [0xb9],
   op 30 [0x0f,0x32] && ecx == 0xc0000080, op 32 [0x0d],
   op 37 [0x0f,0x30], op 39 [0x0f,0x20,0xc0],
   op 42 [0x0d], op 47 [0x0f,0x22,0xc0], op 50 [0xea]]

/-- For arbitrary streams the guard fold is definitionally the existing run.
Lean infers the final control action from that run, without reimplementing it. -/
private theorem factor (xs : List UInt8) (s : Input) :
    ∃ t : Output, run xs s = if admitted s then do
      guard (xs.length == 57)
      (guards xs).foldr (fun (p : Bool) rest => do guard p; rest) (some t)
    else none := by
  exact ⟨_, rfl⟩

private theorem passed (gs : List Bool) (u t : Output)
    (ok : gs.foldr (fun (p : Bool) rest => do guard p; rest) (some u) = some t) :
    gs.count true = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | false => contradiction
    | true => simp [ih ok]

/-- Count successful opcode guards, only on a completed switch. This is
neither a cycle count nor a claim of physical execution. -/
def decodedCount (xs : List UInt8) (s : Input) : Option Nat :=
  (run xs s).map fun _ => (guards xs).count true

variable {initial ram : Bytes} {s : Input}

theorem count (h : Handoff initial ram) (r : Ready s) :
    ∃ t, Entry ram s t ∧ decodedCount (ServiceLoader.block ram s.ip 57) s = some 15 := by
  obtain ⟨t, e⟩ := enter h r
  refine ⟨t, e, ?_⟩
  rw [decodedCount, e.run, Option.map_some]
  have ok := e.run
  obtain ⟨u, eq⟩ := factor (ServiceLoader.block ram s.ip 57) s
  unfold Ready at r
  rw [eq, ite_eq_left r, show (ServiceLoader.block ram s.ip 57).length = 57 from
    List.length_ofFn] at ok
  rw [passed (guards (ServiceLoader.block ram s.ip 57)) u t ok]
  rfl

theorem truncated (_h : Handoff initial ram) (r : Ready s) :
    run (ServiceLoader.block ram s.ip 56) s = none := by
  obtain ⟨u, eq⟩ := factor (ServiceLoader.block ram s.ip 56) s
  unfold Ready at r
  rw [eq, ite_eq_left r, show (ServiceLoader.block ram s.ip 56).length = 56 from
    List.length_ofFn]
  rfl

end FormLang.Architecture.ServicePlatformInstallMode
