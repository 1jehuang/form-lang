import FormLang.Architecture.BootPortSetup

/-! Instruction count for the sequential, interference-free BootPortSetup projection.
PC is a byte offset. No cycle, device response or full CPU semantics are assumed. -/
namespace FormLang.Architecture.ServicePlatformInstallPorts

structure State where
  pc : Nat
  al : UInt8
  ah : UInt8
  dx : UInt16
  log : BootPortSetup.Trace

/-- Reject empty input, unsupported encodings and truncated operands. -/
def step (xs : List UInt8) (s : State) : Option (List UInt8 × State) :=
  match xs with
  | 0x66 :: 0xba :: lo :: hi :: t =>
    some (t, { s with pc := s.pc + 4, dx := lo.toUInt16 + 256 * hi.toUInt16 })
  | 0x66 :: 0xb8 :: lo :: hi :: t => some (t, { s with pc := s.pc + 4, al := lo, ah := hi })
  | 0xb0 :: v :: t => some (t, { s with pc := s.pc + 2, al := v })
  | 0x88 :: 0xe0 :: t => some (t, { s with pc := s.pc + 2, al := s.ah })
  | 0x66 :: 0xff :: 0xc2 :: t => some (t, { s with pc := s.pc + 3, dx := s.dx + 1 })
  | 0x31 :: 0xc0 :: t => some (t, { s with pc := s.pc + 2, al := 0, ah := 0 })
  | 0xee :: t => some (t, { s with pc := s.pc + 1, log := s.log ++ [(s.dx, s.al)] })
  | 0xe6 :: p :: t => some (t, { s with pc := s.pc + 2, log := s.log ++ [(p.toUInt16, s.al)] })
  | _ => none

/-- Charge one unit per decoded instruction, returning the unexecuted suffix. -/
def run (fuel : Nat) (xs : List UInt8) (s : State) : Option (List UInt8 × State) :=
  match fuel with
  | 0 => some (xs, s)
  | n + 1 => (step xs s).bind fun (ys, u) => run n ys u

/-- The original decoder's final log, including the incoming history. -/
private def projected (xs : List UInt8) (s : State) : Option BootPortSetup.Trace :=
  (BootPortSetup.run xs s.al s.ah s.dx).map (s.log ++ ·)

private theorem emit (log : BootPortSetup.Trace) (event : UInt16 × UInt8)
    (rest : Option BootPortSetup.Trace) :
    (rest.map (event :: ·)).map (log ++ ·) = rest.map ((log ++ [event]) ++ ·) := by
  cases rest <;> simp [List.append_assoc]

private theorem step_projected {xs ys : List UInt8} {s u : State}
    (h : step xs s = some (ys, u)) : projected xs s = projected ys u := by
  unfold step at h
  split at h <;> cases h <;> first | rfl | apply emit

/-- Any complete successful execution agrees with the original trace decoder. -/
theorem trace {fuel : Nat} {xs : List UInt8} {s t : State}
    (h : run fuel xs s = some ([], t)) :
    (BootPortSetup.run xs s.al s.ah s.dx).map (s.log ++ ·) = some t.log := by
  change projected xs s = _
  induction fuel generalizing xs s with
  | zero =>
    cases h
    change some (_ ++ ([] : BootPortSetup.Trace)) = _
    rw [List.append_nil]
  | succ n ih =>
    cases e : step xs s with
    | none => simp [run, e] at h
    | some p =>
      obtain ⟨ys, u⟩ := p
      rw [step_projected e]
      exact ih (by simpa only [run, e, Option.bind] using h)

private theorem unique {n m : Nat} {xs : List UInt8} {s t u : State}
    (h : run n xs s = some ([], t)) (k : run m xs s = some ([], u)) : n = m ∧ t = u := by
  induction n generalizing m xs s with
  | zero =>
    cases h
    cases m with
    | zero => cases k; exact ⟨rfl, rfl⟩
    | succ => contradiction
  | succ n ih =>
    cases m with
    | zero => cases k; contradiction
    | succ m =>
      cases e : step xs s with
      | none => simp [run, e] at h
      | some p =>
        obtain ⟨ys, v⟩ := p
        simp only [run, e, Option.bind] at h k
        obtain ⟨rfl, rfl⟩ := ih h k
        exact ⟨rfl, rfl⟩

private theorem append_events (events log : BootPortSetup.Trace) :
    events.foldl (fun acc event => acc ++ [event]) log = log ++ events := by
  induction events generalizing log with
  | nil => simp
  | cons e es ih => rw [List.foldl_cons, ih, List.append_assoc]; rfl

private theorem execute (s : State) : run 36 BootPortSetup.bytes.data.toList s =
    some ([], ⟨s.pc + 77, 0xfe, 0xe9, 0x3fb,
      s.log ++ (BootPortSetup.uart ++ BootPortSetup.pit ++ BootPortSetup.pic)⟩) := by
  change some (([] : List UInt8), State.mk (s.pc + 77) 0xfe 0xe9 0x3fb
    ((BootPortSetup.uart ++ BootPortSetup.pit ++ BootPortSetup.pic).foldl
      (fun acc event => acc ++ [event]) s.log)) = _
  rw [append_events]

theorem exact (s : State) (fuel : Nat) (t : State) :
    run fuel BootPortSetup.bytes.data.toList s = some ([], t) ↔
    fuel = 36 ∧ t = ⟨s.pc + 77, 0xfe, 0xe9, 0x3fb,
      s.log ++ (BootPortSetup.uart ++ BootPortSetup.pit ++ BootPortSetup.pic)⟩ := by
  constructor
  · exact fun h => unique h (execute s)
  · rintro ⟨rfl, rfl⟩
    exact execute s

end FormLang.Architecture.ServicePlatformInstallPorts
