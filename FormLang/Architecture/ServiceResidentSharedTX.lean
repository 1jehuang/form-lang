import FormLang.Architecture.ServiceResidentHelloText
import FormLang.Architecture.ServiceResidentHelloRun
import FormLang.Architecture.ServiceResidentBusRegion

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open Hello ServiceResidentBus

private def Before (d : Nat) := 0x1007c0 ≤ d ∧ d < 0x1007c7
private def After (d : Nat) := 0x1007c0 < d ∧ d ≤ 0x1007c7

-- The increment precedes the load. Only the final branch needs a live flag.
private inductive Site (s : S) : Prop where
  | done : stopped s.pc → Site s
  | limit : s.pc = 0x11e1e2 → s.sp = 0x11b018 → Before s.di → Site s
  | jump : s.pc = 0x11e1e7 → s.sp = 0x11b018 → Before s.di → Site s
  | testReady : s.pc = 0x11e1f0 → s.sp = 0x11b018 → Before s.di → Site s
  | hit : s.pc = 0x11e1f2 → s.sp = 0x11b018 → Before s.di → Site s
  | dec : s.pc = 0x11e1f4 → s.sp = 0x11b018 → Before s.di → Site s
  | empty : s.pc = 0x11e1f7 → s.sp = 0x11b018 → Before s.di → Site s
  | statusPort : s.pc = 0x11e1f9 → s.sp = 0x11b018 → Before s.di → Site s
  | input : s.pc = 0x11e1fe → s.sp = 0x11b018 → Before s.di → Site s
  | testError : s.pc = 0x11e1ff → s.sp = 0x11b018 → Before s.di → Site s
  | clean : s.pc = 0x11e201 → s.sp = 0x11b018 → Before s.di → Site s
  | zero : s.pc = 0x11e203 → s.sp = 0x11b018 → Before s.di → Site s
  | ret : s.pc = 0x11e205 → s.sp = 0x11b018 → Before s.di → Site s
  | bump : s.pc = 0x11e206 → s.sp = 0x11b018 → Before s.di → Site s
  | dataPort : s.pc = 0x11e20a → s.sp = 0x11b018 → After s.di → Site s
  | load : s.pc = 0x11e20f → s.sp = 0x11b018 → After s.di → Site s
  | write : s.pc = 0x11e213 → s.sp = 0x11b018 → After s.di → Site s
  | compare : s.pc = 0x11e214 → s.sp = 0x11b018 → After s.di → Site s
  | again : s.pc = 0x11e21b → s.sp = 0x11b018 → After s.di → s.zf = (s.di == 0x1007c7) → Site s

variable {m b : Prime.Mem} {st : ServicePilotWirePoll.Status} {s : S}

private theorem imageEq (same : ∀ a, Safe a → m a = b a) {a : Nat}
    (range : (0x1007c0 ≤ a ∧ a < 0x1007c7) ∨ (0x11e1e2 ≤ a ∧ a < 0x11e230)) :
    Prime.image m a = Prime.image b a := by
  unfold Prime.image
  rw [same]
  constructor
  · unfold ServiceResidentDma.reserved; omega
  · intro t
    cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega

private def Tick (m b : Prime.Mem) (st : ServicePilotWirePoll.Status) (s : S) : Prop :=
  step m st s = step b st s ∧ ∀ u, step b st s = some u → Site u

private theorem move {pc op k} (same : ∀ a, Safe a → m a = b a)
    (atPC : s.pc = pc) (range : 0x11e1e2 ≤ pc ∧ pc ≤ 0x11e21b)
    (code : fetch b pc = some (op,k))
    (eq : act m st op k s = act b st op k s)
    (next : Site (act b st op k s)) : Tick m b st s := by
  have frame : fetch m pc = fetch b pc := by
    unfold fetch ServiceLoader.block
    apply congrArg decode
    apply congrArg List.ofFn
    funext i
    exact imageEq same (.inr (by omega))
  unfold Tick step
  rw [atPC, frame, code]
  by_cases halt : stopped pc
  · simp [halt]
  simp only [halt, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, eq]
  split <;> simp_all only [and_self, Option.some.injEq, forall_eq',
    reduceCtorEq, false_implies, implies_true]

private theorem tick (t : Text b) (same : ∀ a, Safe a → m a = b a)
    (site : Site s) : Tick m b st s := by
  cases site with
  | done h => simp [Tick, step, h]
  | limit h sp d =>
    refine move same h (by decide) (at_11e1e2 t) rfl ?_
    simp only [act, h]
    exact .jump rfl sp d
  | jump h sp d =>
    refine move same h (by decide) (at_11e1e7 t) rfl ?_
    simp only [act, h]
    exact .statusPort rfl sp d
  | testReady h sp d =>
    refine move same h (by decide) (at_11e1f0 t) rfl ?_
    simp only [act, h]
    exact .hit rfl sp d
  | hit h sp d =>
    refine move same h (by decide) (at_11e1f2 t) rfl ?_
    simp only [act, h]
    split
    · exact .dec rfl sp d
    · exact .bump rfl sp d
  | dec h sp d =>
    refine move same h (by decide) (at_11e1f4 t) rfl ?_
    simp only [act, h]
    exact .empty rfl sp d
  | empty h sp d =>
    refine move same h (by decide) (at_11e1f7 t) rfl ?_
    simp only [act, h]
    split
    · exact .zero rfl sp d
    · exact .statusPort rfl sp d
  | statusPort h sp d =>
    refine move same h (by decide) (at_11e1f9 t) rfl ?_
    simp only [act, h]
    exact .input rfl sp d
  | input h sp d =>
    refine move same h (by decide) (at_11e1fe t) rfl ?_
    simp only [act, h]
    exact .testError rfl sp d
  | testError h sp d =>
    refine move same h (by decide) (at_11e1ff t) rfl ?_
    simp only [act, h]
    exact .clean rfl sp d
  | clean h sp d =>
    refine move same h (by decide) (at_11e201 t) rfl ?_
    simp only [act, h]
    split
    · exact .testReady rfl sp d
    · exact .zero rfl sp d
  | zero h sp d =>
    refine move same h (by decide) (at_11e203 t) rfl ?_
    simp only [act, h]
    exact .ret rfl sp d
  | ret h sp d =>
    refine move same h (by decide) (at_11e205 t) ?_ ?_
    · have slot : Safe 0x11b018 := by
        constructor
        · unfold ServiceResidentDma.reserved; decide
        · intro u; cases u <;> unfold ServicePilotDenied.TableByte Sys.KBootPages.root <;> decide
      simp only [act, sp, same _ slot]
    · apply Site.done
      right
      simp only [act, sp, t.slot]
  | bump h sp d =>
    refine move same h (by decide) (at_11e206 t) rfl ?_
    simp only [act, h]
    refine .dataPort rfl sp ?_
    change After ((s.di + 1) % 2^64)
    unfold Before at d
    unfold After
    omega
  | dataPort h sp d =>
    refine move same h (by decide) (at_11e20a t) rfl ?_
    simp only [act, h]
    exact .load rfl sp d
  | load h sp d =>
    refine move same h (by decide) (at_11e20f t) ?_ ?_
    · have addr : (s.di + 2^64 - 1) % 2^64 = s.di - 1 := by unfold After at d; omega
      simp only [act, addr, imageEq same (a := s.di - 1) (.inl (by unfold After at d; omega))]
    simp only [act, h]
    exact .write rfl sp d
  | write h sp d =>
    refine move same h (by decide) (at_11e213 t) rfl ?_
    simp only [act, h]
    exact .compare rfl sp d
  | compare h sp d =>
    refine move same h (by decide) (at_11e214 t) rfl ?_
    simp only [act, h]
    exact .again rfl sp d rfl
  | again h sp d z =>
    refine move same h (by decide) (at_11e21b t) rfl ?_
    simp only [act, h, z, beq_iff_eq]
    split
    · exact .done (.inl rfl)
    · exact .limit rfl sp (by unfold After at d; change Before s.di; unfold Before; omega)

private theorem reached (t : Text b) {n u} (site : Site s)
    (path : run b st n s = some u) : Site u := by
  induction n generalizing s with
  | zero => rw [run, Option.some.injEq] at path; exact path ▸ site
  | succ n ih =>
    rw [run] at path
    cases h : step b st s with
    | none => simp [h] at path
    | some v =>
      rw [h] at path
      exact ih ((tick (st := st) t (m := b) (fun _ _ => rfl) site).2 v h) path

theorem tx {x p st n u} (set : Prime.Setup x p)
    (path : Hello.run p.mem st n (Hello.start p) = some u) {m : Prime.Mem}
    (same : ∀ a, ServiceResidentBus.Safe a → m a = p.mem a) :
    Hello.step m st u = Hello.step p.mem st u := by
  obtain ⟨t, initial⟩ := Hello.attached set
  rw [initial] at path
  have first : Before 0x1007c0 := by unfold Before; decide
  exact (tick (st := st) t same (reached t (.limit rfl rfl first) path)).1

#print axioms tx
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
