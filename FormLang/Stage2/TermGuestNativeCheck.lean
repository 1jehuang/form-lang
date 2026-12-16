import FormLang.Stage2.LinuxExecSeed

/-!
# A native check for addition carry on an actual guest call

Use only the bytes, the memory environment, the initial x86 state, the
entry offset and an instruction count. No Form records or named path are
inputs. The check does not inspect the result bit. A truncated prefix,
wrong count, fault or exit request is not a successful check.
-/
namespace FormLang.Stage2.TermGuest
open LinuxSeed LinuxExec
open Hardware.MemoryAccess (Env)

/-- Only ADD carry matters, not carry after SUB, SBB or CMP. -/
def NoCarry (bs : Artifact.Bytes) (e : Env) (start : Nat) (x : State) : Prop :=
  ∀ ⦃ip u k⦄, Steps bs e start x ip u k → fetch bs ip = some .addAD → u.add.cf = false

/-- Stop exactly at the private return boundary. Every step uses the
production Linux instruction decoder and x86 transition function. -/
def replay (bs : Artifact.Bytes) (e : Env) : Nat → Nat → State → Option State
  | 0, ip, x => if ip = returnIP then some x else none
  | n+1, ip, x => do
    let op ← fetch bs ip
    if op = .addAD ∧ x.add.cf = true then none else
      let (j,y) ← tick e ip x op
      replay bs e n j y

def checkAdds (bs : Artifact.Bytes) (e : Env) (n ip : Nat) (x : State) : Bool :=
  (replay bs e n ip x).isSome

variable {bs : Artifact.Bytes} {e : Env} {ip j n : Nat} {x y z : State} {op : Op}

private theorem noCarry_step (read : fetch bs ip = some op) (step : tick e ip x op = some (j,y)) :
    NoCarry bs e ip x ↔ ¬(op = .addAD ∧ x.add.cf = true) ∧ NoCarry bs e j y := by
  constructor
  · intro clear
    refine ⟨?_,fun _ _ _ path => clear (.step read step path)⟩
    rintro ⟨rfl,set⟩
    exact Bool.noConfusion ((clear .refl read).symm.trans set)
  · rintro ⟨first,rest⟩ _ _ _ path hit
    cases path with
    | refl => exact Bool.eq_false_iff.mpr fun set => first ⟨Option.some.inj (read.symm.trans hit),set⟩
    | step f t tail =>
      cases Option.some.inj (read.symm.trans f)
      cases Option.some.inj (step.symm.trans t)
      exact rest tail hit

private theorem stopped (ok : verify bs = true) : NoCarry bs e returnIP x := by
  obtain ⟨_,_,file⟩ := verify_iff.mp ok
  have endpc : fetch bs returnIP = none := by
    change decodeOp ((slice bs (0x100+0x23c) 10).map UInt8.toNat) = none
    rw [← slice_slice bs 0x100 624 0x23c 10 (by decide), (sections file).launcher]
    decide +kernel
  intro _ _ _ path hit
  cases path with
  | refl => cases endpc.symm.trans hit
  | step f _ _ => cases endpc.symm.trans f

theorem replay_iff (ok : verify bs = true) : replay bs e n ip x = some z ↔
    Steps bs e ip x returnIP z n ∧ NoCarry bs e ip x := by
  induction n generalizing ip x with
  | zero =>
    rw [replay,Option.ite_none_right_eq_some,Option.some.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨.refl,stopped ok⟩
    · rintro ⟨run,_⟩; cases run; exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [replay,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.ite_none_left_eq_some]
    constructor
    · rintro ⟨op,f,clear,⟨j,y⟩,t,tail⟩
      obtain ⟨path,clean⟩ := ih.mp tail
      exact ⟨.step f t path,(noCarry_step f t).mpr ⟨clear,clean⟩⟩
    · rintro ⟨path,clean⟩
      cases path with
      | step f t tail =>
        obtain ⟨clear,rest⟩ := (noCarry_step f t).mp clean
        exact ⟨_,f,clear,_,t,ih.mpr ⟨tail,rest⟩⟩

theorem checkAdds_iff (ok : verify bs = true) : checkAdds bs e n ip x = true ↔
    (∃ z, Steps bs e ip x returnIP z n) ∧ NoCarry bs e ip x := by
  rw [checkAdds,Option.isSome_iff_exists]
  constructor
  · rintro ⟨z,hit⟩
    obtain ⟨steps,clean⟩ := (replay_iff ok).mp hit
    exact ⟨⟨z,steps⟩,clean⟩
  · rintro ⟨⟨z,steps⟩,clean⟩; exact ⟨z,(replay_iff ok).mpr ⟨steps,clean⟩⟩

/-- When an actual completed call is available, failure pinpoints a
fetched native ADD with carry, not a property of any guessed Form trace. -/
theorem checkAdds_failure (ok : verify bs = true) (run : Steps bs e ip x returnIP y n) :
    checkAdds bs e n ip x = false ↔
      ∃ j z k, Steps bs e ip x j z k ∧ fetch bs j = some .addAD ∧ z.add.cf = true := by
  rw [Bool.eq_false_iff,ne_eq,checkAdds_iff ok]
  constructor
  · intro bad
    apply Classical.byContradiction
    intro none
    exact bad ⟨⟨y,run⟩,fun j z k steps op => Bool.eq_false_iff.mpr
      (fun set => none ⟨j,z,k,steps,op,set⟩)⟩
  · rintro ⟨_,_,_,steps,add,set⟩ ⟨_,clear⟩
    exact Bool.noConfusion ((clear steps add).symm.trans set)

end FormLang.Stage2.TermGuest
