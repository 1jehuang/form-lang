import FormLang.Levenshtein.VerticalCall

/-! Regression witnesses for the scope of the candidate. No new policy or
production import. The native publisher still requires the named certificate
for the exact submitted bytes. -/
namespace VerticalReview
open FormLang.Hardware FormLang.Hardware.RegisterFile FormLang.Hardware.Avx2Leaf
open FormLang.Levenshtein.VerticalCall FormLang.Runtime

-- A tied competitor stores early and overwrites the source of its store.
private def reuse : Code :=
  ⟨[⟨.andNot,3,0,2⟩], 3, [⟨.andNot,3,1,2⟩, ⟨.andNot,0,3,0⟩]⟩

example : assembleLeaf reuse = [0xc5,0xfd,0xdf,0xda, 0xc5,0xfe,0x7f,0x1f,
    0xc5,0xf5,0xdf,0xda, 0xc5,0xe5,0xdf,0xc0, 0xc3] := rfl

example (w : World) (on : allowed w) (i : Input) :
    Returns w.features i (assembleLeaf reuse) (Result i.regs) ∧
    bill (assembleLeaf reuse) .instructions = 5 ∧ bill (assembleLeaf reuse) .bytes = 17 :=
  ⟨(returns_iff _ on _ _ _).mpr ⟨reuse, Avx2Leaf.roundtrip _, result i⟩, rfl, rfl⟩

-- The same first ANDN encoded with VEX3 is correct but dominated.
private def longer : Artifact := [0xc4,0xe1,0x7d] ++ bytes.drop 2

example (w : World) (on : allowed w) (i : Input) :
    Returns w.features i longer (Result i.regs) ∧ ¬ Released policy longer :=
  ⟨(returns_iff _ on _ _ _).mpr ⟨code, rfl, result i⟩, reject_larger _ (by decide)⟩

-- Rejection precedes *all* effects, even with a valid executable prefix.
example (e : Memory.Attempt) (s : Vectors) (f : Frame) :
    ¬ Attempted exampleWorld.features (bytes ++ [0x90]) f s e := by
  rw [attempts_exact _ rfl]
  have bad : Avx2Leaf.decode (bytes ++ [0x90]) = none := rfl
  simp [bad]

-- A fitting last slot is not enough: the post-pop RSP must still be low.
example : (2^47 - 8 : Nat) % 16 = 8 ∧ 2^47 - 8 + 8 = limit := by decide

-- The output crosses a page into a lower physical page, a denied page,
-- or a page containing the return slot. Virtual separation alone is insufficient.
open FormLang.Hardware.MemoryAccess

private def pages (phys : Nat) (write : Bool) : Env := ⟨limit, limit, fun a =>
  if 0x4000 ≤ a ∧ a < 0x5000 then some ⟨phys + (a - 0x4000), true, write, .ram⟩
  else some ⟨a, true, true, .ram⟩⟩

example : resolve (pages 0x1000 true) .write 0x3ff8 32 =
    .ok (List.range' 0x3ff8 8 ++ List.range' 0x1000 24) := rfl
example : resolve (pages 0x1000 false) .write 0x3ff8 32 =
    .error (.fault .permission 0x4000) := rfl
example : ∃ dst slot, resolve (pages 0x5000 true) .write 0x3ff8 32 = .ok dst ∧
    resolve (pages 0x5000 true) .read 0x5008 8 = .ok slot ∧
    0x5008 ∈ dst ∧ 0x5008 ∈ slot :=
  ⟨List.range' 0x3ff8 8 ++ List.range' 0x5000 24, List.range' 0x5008 8,
    rfl, rfl, by decide, by decide⟩

-- The frame protects *physical* bytes outside the destination. A third
-- virtual address for an output byte sees the write even in a valid frame.
private def aliasFrame : Frame := { Frame.sample with
  env := pages 0x2000 true, writeOK := by rfl, readOK := by rfl }
private def regs : Vectors := fun r _ => if r = 2 then 1 else 0
private def observe (m : Ram) := load aliasFrame.env m 0x4001 1

example : ∀ i, regs 1 i &&& regs 0 i = regs 1 i := by intro i; simp [regs]
example : observe aliasFrame.ram = .ok 0 := rfl
example : (do let t ← finish aliasFrame code regs; observe t.ram) = .ok 1 := rfl

end VerticalReview
