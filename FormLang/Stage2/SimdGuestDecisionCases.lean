import FormLang.Stage2.SimdGuestDecisionBoundary

/-! Small kernel regressions for the structural decision. No example is
used to justify the general path, native, or agreement theorems. -/
namespace FormLang.Stage2.SimdGuest.Decision.Cases
open Simd.Relocation Simd.Relocation.VectorPlan SelfHost SelfHost.Stage1
open Host (Window Entry view)

private def fences (n : Nat) := (List.replicate n [5,0,0,0]).flatten
private def entries := (List.range 12).map (5248000 + ·)
private def raw := List.replicate 12 301990003 ++ [115]
private def plan := [16,1,0,0,22,0,0,0]
private def partialFrame := frame plan (fences 12) raw entries
private def complete := partialFrame ++ [5248012]
private def image : List Row := [.vector (.init 1), .vector (.bin .add 0 0 0)]

/-- A total RAM view with dirty status cells, each initially holding the
first count. Only slot 37's input interval matters for these examples. -/
private def ram (ws : List Nat) : Memory := fun a => ws[a - 8500000]?.getD 0

private theorem staged (last : Nat) : At (ram (partialFrame ++ [last])) 8500000 partialFrame := by
  intro k hk
  simp [ram, List.getElem?_append_left hk, hk]

private theorem add : check (ram complete) = .accepted plan
    ((Plan.init 1).patch ++ (Plan.bin .add 0 0 0).patch ++ [115]) := by decide +kernel

/-- An identical 84-cell prefix, with only the next cell changed. The
complete result has eight ISA cells and thirteen patched payload words. -/
theorem stale_terminal : partialFrame.length = 84 ∧ runWords partialFrame = none ∧
    At (ram complete) 8500000 partialFrame ∧ At (ram (partialFrame ++ [0])) 8500000 partialFrame ∧
    (check (ram complete)).status = (8, 0, 21) ∧
    check (ram (partialFrame ++ [0])) = .refused .relocation := by
  refine ⟨by decide, by decide, staged 5248012, staged 0, ?_, by decide +kernel⟩
  rw [add]; rfl

private theorem input : Input image raw := by
  have hit : admit (cells image) (Isa.assemble (reserve image)) = some image := by rfl
  obtain ⟨valid, fields, _, _, cap⟩ := admit_iff.mp hit
  refine ⟨valid, fields, cap, (compact_iff_edges hit).mp (by decide), ⟨rfl, ?_⟩⟩
  rw [Backend.Rv64.Reloc.words_eq]; rfl

/-- A complete physical witness, not an unproved assumption that any
prefix can be installed. No constraints on earlier scratch contents. -/
theorem native_stale_terminal {bs : Artifact.Bytes} {w : Window} {x : LinuxExec.State}
    (ok : LinuxSeed.verify bs = true) (entry : Entry w x) :
    let u := Host.install w x 8500000 complete
    Entry w u ∧ At (view w u).mem 8500000 partialFrame ∧ runWords partialFrame = none ∧
      ∃ y, Invocation bs w u y ∧ (view w y).mem 524285 = 8 ∧ (view w y).mem 524287 = 21 := by
  have fits : ∀ v ∈ complete, v < 2^64 := by
    have all : complete.all (fun v => decide (v < 2^64)) = true := by decide
    exact fun v hv => of_decide_eq_true (List.all_eq_true.mp all v hv)
  have placed := entry.rel.install (a := 8500000) (ws := complete) (by decide) fits
  have data : At (view w (Host.install w x 8500000 complete)).mem 8500000 complete := by
    intro k hk
    have len : complete.length = 85 := by decide
    have bound : 8500000 + k < LinuxSeed.guestWords := by unfold LinuxSeed.guestWords; omega
    exact (placed.ram (8500000+k) bound).trans (ProofDriver.write_at k hk)
  rw [show complete = reservation image raw by decide] at data
  obtain ⟨short, bad, rows, y, hit, call, posted⟩ := native_prefix ok placed.toEntry input data
  have pre : withoutTerminal image raw = partialFrame := by decide
  rw [pre] at short bad
  have good : runWords (reservation image raw) = some ([[16,1,0,0], [22,0,0,0]], patched image raw) :=
    by decide
  rw [good] at hit
  cases hit
  exact ⟨placed.toEntry, short, bad, y, call, posted.split, posted.total⟩

/-- The last setup slot is a fence in the ISA but not in the payload, or
vice versa. Both are reservation failures before any patch is installed. -/
theorem mismatched_spans :
    check (Isa.upd (ram complete) (8500000+3+8+48+10) 1) = .refused .reservation ∧
    check (Isa.upd (ram complete) (8500000+3+8+4*10+2) 1) = .refused .reservation ∧
    check (Isa.upd (ram complete) (8500000+3+8+48+13+10) 5248011) = .refused .reservation :=
  by decide +kernel

private def mixed (row words : List Nat) := frame [16,1,0,0] (fences 11 ++ row)
  (List.replicate 11 301990003 ++ words ++ [115]) (entries ++ [5248011 + words.length])

/-- A backward jump to an interior marker and a wide retained scalar
word fail at different stages, after the initialization patch. -/
theorem late_refusals :
    check (ram (mixed [7,1,1,0] [1])) = .refused .branch ∧
    check (ram (mixed [0,0,1,0] [2^32])) = .refused .wideWord := by decide +kernel

/-- The scalar width comes from the relocation pair, not a recompiled
literal. The ordinary guest admits eight, but not nine, retained words. -/
theorem literal_width :
    (check (ram (mixed [0,0,1,0] (List.replicate 8 1)))).status = (8,0,28) ∧
    check (ram (mixed [0,0,1,0] (List.replicate 9 1))) = .refused .scalar := by decide +kernel

/-- The unbounded named semantics do not check a scalar literal's u64
range. This example cannot be physical input under the host entry ABI. -/
theorem nat_literal :
    let words := mixed [0,0,2^64,0] [1]
    runWords words = none ∧ (check (ram words)).status = (8,0,21) ∧
    ∀ {w : Window} {x : LinuxExec.State}, Entry w x → ¬At (view w x).mem 8500000 words := by
  dsimp only
  refine ⟨by decide, by decide +kernel, ?_⟩
  intro w x entry data
  have read : (view w x).mem (8500000 + 53) = 2^64 := data 53 (by decide)
  have fit := entry.rel.mword (by decide : 8500000 + 53 < LinuxSeed.guestWords)
  rw [read] at fit
  exact Nat.lt_irrefl _ fit

end FormLang.Stage2.SimdGuest.Decision.Cases
