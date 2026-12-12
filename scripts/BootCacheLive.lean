import Lean
import FormLang.Architecture.BootCacheLive

namespace FormLang.Architecture.BootCacheLive.Regression
open X86 Sys.KBootPages

/-- A/D-only in the old weak sense need not retain frame or permissions. -/
example : ADonly (fun _ => 7) (fun _ => 0x112027) := by
  intro _
  exact Or.inr (show AD 0x112027 from by unfold AD; decide)

example : ¬ SameMem (fun _ => 7) (fun _ => 0x112027) := by
  intro h
  have x := h 0
  exact (by unfold X86.Ni.Same; decide : ¬ X86.Ni.Same 7 0x112027) x

example {b : ByteArray} (cert : accept b = true) (t : Tenant)
    (ops : List (Nat × Nat)) :
    Live b t (loads ops (initial b t)) ∧ PscSound (loads ops (initial b t)) :=
  loads_preserve (initial_live cert t) (initial_psc b t) ops

open Lean in
run_meta do
  for n in #[``walkL_same, ``xmiss_same, ``xlate_same, ``live_of_job,
             ``live_expected, ``live_translate, ``pscSound_fill,
             ``pscSound_translate_fill, ``live_load, ``pscSound_load,
             ``imageMem_tables, ``initial_live, ``initial_psc, ``loads_preserve] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"M2 live cache: {n}: {axs}"

private def same (a b : Nat) : Bool := a / 128 == b / 128 && a % 32 == b % 32

private def tablesMatch (b : ByteArray) (s : MSt) : Bool :=
  [Tenant.a, .b].all fun t => (List.range 4).all fun l =>
    (List.range 512).all fun i =>
      same (s.mem ((Sys.KBootPages.root t + l) * 4096 + i))
        (entry b (Sys.KBootPages.root t + l) i)

private def pscMatches (s : MSt) (va : Nat) : Bool :=
  (List.range 3).all fun k =>
    match s.psc (pcid s) k (pkey va k) with
    | none => true
    | some p => pre s.mem va k 3 (X86.root s) true true false == some p

private def probes (b : ByteArray) (t : Tenant) : Bool := Id.run do
  let va := 0x200000 + slot t * 4096
  let target := (Sys.KBootPages.root t + 4) * 4096
  let s := { initial b t with reg := fun _ => va }
  -- Cold miss, with A updates and PSC/TLB fills from the actual load semantics.
  let cold := xlate s va false
  if cold.1 != some target || cold.2.2.1 != 4 then return false
  let warm := (step (.ld 0 1) s).1
  if !tablesMatch b warm || !pscMatches warm va then return false
  if warm.psc (pcid warm) 0 (pkey va 0) == none then return false
  -- Cached read has no walk. A clean cached write re-walks from the PT PSC hit.
  if (xlate warm va false).2.2.1 != 0 then return false
  let write := xlate warm va true
  if write.1 != some target || write.2.2.1 != 1 then return false
  let dirty := { translated warm va true with psc := fillPsc warm va }
  let leafAddr := (Sys.KBootPages.root t + 3) * 4096 + slot t
  if !aBit (dirty.mem leafAddr) || !dBit (dirty.mem leafAddr) then return false
  if !tablesMatch b dirty || !pscMatches dirty va then return false
  -- A second write uses the now-dirty TLB slot, and a guard remains faulting.
  if (xlate dirty va true).2.2.1 != 0 then return false
  if (xlate dirty 0x205000 false).1 != none then return false
  -- Shared text cannot become writable through this fill sequence.
  if (xlate dirty 0x200000 true).1 != none then return false
  return true

end FormLang.Architecture.BootCacheLive.Regression

def main (args : List String) : IO UInt32 := do
  let file := args.headD ".lake/serverless/paired.elf"
  let b ← IO.FS.readBinFile file
  if !FormLang.Sys.KBootPages.accept b then
    IO.eprintln "FAIL: image tables or job CR3 rejected"
    return 1
  if !FormLang.Architecture.BootCacheLive.Regression.probes b .a ||
      !FormLang.Architecture.BootCacheLive.Regression.probes b .b then
    IO.eprintln "FAIL: live cache regression"
    return 1
  IO.println "PASS: both actual image roots, cold/hot reads, clean-write PSC rewalk, A/D preservation, guard and shared-text faults"
  return 0
