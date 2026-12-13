import Lean
import FormLang.Architecture.BootByteWalk

namespace FormLang.Architecture.BootCacheWalk.Regression
open X86 Sys.KBootPages BootCacheLive

example {b : ByteArray} (cert : accept b = true) (t : Tenant)
    (ops : List (Nat × Nat)) : Ready b t (loads ops (initial b t)) :=
  (Ready.initial cert t).loads ops

example {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    {va p : Nat} {wr : Bool} (low : va < KBASE)
    (success : (xlate s va wr).1 = some p) : ¬ privateByte (peer t) p :=
  xlate_no_cross h.live h.psc h.tlb h.user low success

-- A successful write miss is proved against image words, not a supplied Walk.
example {b : ByteArray} {t : Tenant} {s : MSt} (h : Ready b t s)
    (va p : Nat) (success : (xmiss s va true).1 = some p) :
    Walk b (Sys.KBootPages.root t) .write va p :=
  xmiss_walk h.live h.psc h.user va true p success

example (b : ByteArray) (mem : Nat → Nat) : ¬ Ready b .a (BootCache.stale mem) := by
  intro h
  have hg := h.tlb.globals 516 (274*4096+4) (by rfl)
  simp [uBit] at hg

open Lean in
run_meta do
  for n in #[``BootByteWalk.segment_realizes, ``BootByteWalk.four_levels,
             ``BootByteWalk.cache_corresponds, ``BootByteWalk.realized_walk,
             ``BootByteWalk.translate_agrees, ``BootByteWalk.image_no_cross,
             ``walkFrom_image, ``LeafImage.walk, ``xmiss_walk,
             ``LeafImage.frame_bounds, ``LeafImage.cache_safe, ``xmiss_safe,
             ``xlate_safe, ``xlate_no_cross, ``load_safe, ``Ready.initial,
             ``Ready.load, ``Ready.loads, ``Ready.switch, ``interpreted_tables,
             ``tableWordView_interprets, ``interpreted_table_view,
             ``byteImageMem_realizes, ``byteImageMem_tables] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"M2 walk/fill: {n}: {axs}"

private def cachedSafe (s : MSt) (t : Tenant) : Bool :=
  (List.range 512).all fun i =>
    let v := vpn (0x200000 + i*4096)
    s.tlb GTAG v == none &&
      match s.tlb (pcid s) v with
      | none => true
      | some e => (fr e == 0x200000 && !wBit e) ||
          fr e == (Sys.KBootPages.root t+4)*4096 ||
          fr e == (Sys.KBootPages.root t+5)*4096

private def tablesMatch (b : ByteArray) (s : MSt) : Bool :=
  [Tenant.a, .b].all fun t => (List.range 4).all fun l =>
    (List.range 512).all fun i =>
      let a := s.mem ((Sys.KBootPages.root t+l)*4096+i)
      let e := entry b (Sys.KBootPages.root t+l) i
      a / 128 == e / 128 && a % 32 == e % 32

private def expectedPA (t : Tenant) (i : Nat) (wr : Bool) : Option Nat :=
  if i = 0 then if wr then none else some 0x200000
  else if i = slot t then some ((Sys.KBootPages.root t+4)*4096)
  else if i = 4 then some ((Sys.KBootPages.root t+5)*4096)
  else none

-- Carry literal accessed/dirty bytes through a read, a write translation and
-- a second write. Permission faults must not dirty the read-only text page.
private def byteProbe (b : ByteArray) (t : Tenant) (i : Nat) : Bool := Id.run do
  let va := 0x200000 + i*4096
  let addr := (Sys.KBootPages.root t + 3)*4096 + 8*i
  let bytes := BootByteWalk.segment b
  let s := BootByteWalk.cold b t
  let read := BootByteWalk.translate bytes s va false
  if read.1 != expectedPA t i false || read.2.2.1 != 4 then return false
  let r := BootByteWalk.advance s va false
  let write := BootByteWalk.translate read.2.2.2 r va true
  if write.1 != expectedPA t i true then return false
  let before := BootByteWalk.word read.2.2.2 addr
  let after := BootByteWalk.word write.2.2.2 addr
  if after != (if write.1.isSome then setD before else before) then return false
  if write.1.isSome then
    if !dBit before && write.2.2.1 != 1 then return false
    let w := BootByteWalk.advance r va true
    let again := BootByteWalk.translate write.2.2.2 w va true
    if again.1 != write.1 || again.2.2.1 != 0 then return false
  return true

private def probes (b : ByteArray) (t : Tenant) : Bool := Id.run do
  let mut s := initial b t
  for i in List.range 512 do
    let va := 0x200000 + i*4096
    if !byteProbe b t i then return false
    -- Cold byte walk against the ELF itself, including the physical PTE
    -- address and the accessed-bit update on each mapped leaf.
    let bytes := BootByteWalk.segment b
    let walk := BootByteWalk.fromCache bytes (initial b t) va
    if walk.2.1 != 4 then return false
    match walk.1 with
    | none => if (expectedPA t i false).isSome then return false
    | some l =>
      if !l.u || some l.frame != expectedPA t i false ||
          l.w != (expectedPA t i true).isSome ||
          l.addr != (Sys.KBootPages.root t + 3)*4096 + 8*i ||
          BootByteWalk.word walk.2.2 l.addr != setA (BootByteWalk.word bytes l.addr) then
        return false
    s := { s with reg := fun r => if r = 1 then va else s.reg r }
    if (xlate s va false).1 != expectedPA t i false then return false
    s := (step (.ld 0 1) s).1
    if (xlate s va true).1 != expectedPA t i true then return false
    s := { translated s va true with psc := fillPsc s va }
    if i = slot t || i = 4 then
      if (xlate s va true).2.2.1 != 0 then return false
  if !cachedSafe s t || !tablesMatch b s then return false
  -- Root-/PDPT-index faults and supervisor huge leaves cannot fill user slots.
  for va in [0, 0x400000, 0x600000, 2^30 + 0x200000, 2^39 + 0x200000] do
    if (xlate s va false).1 != none then return false
  -- Explicit regression for the representation seam. Do not pretend normalized
  -- model-indexed table memory is literal byte-addressed loaded memory.
  let raw := byteImageMem b
  let literal := { initial b t with mem := raw }
  let va := 0x200000 + slot t*4096
  if (xlate literal va false).1 != none then return false
  if (xlate (initial b t) va false).1 != expectedPA t (slot t) false then return false
  let interpreted := { initial b t with mem := tableWordView raw }
  if (xlate interpreted va false).1 != expectedPA t (slot t) false then return false
  return true

private def switchProbe (b : ByteArray) : Bool := Id.run do
  let mut s := { initial b .a with reg := fun _ => 0x204000 }
  s := (step (.ld 0 1) s).1
  for t in [Tenant.b, .a, .b] do
    s := { s with reg := fun r => if r = 2 then jobCR3 b t else s.reg r }
    s := (step (.movCr3 2) s).1
    let miss := xlate s 0x204000 false
    if miss.1 != some ((Sys.KBootPages.root t+5)*4096) || miss.2.2.1 != 4 then
      return false
    s := (step (.ld 0 1) s).1
    if !cachedSafe s t || !tablesMatch b s then return false
  return true

end FormLang.Architecture.BootCacheWalk.Regression

def main (args : List String) : IO UInt32 := do
  let b ← IO.FS.readBinFile (args.headD ".lake/serverless/paired.elf")
  if !FormLang.Sys.KBootPages.accept b then
    IO.eprintln "FAIL: image tables or job CR3 rejected"
    return 1
  if !FormLang.Architecture.BootCacheWalk.Regression.probes b .a ||
      !FormLang.Architecture.BootCacheWalk.Regression.probes b .b ||
      !FormLang.Architecture.BootCacheWalk.Regression.switchProbe b then
    IO.eprintln "FAIL: normalized live walk/fill regression"
    return 1
  IO.println "PASS: both tenants, all 512 PT slots byte-level A/D translations, repeat writes and normalized read/write, TLB/A-D checks, supervisor/prefix faults, same-PCID switches, explicit literal-byte normalization seam"
  return 0
