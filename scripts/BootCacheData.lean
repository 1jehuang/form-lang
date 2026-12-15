import Lean
import FormLang.Architecture.BootResumeMemory

namespace FormLang.Architecture.BootCacheData.Regression
open X86 Sys.KBootPages BootCacheLive BootCacheWalk

example {b : ByteArray} {t : Tenant} {s : MSt} (h : BootCacheWalk.Ready b t s)
    (ops : List DataOp) (low : LowTrace ops s) :
    BootCacheWalk.Ready b t (mixed ops s) := Ready.mixed h ops low

example {b : ByteArray} {t : Tenant} {s : MSt} (h : BootCacheWalk.Ready b t s)
    (ops : List DataOp) (low : LowTrace ops s) (q : Nat)
    (other : privateByte (peer t) q) : (mixed ops s).mem q = s.mem q :=
  mixed_peer h ops low q other

open Lean in
run_meta do
  for n in #[``write_private, ``private_ne_table, ``tables_store, ``pre_tables,
             ``pscSound_tables, ``Ready.store, ``private_store_peer,
             ``Ready.dataOp, ``Ready.mixed, ``walkFrom_private, ``xmiss_private,
             ``xlate_private, ``load_peer, ``store_peer, ``mixed_peer,
             ``high_store_bypass, ``high_store_user_faults, ``BootByteWalk.Coupled.translation_frame,
             ``BootByteWalk.Coupled.execute, ``BootByteWalk.image_peer,
             ``BootByteWalk.Coupled.slice_safe, ``BootByteWalk.scheduled,
             ``BootResumeMemory.data_walk, ``BootResumeMemory.guest_initial,
             ``BootResumeMemory.round_spec, ``BootResumeMemory.Rounds.safe,
             ``BootResumeMemory.resume_chain, ``BootResumeMemory.resumed,
             ``BootResumeMemory.after_switch_return] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"M2 actual mixed data: {n}: {axs}"

private def tablesMatch (b : ByteArray) (s : MSt) : Bool :=
  [Tenant.a, .b].all fun t => (List.range 4).all fun l =>
    (List.range 512).all fun i =>
      let a := s.mem ((Sys.KBootPages.root t+l)*4096+i)
      let e := entry b (Sys.KBootPages.root t+l) i
      a / 128 == e / 128 && a % 32 == e % 32

private def cacheSafe (t : Tenant) (s : MSt) : Bool :=
  (List.range 512).all fun i =>
    let v := vpn (0x200000+i*4096)
    s.tlb GTAG v == none &&
      match s.tlb (pcid s) v with
      | none => true
      | some e => (fr e == 0x200000 && !wBit e) ||
          fr e == (Sys.KBootPages.root t+4)*4096 ||
          fr e == (Sys.KBootPages.root t+5)*4096

private def pscSafe (s : MSt) : Bool :=
  [0, 0x200000, 0x3ff000, 0x400000, 2^30+0x200000, 2^39+0x200000].all fun va =>
    (List.range 3).all fun k =>
      match s.psc (pcid s) k (pkey va k) with
      | none => true
      | some p => pre s.mem va k 3 (X86.root s) true true false == some p

private def probes (b : ByteArray) (t : Tenant) : Bool := Id.run do
  let before := initial b t
  let mut s := before
  for i in List.range 512 do
    for off in [0, 4095] do
      let va := 0x200000+i*4096+off
      -- Arbitrary full payloads, including values above the modeled PTE width.
      let payload := 2^70 + i*8192 + off
      s := { s with reg := fun r => if r = 1 then va else if r = 2 then payload else s.reg r }
      s := (step (.ld 0 1) s).1
      let own := i == slot t || i == 4
      if own then
        -- A previous load fills a clean TLB entry. The first write must re-walk.
        let dirty := xlate s va true
        if dirty.1 == none then return false
        s := (step (.st 1 2) s).1
        if (xlate s va true).2.2.1 != 0 then return false
        s := (step (.st 1 2) s).1
        s := (step (.ld 3 1) s).1
        if s.reg 3 != payload then return false
      else
        -- Includes the actual shared read-only leaf, absent slots, and peer slot.
        if (xlate s va true).1 != none then return false
        s := (step (.st 1 2) s).1
  for va in [0, 0x400000, 0x600000, 2^30+0x200000, 2^39+0x200000] do
    s := { s with reg := fun r => if r = 1 then va else s.reg r }
    if (xlate s va true).1 != none then return false
    s := (step (.st 1 2) s).1
  if !tablesMatch b s || !cacheSafe t s || !pscSafe s then return false
  -- Exact equality of all peer bytes, not only equality modulo hardware A/D.
  for off in List.range 8192 do
    let q := (Sys.KBootPages.root (peer t)+4)*4096+off
    if s.mem q != before.mem q then return false
  -- The same high address faults at user privilege and is a direct-map
  -- store only for the supervisor. Exercise both audited contracts above.
  let peerPA := (Sys.KBootPages.root (peer t)+4)*4096
  let old := s.mem peerPA
  s := { s with reg := fun r => if r = 1 then KBASE+peerPA else if r = 2 then old+1 else s.reg r }
  if s.cpl != 3 || (xlate s (KBASE+peerPA) true).1.isSome then return false
  let user := (step (.st 1 2) s).1
  if user.mem peerPA != old then return false
  let supervisor := (step (.st 1 2) { s with cpl := 0 }).1
  if supervisor.mem peerPA != old+1 then return false
  return true

-- Same virtual stack page, separate physical bytes, including the last byte.
-- The failed text write exercises the fault case between successful writes.
private def bytesProbe (b : ByteArray) : Bool := Id.run do
  let m := BootByteWalk.segment b
  let mut z := (m,BootByteWalk.cold b .a)
  for t in [Tenant.a,.b] do
    let value : UInt8 := match t with | .a => 0xa5 | .b => 0x5a
    let before := z.1
    z := BootByteWalk.slice b t [⟨⟨0x20401f,by decide⟩,some value⟩,
      ⟨⟨0x200001,by decide⟩,some 0xff⟩,⟨⟨0x204fff,by decide⟩,some value⟩] z
    if z.1 0x200001 != before 0x200001 then return false
    for i in List.range 8192 do
      let pa := (Sys.KBootPages.root (peer t)+4)*4096+i
      if z.1 pa != before pa then return false
  for t in [Tenant.a,.b] do
    let value : UInt8 := match t with | .a => 0xa5 | .b => 0x5a
    let s := BootByteWalk.selectRoot b t z.2
    let r := BootByteWalk.executeByte ⟨⟨0x20401f,by decide⟩,none⟩ z.1 s
    if r.value != some value then return false
    let last := BootByteWalk.executeByte ⟨⟨0x204fff,by decide⟩,none⟩ r.bytes r.state
    if last.value != some value then return false
    let fault := BootByteWalk.executeByte ⟨⟨0x200001,by decide⟩,some 0xff⟩ last.bytes last.state
    if fault.value.isSome then return false
    z := (fault.bytes,fault.state)
  return true

private def switchProbe (b : ByteArray) : Bool := Id.run do
  let mut s := initial b .a
  for t in [Tenant.a, .b, .a, .b] do
    s := { s with reg := fun r => if r = 4 then jobCR3 b t else s.reg r }
    s := (step (.movCr3 4) s).1
    let peerPA := (Sys.KBootPages.root (peer t)+5)*4096+31
    let oldPeer := s.mem peerPA
    let value := Sys.KBootPages.root t + 10000
    s := { s with reg := fun r => if r = 1 then 0x204000+31 else if r = 2 then value else s.reg r }
    s := (step (.ld 0 1) s).1
    s := (step (.st 1 2) s).1
    s := (step (.ld 3 1) s).1
    if s.reg 3 != value || s.mem peerPA != oldPeer then return false
    if !tablesMatch b s || !cacheSafe t s || !pscSafe s then return false
  return true

open Backend.X64.Placement in
private def resumeProbe (b : ByteArray) (t : Tenant) : Bool := Id.run do
  let src := (Backend.X64.Guest.Low.input b t (imageMem b)).m
  let mut s := src
  for round in List.range 3 do
    let payload := 0xabc000 + round
    -- A peer store, a denied cross-tenant store and a conflicting stack VA.
    s := {s with reg := fun r => match r with
      | 0 => dataVA (peer t)+24 | 1 => payload | 2 => dataVA t+24
      | 3 => 0x204008 | _ => 0}
    let ops := [DataOp.store 0 1,.store 2 1,.store 3 1,.load 5 0]
    s := BootResumeMemory.round b t ops s
    if s.mem (dataPA (peer t)+24) != payload || s.reg 5 != payload then return false
    for j in List.range 256 do
      let d := 24+8*j
      let r := xlate s (dataVA t+d) false
      if r.1 != some (dataPA t+d) || r.2.2.1 != 0 ||
          s.mem (dataPA t+d) != src.mem (dataPA t+d) then return false
  -- Neither supervisor-only globals nor access-disabled PKRU are silently
  -- assumed away. Both controls must prevent a successful read translation.
  let shadow := {src with tlb := fun q _ => if q = GTAG then some 0 else none}
  for bad in [shadow, {src with pkru := 1}] do
    let r := BootResumeMemory.round b t [] bad
    if (xlate r (dataVA t) false).1.isSome then return false
  return true

end FormLang.Architecture.BootCacheData.Regression

def main (args : List String) : IO UInt32 := do
  let b ← IO.FS.readBinFile (args.headD ".lake/serverless/paired.elf")
  if !FormLang.Sys.KBootPages.accept b then
    IO.eprintln "FAIL: image tables or job CR3 rejected"
    return 1
  for t in [FormLang.Sys.KBootPages.Tenant.a,.b] do
    unless FormLang.Architecture.BootCacheData.Regression.resumeProbe b t do
      IO.eprintln "FAIL: resumed payload, TLB hit or global/PKRU controls"
      return 1
  IO.println "PASS: both resumed payloads, three peer slices, 256 words, global and PKRU controls"
  if !FormLang.Architecture.BootCacheData.Regression.bytesProbe b then
    IO.eprintln "FAIL: literal byte stores, faults or root switches"
    return 1
  IO.println "PASS: literal byte isolation across same-PCID switches and read-only faults"
  if !FormLang.Architecture.BootCacheData.Regression.probes b .a ||
      !FormLang.Architecture.BootCacheData.Regression.probes b .b ||
      !FormLang.Architecture.BootCacheData.Regression.switchProbe b then
    IO.eprintln "FAIL: actual mixed load/store regression"
    return 1
  IO.println "PASS: both tenants, actual mixed loads/stores over all 512 slots at both offsets, arbitrary payloads, clean/dirty hits, faults, exact peer bytes, table/PSC/TLB invariants, same-PCID switches, user fault and supervisor direct-map store"
  return 0
