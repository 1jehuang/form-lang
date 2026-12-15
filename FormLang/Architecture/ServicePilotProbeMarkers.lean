import FormLang.Architecture.ServicePilotTickMemory
import FormLang.Architecture.ServicePilotTickPages
import FormLang.Architecture.ServicePilotTickTag
import FormLang.Architecture.ServicePilotGprRestore

namespace FormLang.Architecture.ServicePilotProbeMarkers
open Backend.X64
open BootCacheWalk (Ready)
open ServicePilotWitnessElf (pilot)
open ServicePilotTickPages (Valid data_cached stack_cached)
open ServicePilotDeliveredAD (OffTables)
open ServicePilotStackResidue (xlate_reach reach_not_table)
open ServicePilotGprRestore (ready_withReg)

/-- Local operands for a quadword store of immediate 1. Only the temporary
register file is discarded, not the machine effects of translation and store. -/
private def store (x : XSt) (v : Nat) : XSt :=
  let localRegs := (x.set 0 v).set 1 1
  let u := (X86.step (.st 0 1) localRegs.m).1
  { x with m := { u with reg := x.m.reg } }

def data (x : XSt) : XSt := store x 0x201000

def push (x : XSt) : XSt :=
  let v := x.r RSP - 8
  store (x.set RSP v) v

def mark (x : XSt) : XSt := push (data x)

private theorem effect {x : XSt} {v p : Nat} (h : Ready pilot .a x.m)
    (low : v < X86.KBASE) (tr : (X86.xlate x.m v true).1 = some p)
    (cache : Valid (X86.xlate x.m v true).2.1) :
    let y := store x v
    Ready pilot .a y.m ∧ Valid y.m.tlb ∧ y.m.pkru = x.m.pkru ∧ y.m.cr3 = x.m.cr3 ∧
    (∀ tag, tag ≠ X86.pcid x.m → y.m.tlb tag = x.m.tlb tag) ∧
    ∀ a, OffTables a → y.m.mem a = X86.upd x.m.mem p 1 a := by
  let t := (x.set 0 v).set 1 1
  have ht : Ready pilot .a t.m := ready_withReg h _
  obtain ⟨r, _, tlb, key, mem⟩ := ServicePilotTickMemory.write (ra := 0) (rs := 1)
    (p := p) ht tr low
  obtain ⟨root, inactive⟩ := ServicePilotTickTag.control ht (.st 0 1)
  refine ⟨ready_withReg r _, ?_, key, root, inactive, mem⟩
  change Valid (X86.step (.st 0 1) t.m).1.tlb
  rw [tlb]
  exact cache

structure Result (x y : XSt) : Prop where
  ready : Ready pilot .a y.m
  valid : Valid y.m.tlb
  key : y.m.pkru = 0
  cr3 : y.m.cr3 = x.m.cr3
  inactive : ∀ tag, tag ≠ X86.pcid x.m → y.m.tlb tag = x.m.tlb tag
  regs : y.m.reg = X86.upd x.m.reg RSP 0x204ff8
  sp : y.r RSP = 0x204ff8
  cf : y.cf = x.cf
  zf : y.zf = x.zf
  df : y.df = x.df
  dataTarget : (X86.xlate x.m 0x201000 true).1 = some 0x107000
  stackTarget : (X86.xlate (data x).m 0x204ff8 true).1 = some 0x108ff8
  midReady : Ready pilot .a (data x).m
  midValid : Valid (data x).m.tlb
  midKey : (data x).m.pkru = 0
  data : y.m.mem 0x107000 = 1
  stack : y.m.mem 0x108ff8 = 1
  frame : ∀ a, OffTables a → a ≠ 0x107000 → a ≠ 0x108ff8 → y.m.mem a = x.m.mem a

theorem run {x : XSt} (h : Ready pilot .a x.m) (ok : Valid x.m.tlb)
    (key : x.m.pkru = 0) (sp : x.r RSP = 0x205000) : Result x (mark x) := by
  obtain ⟨td, cd⟩ := data_cached (v := 0x201000) h ok key (by decide) (by decide) true
  change (X86.xlate x.m 0x201000 true).1 = some 0x107000 at td
  obtain ⟨hd, vd, kd, rd, id, md⟩ := effect h (by decide : 0x201000 < X86.KBASE) td cd
  have k : (data x).m.pkru = 0 := kd.trans key
  obtain ⟨ts, cs⟩ := stack_cached (v := 0x204ff8) hd vd k (by decide) (by decide) true
  change (X86.xlate (data x).m 0x204ff8 true).1 = some 0x108ff8 at ts
  let t := (data x).set RSP 0x204ff8
  have ht : Ready pilot .a t.m := ready_withReg hd _
  obtain ⟨hs, vs, ks, rs, is', ms⟩ := effect (p := 0x108ff8) ht
    (by decide : 0x204ff8 < X86.KBASE) ts cs
  have eq : mark x = store t 0x204ff8 := by
    unfold mark push
    rw [show (data x).r RSP = 0x205000 from sp]
  rw [eq]
  refine ⟨hs, vs, ks.trans k, rs.trans rd, ?_, rfl, rfl, rfl, rfl, rfl, td, ts,
    hd, vd, k, ?_, ?_, ?_⟩
  · intro tag ne
    have same : X86.pcid t.m = X86.pcid x.m := congrArg (· % 4096) rd
    exact (is' tag (same ▸ ne)).trans (id tag ne)
  · have off : OffTables 0x107000 := fun _ => reach_not_table (xlate_reach h td)
    exact (ms _ off).trans ((md _ off).trans rfl)
  · exact (ms _ (fun _ => reach_not_table (xlate_reach hd ts))).trans rfl
  · intro a off nd ns
    have first := md a off
    have second := ms a off
    simp only [X86.upd, ite_eq_right nd, ite_eq_right ns] at first second
    exact second.trans first

end FormLang.Architecture.ServicePilotProbeMarkers
