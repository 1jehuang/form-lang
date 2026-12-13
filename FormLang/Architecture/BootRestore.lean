import FormLang.Architecture.BootTSS

/-! SERVICE context return in the slot-addressed X86Trap model. The segment
reset prefix is pinned; successful segment loads and the supervisor privilege
are premises. The two normalized vector/error slots are skipped before IRETQ.
Only the saved user stack value needs conversion from byte to slot units. -/
namespace FormLang.Architecture.BootRestore
open Backend.X64 Backend.X64Trap BootInterrupt BootPair
open Sys.X86Trap (St cpl canonical term run_pops)

def execute (b : ByteArray) (s : St) : Option St := do
  let code := b.extract 0x135c 0x1383
  guard (code.extract 0 10 == ⟨#[0x31,0xc0,0x8e,0xd8,0x8e,0xc0,0x8e,0xe0,0x8e,0xe8]⟩)
  let post ← runBytes 15 (code.extract 10 33).data.toList s
  guard (code.extract 33 37 == ⟨#[0x48,0x83,0xc4,0x10]⟩)
  runBytes 1 (code.extract 37 39).data.toList {post with rsp := post.rsp + 2}

private theorem decoded {b : ByteArray} (cert : PairedImage.accept b = true) (s : St) :
    execute b s = (Sys.X86Trap.run (Sys.X86Trap.pops regs) s).bind
      (fun post => term .iretq {post with rsp := post.rsp+2}) := by
  have pops : runBytes 15 (bytes (restore bootRegs)) s =
      Sys.X86Trap.run (Sys.X86Trap.pops regs) s :=
    (bytes_execute (restore bootRegs) s).trans (run_restore bootRegs s)
  unfold execute
  rw [PairedImage.restore_site cert]
  have popBytes : (PairedImage.restoreBytes.extract 10 33).data.toList =
      bytes (restore bootRegs) := by decide +kernel
  have retBytes : (PairedImage.restoreBytes.extract 37 39).data.toList = bytes [.iretq] := by decide +kernel
  have ret (t : St) : runBytes 1 (bytes [.iretq]) t = term .iretq t := by
    simpa [runOps,eval] using bytes_execute [.iretq] t
  simp only [popBytes,retBytes,pops,ret]
  rfl

/-- A return from any compatible frame, independent of the incoming scratch
registers, live token contents, vector number and error code. -/
theorem returns {b : ByteArray} (cert : PairedImage.accept b = true) (s : St)
    (priv : cpl s = 0) (g : Nat → Nat)
    (saved : ∀ j, j < regs.length → s.mem (s.rsp + regs.length - 1 - j) = g (regs.getD j 0))
    (ip : canonical (s.mem (s.rsp+17))) (cs : s.mem (s.rsp+18) = 0x23) :
    ∃ u, execute b s = some u ∧ (∀ r ∈ regs, u.gpr r = g r) ∧
      u.rip = s.mem (s.rsp+17) ∧ u.cs = 0x23 ∧ u.rflags = s.mem (s.rsp+19) ∧
      u.rsp = s.mem (s.rsp+20) ∧ u.ss = s.mem (s.rsp+21) ∧ cpl u = 3 ∧ u.mem = s.mem := by
  obtain ⟨r,pr,gr,_⟩ := run_pops regs g s [] saved
  rw [List.append_nil,Sys.X86Trap.run] at pr
  rw [decoded cert,pr]
  let z : St := {s with gpr := r, rsp := s.rsp+17}
  have ok : cpl z = 0 ∧ canonical (z.mem z.rsp) := ⟨priv,ip⟩
  change ∃ u, term .iretq z = some u ∧ _
  rw [term,ite_eq_left ok]
  refine ⟨_,rfl,gr,rfl,cs,rfl,rfl,rfl,?_,rfl⟩
  change s.mem (s.rsp+18) % 4 = 3
  rw [cs]

def view (y : XSt) (i : Bool) (s : St) : St :=
  let start := frame i / 8
  {s with
    rsp := start
    cs := Sys.X86Trap.KCS
    mem := fun a => if a = start + 20 then y.m.mem (8*a) / 8 else y.m.mem (8*a)}

private theorem aligned (i : Bool) : 8*(frame i / 8) = frame i := by cases i <;> decide

private theorem general {x y : XSt} {i : Bool} (h : Saved x y i) (s : St) :
    let v := view y i s
    ∀ j, j < regs.length → v.mem (v.rsp + regs.length - 1 - j) = x.r (regs.getD j 0) := by
  intro v j hj
  have bound : j < 15 := hj
  have len : regs.length = 15 := rfl
  have eq := aligned i
  have reg := h.pushed j hj
  simp only [List.getD,List.getElem?_eq_getElem hj,Option.getD_some]
  unfold v view
  simp only [len,ite_eq_right (show frame i / 8 + 15 - 1 - j ≠ frame i / 8 + 20 by omega)]
  rw [show 8*(frame i / 8 + 15 - 1 - j) = frame i + 120 - 8*(j+1) by omega]
  exact reg

private theorem fields {x y : XSt} {i : Bool} (h : Saved x y i) (s : St) (j : Nat) :
    let v := view y i s
    v.mem (v.rsp+15+j) = if j = 5 then x.m.mem (x.r RSP + 8*j) / 8
      else x.m.mem (x.r RSP + 8*j) := by
  have eq := aligned i
  simp only [view,show frame i / 8 + 15 + j = frame i / 8 + 20 ↔ j = 5 by omega,
    show 8*(frame i / 8 + 15 + j) = frame i + 120 + 8*j by omega,h.fields]

/-- Only fifteen register words and five IRET words are read by the return
path. The vector/error words and every unrelated address may change. -/
def Retained (i : Bool) (y z : XSt) : Prop :=
  ∀ k, k < 15 ∨ (17 ≤ k ∧ k < 22) → z.m.mem (frame i+8*k) = y.m.mem (frame i+8*k)

private theorem Retained.word {i y z} (h : Retained i y z) (s : St) (k : Nat)
    (hk : k < 15 ∨ (17 ≤ k ∧ k < 22)) :
    (view z i s).mem ((view z i s).rsp+k) = (view y i s).mem ((view y i s).rsp+k) := by
  simp only [view,Nat.mul_add,aligned i,h k hk]

/-- Return after interference, with no constraint on the current CPU registers
or on memory outside the twenty restored slots. -/
theorem delayed {b : ByteArray} (cert : PairedImage.accept b = true)
    {x y z : XSt} {i : Bool} (h : Saved x y i) (retain : Retained i y z) (s : St)
    (ip : canonical (x.m.mem (x.r RSP+16))) (cs : x.m.mem (x.r RSP+24) = 0x23)
    (sp : x.m.mem (x.r RSP+40) % 8 = 0) :
    ∃ u, execute b (view z i s) = some u ∧ (∀ r ∈ regs, u.gpr r = x.r r) ∧
      u.rip = x.m.mem (x.r RSP+16) ∧ u.cs = 0x23 ∧ u.rflags = x.m.mem (x.r RSP+32) ∧
      8*u.rsp = x.m.mem (x.r RSP+40) ∧ u.ss = x.m.mem (x.r RSP+48) ∧ cpl u = 3 := by
  have saved (j) (hj : j < regs.length) :
      (view z i s).mem ((view z i s).rsp + regs.length - 1 - j) = x.r (regs.getD j 0) := by
    have len : regs.length = 15 := rfl
    have eq (a : Nat) : a + regs.length - 1 - j = a + (14-j) := by omega
    have g := general h s j hj
    rw [eq] at g ⊢
    exact (retain.word s (14-j) (by omega)).trans g
  have f (j : Nat) (hj : 2 ≤ j ∧ j ≤ 6) :=
    (retain.word s (15+j) (by omega)).trans (by rw [← Nat.add_assoc]; exact fields h s j :
      (view y i s).mem ((view y i s).rsp+(15+j)) = if j = 5 then x.m.mem (x.r RSP + 8*j) / 8
        else x.m.mem (x.r RSP + 8*j))
  have rip : (view z i s).mem ((view z i s).rsp+17) = x.m.mem (x.r RSP+16) := f 2 (by decide)
  have code : (view z i s).mem ((view z i s).rsp+18) = 0x23 := (f 3 (by decide)).trans cs
  obtain ⟨u,run,g,p,c,flags,stack,ss,priv,_⟩ := returns cert (view z i s)
    (by change Sys.X86Trap.KCS % 4 = 0; decide) x.r saved (rip.symm ▸ ip) code
  have savedSp : u.rsp = x.m.mem (x.r RSP+40) / 8 := stack.trans (f 5 (by decide))
  exact ⟨u,run,g,p.trans rip,c,flags.trans (f 4 (by decide)),by omega,ss.trans (f 6 (by decide)),priv⟩

private theorem user_fields (s : XSt) (u : St) (g : BootGate.Gate) (gf : Nat → Nat) :
    let x := install s false (BootGate.trap g u gf)
    (∀ r ∈ regs, x.r r = u.gpr r) ∧ x.m.mem (x.r RSP+16) = u.rip ∧
    x.m.mem (x.r RSP+32) = u.rflags ∧ x.m.mem (x.r RSP+40) = 8*u.rsp ∧
    x.m.mem (x.r RSP+48) = u.ss := by
  intro x
  constructor
  · intro r hr
    have ne : r ≠ RSP := (by decide : ∀ j ∈ regs, j ≠ RSP) r hr
    exact ite_eq_right ne
  · have off : frame false = 0x10cf50 := by decide
    simp [x,install,BootGate.trap,XSt.r,X86.upd,current,off]

private theorem roundtrip_from {b : ByteArray} (cert : PairedImage.accept b = true)
    (s : XSt) (u : St) (g : BootGate.Gate) (gf : Nat → Nat)
    (cs : u.cs = 0x23) (ip : canonical u.rip)
    (h : Incoming (install s false (BootGate.trap g u gf)) false) :
    let x := install s false (BootGate.trap g u gf)
    ∀ z, Retained false (save x) z → ∀ scratch,
    ∃ v, execute b (view z false scratch) = some v ∧ (∀ r ∈ regs, v.gpr r = u.gpr r) ∧
      v.rip = u.rip ∧ v.cs = u.cs ∧ v.rflags = u.rflags ∧ v.rsp = u.rsp ∧ v.ss = u.ss ∧ cpl v = 3 := by
  intro x z hold scratch
  have state := user_fields s u g gf
  obtain ⟨rg,ri,fl,stack,seg⟩ := state
  have en : Incoming x false := h
  obtain ⟨v,done,gr,p,c,f,t,q,priv⟩ := delayed cert (save_correct en) hold scratch
    (by rw [ri]; exact ip) en.cs (by rw [stack]; simp)
  exact ⟨v,done,fun r hr => (gr r hr).trans (rg r hr),p.trans ri,c.trans cs.symm,
    f.trans fl,by rw [stack] at t; omega,q.trans seg,priv⟩

/-- First admitted user delivery, fifteen native pushes and delayed linked
return. Stack selection comes from the paired TSS setup. This is conditional
on actually resuming the job and preserving the twenty consumed words. -/
theorem roundtrip {b : ByteArray} (cert : PairedImage.accept b = true) (u : St)
    (g : BootGate.Gate) (gf : Nat → Nat) (cs : u.cs = 0x23) (ip : canonical u.rip) :
    let s := BootImageEntry.prepare b
    ∃ r x, BootTSS.launch b = some r ∧
      BootIDT.invoke b (BootGate.vector g) (BootIDT.userInt g) s false (BootTSS.setStack r u) gf = some x ∧
      ∀ z, Retained false (save x) z → ∀ scratch,
      ∃ v, execute b (view z false scratch) = some v ∧ (∀ j ∈ regs, v.gpr j = u.gpr j) ∧
        v.rip = u.rip ∧ v.cs = u.cs ∧ v.rflags = u.rflags ∧ v.rsp = u.rsp ∧ v.ss = u.ss ∧ cpl v = 3 := by
  dsimp only
  obtain ⟨_,tr,pages⟩ := BootImageEntry.admitted cert
  obtain ⟨root,peer,read⟩ := BootImageEntry.metadata cert
  generalize BootImageEntry.prepare b = s at tr pages root peer read ⊢
  have ctx : Context s false := ⟨pages false,tr.slots,fun w => by cases w; exact read; exact tr.dest⟩
  have en := (BootInterrupt.installed ctx root peer (BootGate.trap g u gf)).1
  refine ⟨_,_,BootTSS.launched cert,?_,roundtrip_from cert s u g gf cs ip en⟩
  rw [BootIDT.delivers cert]
  exact BootGate.run_correct (u := BootTSS.setStack (BootTSS.planned b false) u) cert cs (BootTSS.stack cert (BootTSS.selected cert false) u).1 s g gf

end FormLang.Architecture.BootRestore
