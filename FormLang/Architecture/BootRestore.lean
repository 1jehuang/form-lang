import FormLang.Architecture.BootTSS

/-! SERVICE context return in the slot-addressed X86Trap model. The segment
reset prefix is pinned; successful segment loads and the supervisor privilege
are premises. The two normalized vector/error slots are skipped before IRETQ.
Only the saved user stack value needs conversion from byte to slot units. -/
namespace FormLang.Architecture.BootRestore
open Backend.X64 Backend.X64Trap BootInterrupt BootPair
open Sys.X86Trap (St cpl canonical term run_pops)

def executeCode (code : ByteArray) (s : St) : Option St := do
  guard (code.extract 0 10 == ⟨#[0x31,0xc0,0x8e,0xd8,0x8e,0xc0,0x8e,0xe0,0x8e,0xe8]⟩)
  let post ← runBytes 15 (code.extract 10 33).data.toList s
  guard (code.extract 33 37 == ⟨#[0x48,0x83,0xc4,0x10]⟩)
  runBytes 1 (code.extract 37 39).data.toList {post with rsp := post.rsp + 2}

def execute (b : ByteArray) (s : St) : Option St :=
  executeCode (b.extract 0x135c 0x1383) s

/-- All admitted images execute the same pops, two-slot skip and IRET. -/
theorem decoded {b : ByteArray} (cert : PairedImage.accept b = true) (s : St) :
    execute b s = (Sys.X86Trap.run (Sys.X86Trap.pops regs) s).bind
      (fun post => term .iretq {post with rsp := post.rsp+2}) := by
  have pops : runBytes 15 (bytes (restore bootRegs)) s =
      Sys.X86Trap.run (Sys.X86Trap.pops regs) s :=
    (bytes_execute (restore bootRegs) s).trans (run_restore bootRegs s)
  unfold execute executeCode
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

open Sys.X86Trap (run Ins step upd) in
private theorem transferAux (rs : List Nat) (s : St) (m : Nat → Nat) {u : St}
    (agree : ∀ k, k < rs.length ∨ (rs.length + 2 ≤ k ∧ k < rs.length + 7) →
      m (s.rsp+k) = s.mem (s.rsp+k))
    (done : (run (rs.map Ins.pop) s).bind
      (fun p => term .iretq {p with rsp := p.rsp+2}) = some u) :
    (run (rs.map Ins.pop) {s with mem := m}).bind
      (fun p => term .iretq {p with rsp := p.rsp+2}) = some {u with mem := m} := by
  induction rs generalizing s with
  | nil =>
    simp only [List.map_nil,run,Option.bind_some,term,cpl,Nat.add_assoc] at done ⊢
    rw [agree 2 (by decide),agree 3 (by decide),agree 4 (by decide),
      agree 5 (by decide),agree 6 (by decide)]
    split at done
    · next h => rw [ite_eq_left h]; cases done; rfl
    · contradiction
  | cons a rs ih =>
    simp only [List.map_cons,run,step,Option.bind_some] at done ⊢
    have head : m s.rsp = s.mem s.rsp := agree 0 (by simp)
    rw [head]
    refine ih {s with gpr := upd s.gpr a (s.mem s.rsp), rsp := s.rsp+1} ?_ done
    intro k hk
    simp only [Nat.add_assoc]
    exact agree (1+k) (by simp only [List.length_cons]; omega)

/-- Changing memory outside the consumed words changes only the returned memory. -/
theorem transfer {b : ByteArray} {i : Bool} {x y : XSt} {scratch u : St}
    (ok : PairedImage.accept b = true) (r : Retained i x y)
    (done : execute b (view x i scratch) = some u) :
    execute b (view y i scratch) = some {u with mem := (view y i scratch).mem} := by
  rw [decoded ok] at done ⊢
  exact transferAux regs.reverse (view x i scratch) (view y i scratch).mem (r.word scratch) done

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

private theorem disjoint (i j : Bool) (k : Nat) (hk : k < 22) :
    let a := frame j + 8*k
    (a < BootWrapped.stack i - 48 ∨ BootWrapped.stack i + 8 ≤ a) ∧
      a ≠ 8*slot i ∧ a ≠ 8*result ∧ a ≠ BootWrapped.stack i := by
  have bounds : frame j + 168 < BootWrapped.stack i - 48 ∨ BootWrapped.stack i + 8 ≤ frame j := by
    cases i <;> cases j <;> decide
  have jobs : frame j + 168 < 8*slot i ∨ 8*slot i < frame j := by
    cases i <;> cases j <;> decide
  have dest : 8*result < frame j := by cases j <;> decide
  dsimp only; omega

theorem reload_memory {z : XSt} {c : BootCallSite.Site} (hit : Dispatch.Low.Hit z.m c.reload false) :
    (BootCallSite.reload c z).m.mem = z.m.mem := by
  let a := (exec1 .ret z).set 0 c.reload
  have eq : a.m.reg 0 = c.reload := rfl
  have tr := Dispatch.Low.translate (m := a.m) (a := c.reload) (w := false) hit
  change (exec1 (.ld 0 0) a).m.mem = z.m.mem
  simp only [exec1,x86,X86.step,eq,tr]; rfl

/-- Every completed dispatcher execution preserves both context frames,
including CALL's stack write, wrapper saves, result store and the reload.
There is no premise that the native body preserves either frame. -/
theorem dispatch_retains {x z : XSt} {i keep : Bool} {n : Nat}
    (h : BootCallSite.Ready x i keep)
    (path : XSteps Dispatch.program 0 (BootCallSite.issue BootCallSite.service x) 24 z n)
    (j : Bool) : Retained j x (BootCallSite.reload BootCallSite.service z) := by
  obtain ⟨args,en,sv,_,mem,read⟩ := BootCallSite.prepare h
  have sp := (BootCallSite.issued h).2.1
  generalize BootCallSite.issue BootCallSite.service x = s at args en sv mem read sp path
  obtain ⟨v,run,stop,_,_,_,_,out,hits⟩ := Dispatch.Low.wrapped en _ sv
  obtain ⟨rfl,_⟩ := ret_det stop path run
  have cur : s.r 7 = slot i := args.1
  have dest : s.r 1 = result := args.2.2.2
  intro k hk
  obtain ⟨far,job,res,stack⟩ := disjoint i j k (by omega)
  have outside : Dispatch.Low.Outside s (frame j+8*k) := by unfold Dispatch.Low.Outside; rw [sp]; exact far
  rw [reload_memory (c := BootCallSite.service) (z := z) (hits _ _ read),out _ outside,
    Dispatch.Low.writes,cur,dest,mem]
  simp only [X86.upd,ite_eq_right res,ite_eq_right job,ite_eq_right stack]

private theorem timer_retains {x u : XSt} {i : Bool} (h : Incoming x i)
    (irq : x.m.mem (x.r RSP) = 32) (live : decision x i = true)
    {trace service : Hook} (ok : handler trace service x = some u) : Retained i (save x) u := by
  obtain ⟨cs,rsp,root⟩ := guards ok
  have saved := save_correct h
  have eq := (classify_saved saved trace).2.1
  unfold handler at ok
  generalize save x = y at ok saved eq rsp root ⊢
  let a := y.set 3 (y.m.mem current)
  have job : a.r 3 = token i := saved.active
  have vec : a.m.mem (a.r RSP+120) = 32 := by
    rw [show a.r RSP = frame i from saved.sp]; exact (saved.fields 0).trans irq
  have path : route a = .timer := ite_eq_left vec
  have sp : a.r RSP = a.r 3 + 0x3f50 := rsp
  have cr : a.m.cr3 = a.m.mem (a.r 3+8) := root
  unfold a at sp cr path
  simp only [cs,sp,cr,path,beq_self_eq_true,ite_true] at ok
  change some (finish service (classify a)) = some u at ok
  have choose : keep (a.m.mem (a.r RSP+120)) (a.m.mem (a.r 3+40))
      (continuation a.m.mem (a.r RSP)) = true := by
    simp only [path,ite_true] at eq
    exact eq.trans live
  have nz : (classify a).r 2 ≠ 0 := by
    simp only [classify,set_r,ite_true,choose]; rw [job]
    cases i <;> decide
  have same := Option.some.inj ok
  rw [finish,ite_eq_right nz] at same
  subst u
  intro k _
  have ne : frame i+8*k ≠ a.r 3+40 := by
    have lt : token i+40 < frame i := by cases i <;> decide
    rw [job]; omega
  simp only [classify,set_mem,charge,vec,ite_true,XSt.setM,X86.upd,ite_eq_right ne]
  rfl

/-- When the peer has retired and a timer keeps this job, neither service
hook runs. The real reload selects this job and no separate assumption of
frame retention is needed between save and the linked restore slice. -/
theorem timer_return {b : ByteArray} (cert : PairedImage.accept b = true)
    {x : XSt} {i : Bool} (h : Incoming x i) (irq : x.m.mem (x.r RSP) = 32)
    (live : decision x i = true) (alone : x.m.mem (8*slot (!i)) = 0)
    (alignedSP : x.m.mem (x.r RSP+40) % 8 = 0) (trace service : Hook) (s : St) :
    ∃ u z v, handler trace service x = some u ∧
      XSteps Dispatch.program 0 (BootCallSite.issue BootCallSite.service u) 24 z 21 ∧
      (BootCallSite.reload BootCallSite.service z).r 0 = token i ∧
      BootCallSite.nextPC BootCallSite.service z = BootCallSite.service.resumePC ∧
      execute b (view (BootCallSite.reload BootCallSite.service z) i s) = some v ∧
      (∀ r ∈ regs, v.gpr r = x.r r) ∧ v.rip = x.m.mem (x.r RSP+16) ∧
      v.cs = 0x23 ∧ v.rflags = x.m.mem (x.r RSP+32) ∧
      8*v.rsp = x.m.mem (x.r RSP+40) ∧ v.ss = x.m.mem (x.r RSP+48) ∧ cpl v = 3 := by
  have canon : canonical (x.m.mem (x.r RSP+16)) := by
    have l := live
    simp only [BootInterrupt.decision,keep,valid,Bool.and_eq_true,decide_eq_true_eq] at l
    exact .inl (Nat.lt_trans l.2.2 (by decide))
  obtain ⟨u,z,ok,path,_,reload,pc⟩ := BootInterrupt.dispatch cert h trace service
  obtain ⟨w,other,ready,_⟩ := to_call h trace service
  rw [ok] at other; cases other
  have pre := timer_retains h irq live ok
  have post := dispatch_retains ready path i
  have all : Retained i (save x) (BootCallSite.reload BootCallSite.service z) :=
    fun k hk => (post k hk).trans (pre k hk)
  obtain ⟨v,rest⟩ := delayed cert (save_correct h) all s canon h.cs alignedSP
  have nz : token i ≠ 0 := by cases i <;> decide
  simp only [alone,live,BootDispatch.pick,resume,ite_true,Dispatch.ticks,ite_eq_right nz] at path reload pc
  exact ⟨u,z,v,ok,path,reload,pc,rest⟩

end FormLang.Architecture.BootRestore
