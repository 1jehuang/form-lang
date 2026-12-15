import FormLang.Architecture.ServicePilotRetirement

/-! State retained by the live pilot reset. The reset RET is deterministic,
so its frame and the successful cleanup belong to the execution in `Returned`.
Priming can change the TLB and hardware A/D bits. The actual reset stores
and POPs can fill the PSC, whose soundness is maintained at each access. -/
namespace FormLang.Architecture.ServicePilotResetRetention
open Backend.X64 Backend.X64.Scrub BootCacheLive
open Dispatch.Low (Hit Stable)
open BootPair (token)
open ServicePilotReset (suspended Ready enter)
open ServicePilotResetHits (fills pages prime)
open ServicePilotReturn (order prepared leave cleanup finish)
open X86 (pcid GTAG vpn uBit)

structure Retained (b : ByteArray) (x out : XSt) : Prop where
  tables : Tables b out.m.mem
  root : out.m.mem (token false+8) = x.m.mem (token false+8)
  peer : out.m.mem (token false+16) = x.m.mem (token false+16)
  idle : out.m.mem 0x113000 = x.m.mem 0x113000
  vector : out.m.mem 0x117000 = x.m.mem 0x117000
  counter : out.m.mem 0x117018 =
    if x.m.mem 0x117000 = 129 then (x.m.mem 0x117018 + 1) % W64 else x.m.mem 0x117018
  cr3 : out.m.cr3 = x.m.cr3
  cpl : out.m.cpl = x.m.cpl
  pkru : out.m.pkru = x.m.pkru
  tlb : out.m.tlb = (prime x).m.tlb
  changes : ∀ q v, out.m.tlb q v = x.m.tlb q v ∨
    q = pcid x.m ∧ ∃ e, out.m.tlb q v = some e ∧ uBit e = false
  psc : PscSound out.m

variable {b : ByteArray} {x y out : XSt}

theorem Retained.inactive (r : Retained b x out) (q : Nat) (ne : q ≠ pcid x.m) (v : Nat) :
    out.m.tlb q v = x.m.tlb q v :=
  (r.changes q v).resolve_right (fun h => ne h.1)

theorem Retained.globals (r : Retained b x out) (v : Nat) :
    out.m.tlb GTAG v = x.m.tlb GTAG v :=
  r.inactive GTAG (Ne.symm (Nat.ne_of_lt (Nat.mod_lt x.m.cr3 (by decide : 0 < 4096)))) v

theorem Retained.safe (r : Retained b x out) (h : BootCache.Safe .a x.m) :
    BootCache.Safe .a out.m := by
  constructor
  · intro v e hit
    rw [r.globals] at hit
    exact h.globals _ _ hit
  · intro v e hit user
    rw [show pcid out.m = pcid x.m by rw [pcid,pcid,r.cr3]] at hit
    rcases r.changes (pcid x.m) v with eq | ⟨_,f,hf,sup⟩
    · rw [eq] at hit; exact h.localFrame _ _ hit user
    · rw [Option.some.inj (hit.symm.trans hf),sup] at user; contradiction

open ServicePilotFetchResidue (fillAD fillAD_live)

/-- The low leaf is non-global even with a warm PSC. Thus each miss replaces
at most one active-PCID slot, and never installs a user-accessible entry. -/
private theorem fills_local (live : Live b .a x.m) (psc : PscSound x.m) (cpl : x.m.cpl = 0)
    (ps : List Nat) (low : ∀ p ∈ ps, p*4096 < 2^21) (q v : Nat) :
    (fills x ps).m.tlb q v = x.m.tlb q v ∨
      q = pcid x.m ∧ ∃ e, (fills x ps).m.tlb q v = some e ∧ uBit e = false := by
  induction ps generalizing x with
  | nil => exact .inl rfl
  | cons p ps ih =>
    let z := {x with m := fillAD x.m (p*4096) true}
    rcases ih (x := z) (fillAD_live live _ _) (ServicePilotDeliveredAD.fillAD_psc psc _ _)
      cpl (fun a ha => low a (List.mem_cons_of_mem _ ha)) with eq | changed
    · have lo := low p (List.mem_cons_self ..)
      let cold := {x.m with psc := fun _ _ _ => none}
      have lc : Live b .a cold := ⟨live.certified,live.tables,live.activeRoot⟩
      obtain ⟨a,walk⟩ := ServicePilotSupContext.low_walk lc (fun _ _ => rfl) lo
      have leaf : (X86.walkFrom x.m (p*4096)).1 = some (ServicePilotSupContext.lowLeaf (p*4096) a) := by
        rw [ServicePilotResetHits.walkFrom_leaf psc]; exact walk
      have tlb : z.m.tlb = _ := ServicePilotSupContext.fill_tlb leaf (by omega)
      change (fills z ps).m.tlb q v = _ ∨ q = _ ∧ ∃ e, (fills z ps).m.tlb q v = some e ∧ _
      simp only [eq,tlb]
      split
      · next hit => exact .inr ⟨hit.1,_,rfl,(ServicePilotSupContext.enc_low _ a lo).2.1⟩
      · exact .inl rfl
    · exact .inr changed

private theorem fills_control (x : XSt) (ps : List Nat) :
    (fills x ps).m.cr3 = x.m.cr3 ∧ (fills x ps).m.pkru = x.m.pkru := by
  induction ps generalizing x with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih => exact ih {x with m := fillAD x.m (p*4096) true}

/-! Every native memory access, even a TLB hit, may fill the PSC. Track the
checked tables at intermediate stores, not just at the final RET. -/
open ServicePilotDeliveredAD (OffTables)
open ServicePilotDenied (TableByte)
open Dispatch.Low (put touch)

private structure Sound (b : ByteArray) (x : XSt) : Prop where
  live : Live b .a x.m
  psc : PscSound x.m

private theorem Sound.change (h : Sound b x)
    (ag : ∀ t a, TableByte t a → y.m.mem a = x.m.mem a)
    (root : y.m.cr3 = x.m.cr3) (cache : y.m.psc = x.m.psc) : Sound b y := by
  have tables := ServicePilotFetchResidue.tables_agree h.live.tables ag
  have active : X86.root y.m = X86.root x.m := by rw [X86.root,X86.root,root]
  exact ⟨⟨h.live.certified,tables,active.trans h.live.activeRoot⟩,
    BootCacheData.pscSound_tables h.live h.psc tables root cache⟩

private theorem Sound.set (h : Sound b x) (r v : Nat) : Sound b (x.set r v) :=
  ⟨⟨h.live.certified,h.live.tables,h.live.activeRoot⟩,h.psc⟩

private theorem Sound.write (h : Sound b x) {a : Nat} (off : OffTables a) (v : Nat) :
    Sound b (put (touch x a) a v) := by
  have f : Sound b (touch x a) :=
    ⟨⟨h.live.certified,h.live.tables,h.live.activeRoot⟩,pscSound_fill h.psc a⟩
  refine f.change ?_ rfl rfl
  intro t p hp
  exact ite_eq_right (show p ≠ a by rintro rfl; exact off t hp)

private theorem Sound.push (h : Sound b x) (r : Nat) (hit : Hit x.m (x.r RSP-8) true)
    (off : OffTables (x.r RSP-8)) : Sound b (exec1 (.push r) x) := by
  let t := x.set RSP (x.r RSP-8)
  have addr : t.m.reg RSP = x.r RSP-8 := by change t.r RSP = _; simp [t]
  have tr := Dispatch.Low.translate (m := t.m) (a := x.r RSP-8) (w := true) hit
  change Sound b (x86 (.st RSP r) t)
  simp only [x86,X86.step,addr,tr]
  exact (h.set RSP _).write off (t.r r)

private theorem Sound.pushes (h : Sound b x) (rs : List Nat) (noSp : ∀ r ∈ rs, r ≠ RSP)
    (hits : ∀ k, k < rs.length → Hit x.m (x.r RSP-8*(k+1)) true ∧ OffTables (x.r RSP-8*(k+1))) :
    Sound b (execL (rs.map .push) x) := by
  induction rs generalizing x with
  | nil => exact h
  | cons r rs ih =>
    obtain ⟨hit,off⟩ := hits 0 (by simp)
    obtain ⟨sp,_,_,st⟩ := Dispatch.Low.pushSlot (t := x) (noSp r (by simp)) hit
    refine ih (h.push r hit off) (fun q hq => noSp q (by simp [hq])) ?_
    intro k hk
    rw [sp,show x.r RSP-8-8*(k+1) = x.r RSP-8*(k+1+1) by omega]
    obtain ⟨hit',off'⟩ := hits (k+1) (by simpa)
    exact ⟨st.hit hit',off'⟩

private theorem Sound.pops (h : Sound b x) (rs : List Nat) : Sound b (execL (rs.map .pop) x) := by
  induction rs generalizing x with
  | nil => exact h
  | cons r rs ih =>
    have load : Sound b (x86 (.ld r RSP) x) :=
      ⟨live_load h.live r RSP,pscSound_load h.psc r RSP⟩
    exact ih (load.set RSP (x.r RSP+8))

private theorem Sound.call (h : Sound b x) (r : Ready x) : Sound b (enter x) := by
  let t := (ServicePilotReset.args x).set 0 0x1005a4
  have init : Sound b t := ⟨⟨h.live.certified,h.live.tables,h.live.activeRoot⟩,h.psc⟩
  have sp : t.r RSP-8 = suspended x-16 := by change suspended x-8-8 = _; omega
  have hit : Hit t.m (t.r RSP-8) true := by rw [sp]; exact r.slots _ (by omega) (by omega) _
  have off : OffTables (t.r RSP-8) := by
    have := r.room
    rw [sp]; intro u; cases u <;> simp only [TableByte,Sys.KBootPages.root] <;> omega
  exact (init.push 0 hit off).set 0 ((ServicePilotReset.args x).r 0)

/-- Consume a deterministic prefix of the supplied run. It cannot end early
at the final RET because the backend has no step from RET. -/
private theorem after {p q : Int} {z : XSt} {n m : Nat}
    (run : XSteps reset p x 28 y n) (part : XSteps reset p x q z m) :
    XSteps reset q z 28 y (n-m) := by
  induction part generalizing n with
  | refl => exact run
  | step f nx _ ih =>
    cases run with
    | refl => rw [show fetchX reset 28 = some .ret from rfl] at f; cases f; cases nx
    | step f' nx' tail =>
      rw [f] at f'; cases f'; rw [nx] at nx'; cases nx'
      rw [Nat.add_sub_add_right]; exact ih tail

private def iter : List XInstr := [.leaS 14 15 3,.st 14 10,.lea 3 3 0,
  .movR 14 11,.zero 13,.subR 14 0,.cmovb 14 13,.movR 11 14]

private theorem tick {n : Nat} (h : Sound b x) (gp : x.r 15 = 0) (one : x.r 0 = 1)
    (left : x.r 11 = n+1) (hn : n < W) (hit : Hit x.m (8*x.r 3) true)
    (off : OffTables (8*x.r 3)) :
    let u := execL iter x
    Sound b u ∧ Stable x u ∧ u.r 15 = 0 ∧ u.r 0 = 1 ∧ u.r 3 = x.r 3+1 ∧ u.r 11 = n := by
  have wrote := (h.set 14 (8*x.r 3)).write off ((x.set 14 (8*x.r 3)).r 10)
  simp only [iter,execL,List.foldl_cons,List.foldl_nil,
    show exec1 (.leaS 14 15 3) x = x.set 14 (8*x.r 3) by simp [exec1,gp],
    Dispatch.Low.store x 10 _ hit]
  unfold XSt.r at gp one left
  simp [exec1,x86_add,put,touch,XSt.set,XSt.r,X86.upd,one,left,wr_nat hn]
  exact ⟨⟨⟨wrote.live.certified,wrote.live.tables,wrote.live.activeRoot⟩,wrote.psc⟩,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,gp⟩

/-- At the loop head only the remaining stores need hits and separation.
Every store uses the live tables left by the preceding instruction. -/
private theorem loop {n k : Nat} (h : Sound b x) (run : XSteps reset 11 x 28 y k)
    (gp : x.r 15 = 0) (one : x.r 0 = 1) (left : x.r 11 = n) (hn : n < W)
    (stores : ∀ i, i < n → Hit x.m (8*(x.r 3+i)) true ∧ OffTables (8*(x.r 3+i))) :
    Sound b y := by
  induction n generalizing x k with
  | zero =>
    let t := exec1 (.test 11) x
    have a : XSteps reset 11 x 22 t 2 := by
      refine .step (i := .test 11) rfl (pc' := 12) rfl
        (.step (i := .jz 10) rfl (pc' := 22) ?_ .refl)
      simp [next,exec1,left]
    have exit : XSteps reset 22 t 28 (execL epi t) 6 :=
      run_seq reset [.ret] epi (pro 0 ++ body) t rfl (by decide)
    obtain ⟨rfl,_⟩ := ret_det rfl run (a.trans exit)
    exact (show Sound b t from ⟨h.live,h.psc⟩).pops saved.reverse
  | succ n ih =>
    let t := exec1 (.test 11) x
    have a : XSteps reset 11 x 13 t 2 := by
      refine .step (i := .test 11) rfl (pc' := 12) rfl
        (.step (i := .jz 10) rfl (pc' := 13) ?_ .refl)
      simp [next,exec1,left]
    have bodyRun : XSteps reset 13 t 21 (execL iter t) 8 :=
      run_seq reset (reset.drop 21) iter (reset.take 13) t rfl (by decide)
    have back : XSteps reset 21 (execL iter t) 11 (execL iter t) 1 :=
      .one (i := .jmp (-10)) rfl rfl
    obtain ⟨hit,off⟩ := stores 0 (by omega)
    obtain ⟨nextSound,st,gp',one',ptr,left'⟩ := tick (x := t) (b := b) (n := n)
      ⟨h.live,h.psc⟩ gp one left (by omega) hit off
    refine ih nextSound (after run ((a.trans bodyRun).trans back)) gp' one' left' (by omega) ?_
    intro i hi
    rw [ptr,Nat.add_assoc,Nat.add_comm 1 i]
    obtain ⟨hit',off'⟩ := stores (i+1) (by omega)
    exact ⟨st.hit hit',off'⟩

private def initRegs : List XInstr := [.movI 15 0,.movI 0 1,.movI 10 0,.lea 11 6 10,.lea 3 7 10]

private theorem setup (h : Sound b x) :
    let t := execL initRegs x
    Sound b t ∧ Stable x t ∧ t.r 15 = 0 ∧ t.r 0 = 1 ∧ t.r 11 = x.r 6 ∧ t.r 3 = x.r 7 :=
  ⟨⟨⟨h.live.certified,h.live.tables,h.live.activeRoot⟩,h.psc⟩,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

private theorem reset_sound {top : Nat} (h : Sound b x) (c : Low.StackCall top .a x)
    (room : 0x117020+48 ≤ top) (run : XSteps reset 0 x 28 y 11283) : Sound b y := by
  let u := execL (saved.map .push) x
  have slots (k : Nat) (hk : k < saved.length) :
      Hit x.m (x.r RSP-8*(k+1)) true ∧ OffTables (x.r RSP-8*(k+1)) := by
    change k < 6 at hk
    rw [c.sp]
    refine ⟨c.slots _ (by omega) (by omega) _,?_⟩
    intro t; cases t <;> simp only [TableByte,Sys.KBootPages.root] <;> omega
  have push : Sound b u := h.pushes saved (by decide) slots
  obtain ⟨regs,_,_,st⟩ := Dispatch.Low.pushes saved x (by decide)
    (by change 48 ≤ _; rw [c.sp]; omega) (fun k hk => (slots k hk).1)
  let t := execL initRegs u
  obtain ⟨start,st',gp,one,count,ptr⟩ := setup push
  have a : XSteps reset 0 x 6 u 6 :=
    run_seq reset (reset.drop 6) (saved.map .push) [] x rfl (by decide)
  have init : XSteps reset 6 u 11 t 5 :=
    run_seq reset (reset.drop 11) initRegs (reset.take 6) u rfl (by decide)
  rw [regs 6,ite_eq_right (by decide : 6 ≠ RSP),c.count] at count
  rw [regs 7,ite_eq_right (by decide : 7 ≠ RSP),c.arg] at ptr
  refine loop start (after run (a.trans init)) gp one count (by decide) ?_
  intro i hi
  rw [ptr]
  refine ⟨(st.trans st').hit (c.data i hi),?_⟩
  intro j; cases j <;> simp only [TableByte,Low.first,Sys.KBootPages.root] <;> omega

/-- Before the projected cleanup, the words between the arena and the start
of the supervisor stack survive the CALL and all the reset stores. -/
private theorem reset_frame (ok : ServicePilotReset.check b) (h : Ready x) (s : Sound b x)
    (run : XSteps reset 0 (enter x) 28 y 11283) :
    y.r RSP = suspended x-16 ∧ Stable x y ∧ Sound b y ∧
      ∀ a, 0x109000 ≤ a → a < 0x117020 → y.m.mem a = x.m.mem a := by
  obtain ⟨_,_,run',ret,sp,_,_,_,_,_,r⟩ := ServicePilotReset.execute ok h
  obtain ⟨rfl,_⟩ := ret_det ret run run'
  obtain ⟨c,mem,_,_,st,_⟩ := ServicePilotReset.enter_stack h
  have room := h.room
  refine ⟨sp,st.trans r.stable,reset_sound (s.call h) c (by omega) run,?_⟩
  intro a lo hi
  have base : Low.first .a = 0x107000/8 := rfl
  rw [r.frame a (.inl (by omega)) (by intro i hi; omega),mem,X86.upd,ite_eq_right (by omega)]

private theorem Sound.prepare (h : Sound b x) : Sound b (prepared x) := by
  refine h.change ?_ rfl rfl
  intro t a ha
  have sep : a < 0x107000 ∨ 0x10d000 ≤ a ∧ a < 0x111000 := by
    cases t <;> simp only [TableByte,Sys.KBootPages.root] at ha <;> omega
  change cleanup x.m.mem a = _
  rw [cleanup,ite_eq_right (by omega),ite_eq_right (by omega)]

private theorem leave_frame {u : XSt} (mem : u.m.mem = (prepared y).m.mem)
    (s : Stable (prepared y) u) (h : Sound b u) :
    (leave u).2.m.mem = cleanup y.m.mem ∧ Stable y (leave u).2 ∧ Sound b (leave u).2 :=
  ⟨mem,⟨s.tlb,s.cr3,s.cpl,s.smap,s.ac,s.pkru⟩,h.set RSP (u.r RSP+8)⟩

private theorem finished (h : Ready x) (hits : ∀ k, k < 6 → Hit x.m (suspended x+8*k) false)
    (sp : y.r RSP = suspended x-16) (st : Stable x y) (good : Sound b y) {target : Nat}
    (done : finish b y = some (target,out)) :
    out.m.mem = cleanup y.m.mem ∧ Stable x out ∧ Sound b out := by
  have room := h.room
  have ptr : (prepared y).r RSP = suspended x := by change y.r RSP+16 = _; omega
  have pop (k : Nat) (hk : k < order.length) :
      Hit (prepared y).m ((prepared y).r RSP+8*k) false := by
    rw [ptr]; exact st.hit (hits k hk)
  obtain ⟨_,_,_,mem,s⟩ := Dispatch.Low.pops order (prepared y) (by decide) (by decide) pop
  have eq : (leave (execL (order.map .pop) (prepared y))).2 = out := by
    unfold finish at done
    split at done
    · exact congrArg Prod.snd (Option.some.inj done)
    · cases done
  have f := leave_frame (y := y) mem s (good.prepare.pops order)
  rw [eq] at f
  exact ⟨f.1,st.trans f.2.1,f.2.2⟩

/-- The surviving control words refer to the unprimed callee state. The
conditional increment is the actual word-width operation, including wrap. -/
theorem retained_reset {b : ByteArray} {x w out : XSt} {target : Nat}
    (ok : ServicePilotRetirement.Checks b) (live : Live b .a x.m) (psc : PscSound x.m)
    (cpl : x.m.cpl = 0) (sp : x.r RSP = 0x10cf48) (room : 0x117020+64 ≤ suspended x)
    (limit : suspended x + 56 ≤ 0x11b020) (align : suspended x % 16 = 8)
    (run : XSteps reset 0 (enter (prime x)) 28 w 11283)
    (done : finish b w = some (target,out)) : Retained b x out := by
  have p := ServicePilotResetHits.preserved live psc
  obtain ⟨h,hits⟩ := ServicePilotResetHits.ready live psc cpl sp room limit align
  obtain ⟨ptr,st,good,frame⟩ := reset_frame ok.reset h ⟨p.live,p.psc⟩ run
  obtain ⟨mem,s,result⟩ := finished h hits ptr st good done
  obtain ⟨cr3,pkru⟩ := fills_control x (pages x)
  have field (a : Nat) (lo : 0x109000 < a) (hi : a < 0x10cf50) : out.m.mem a = x.m.mem a := by
    rw [mem,cleanup,ite_eq_right (by omega),ite_eq_right (by omega),
      frame a (by omega) (by omega),p.data a (by omega) (by omega)]
  have header (a : Nat) (lo : 0x117000 ≤ a) (hi : a < 0x117020) : w.m.mem a = x.m.mem a :=
    (frame a (by omega) hi).trans (p.stack a lo)
  refine ⟨result.live.tables,field _ (by decide) (by decide),field _ (by decide) (by decide),?_,?_,?_,
    s.cr3.trans cr3,s.cpl.trans p.cpl,s.pkru.trans pkru,s.tlb,?_,result.psc⟩
  · have off : OffTables 0x113000 := by
      intro t; cases t <;> simp only [TableByte,Sys.KBootPages.root] <;> omega
    rw [mem,cleanup,ite_eq_right (by omega),ite_eq_right (by omega),
      frame _ (by decide) (by decide),p.off _ off]
  · simp [mem,cleanup,header 0x117000 (by decide) (by decide)]
  · simp [mem,cleanup,header 0x117000 (by decide) (by decide),header 0x117018 (by decide) (by decide)]
  · rw [s.tlb]
    apply fills_local live psc cpl (pages x)
    intro a ha
    simp only [pages,List.mem_eraseDups,List.mem_cons,List.not_mem_nil,or_false,vpn] at ha
    omega

/-- Specialize the reset frame to the execution witnessed by a service return. -/
theorem retained {b : ByteArray} {x : XSt} {q : Sys.KService.Request} {src z out : XSt}
    (ok : ServicePilotRetirement.Checks b) (live : Live b .a x.m) (psc : PscSound x.m)
    (cpl : x.m.cpl = 0) (sp : x.r RSP = 0x10cf48) (room : 0x117020+64 ≤ suspended x)
    (limit : suspended x + 56 ≤ 0x11b020) (align : suspended x % 16 = 8)
    (r : ServicePilotRetirement.Returned b q src x z out) : Retained b x out := by
  obtain ⟨w,run,_,done⟩ := r.reset
  exact retained_reset ok live psc cpl sp room limit align run done

#print axioms retained_reset
#print axioms Retained.idle
#print axioms retained
#print axioms Retained.safe

end FormLang.Architecture.ServicePilotResetRetention
