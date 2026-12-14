import FormLang.Architecture.ServicePilotEnterDepth
import FormLang.Architecture.ServicePilotReturn

/-! Store targets of the register-pointer stores on the pilot's IF=0 path.
`ServicePilotEnterDepth` left trusted that stores through register pointers
miss `0x117010..0x117018` (the saved supervisor RSP) and the supervisor-stack
slots holding enter_guest's 48-byte save and the CALL return addresses.

Named regions (byte ranges `[lo, hi)`):
* `savedSP` 0x117010..0x117018, `superStack` 0x117020..0x11b020 (the
  suspended stack, `ServicePilotReset.Ready.room/limit` place the save
  `[s, s+48)` and the CALL enter_guest word `[s+48, s+56)` inside it);
* `arenaA` 0x107000..0x109000 and `frameA` 0x10cf50..0x10d000 (job A);
* `mailbox base` `[base, base+608)` and `staging base` `[base+608, base+2656)`
  for the controller object at `base` (`ServicePilotFrame.DeviceAt`, the pinned
  immediate is 0x11bba0, `mailbox_device`).

Store sites, by address (each instruction encoding pinned below):

| site | instruction | target | region | proof |
|---|---|---|---|---|
| 0x100456 | REP MOVSQ, RDI=0x107000, RCX≤256 | `[0x107000, +8*count)` | arenaA | `enter_targets`, `ServicePilotEnter.staged_restore` |
| 0x100465 | REP STOSQ, RDI=0x10cf50, RCX=22 | `[0x10cf50, 0x10d000)` | frameA | same |
| 0x10046d..0x1004d9 | MOV [RDI+d], RDI=0x10cf50, d∈{0x48..0xa8} | 8 bytes each | frameA | same |
| 0x1006fd (form_reset `MOV [R14],R10`), from end_service | words `8*(0x107000/8+i)`, i<1024 | arenaA | `ServicePilotReset.execute`, `reset_any` |
| 0x1006fd, from `.controller` 0x11d359 | words `base+608+8i`, i<256 | staging | `controller_reset` |
| 0x1005c3 | REP STOSQ, RDI=0x10cf50, RCX=22 (end_service) | `[0x10cf50, 0x10d000)` | frameA | `endService_targets` (`ServicePilotReturn.cleanup`) |
| 0x11d20b, 0x11d211 | MOV [RDI], MOV [RDI+8+8t] | mailbox | `ctrl_mailbox` |
| 0x11d2f1, 0x11d2f5, 0x11d4a8 | MOV [RAX+0x18/0x20], RAX=base+16t | mailbox | `ctrl_mailbox` |
| 0x11d305 | MOV [R8+0x260+8i], i<256 | staging | `ctrl_staging` |
| 0x11d429, 0x11d440, 0x11d447 | slot tag clear and byte-pair clear loop | `[base+0x40+0x10f t, base+0x14f+0x10f t)` | mailbox | `ctrl_mailbox` |
| 0x11d45e, 0x11d463, 0x11d471, 0x11d468 | slot `lo`, data, tag word, `turn` | mailbox | `ctrl_mailbox` |
| 0x11d160, 0x11d180, 0x11d187 | release: same slot clear, RDI=0x11bba0 | mailbox | `ctrl_mailbox` |
| 0x11d1fc..0x11d33d, 0x11d352 | MOV [RSP+d], d+w ≤ 72 | service locals `[R, R+72)`, `R = s+56` | superStack, above the save and CALL slots, below the CALL service word | `locals_apart` |

The restore slice 0x100337..0x100383 (`PairedImage.resumeSetup/restoreBytes`)
has no register-pointer store (two absolute TSS stores, POPs, IRETQ).

Proved: every listed range lies in its region and misses `savedSP`; every
non-RSP range lies outside `superStack`; the RSP ranges miss the save, the
CALL enter_guest word, the form_reset CALL word and the CALL service word.
form_reset is proved semantically for any base and count (`reset_any`).

Remaining assumptions (named, not proved): register values at the controller
sites (`base` = RDI of `service` = 0x11bba0 via the pinned immediates,
reloaded from `[R+8]`, `t ∈ {0,1}` from the `turn ≤ 1` check at 0x11d1a4,
loop indices from objdump-level reading of the loop bounds), i.e. there is
no x86 semantics for the compiled C; enter_guest/end_service stores use the
`ServicePilotFrame.build`/`ServicePilotReturn.cleanup` projections; handler
stub pushes and guest/DMA writes are out of scope (guest side:
`ServicePilotRestore.protected_region`). No store site is left unbounded. -/
namespace FormLang.Architecture.ServicePilotStoreTargets
open Backend.X64 Backend.X64.Scrub Backend.X64.Scrub.Low
open Dispatch.Low (Hit Stable)

/-! ## form_reset for any base and count -/

private def iter : List XInstr := [.leaS 14 15 3, .st 14 10, .lea 3 3 0,
  .movR 14 11, .zero 13, .subR 14 0, .cmovb 14 13, .movR 11 14]

private structure Ready (x : XSt) (p n : Nat) : Prop where
  gp : x.r 15 = 0
  one : x.r 0 = 1
  zero : x.r 10 = 0
  ptr : x.r 3 = p
  left : x.r 11 = n

private theorem tick {x p n} (r : Ready x p (n+1)) (hn : n < W)
    (h : Hit x.m (8*p) true) :
    let y := execL iter x
    Ready y (p+1) n ∧ Stable x y ∧ y.r RSP = x.r RSP ∧
      y.m.mem = X86.upd x.m.mem (8*p) 0 := by
  simp only [iter, execL, List.foldl_cons, List.foldl_nil, show exec1 (.leaS 14 15 3) x = x.set 14 (8*p) by
    simp [exec1,r.gp,r.ptr], Dispatch.Low.store x 10 _ h]
  obtain ⟨gp,one,zero,ptr,left⟩ := r
  unfold XSt.r at gp one zero ptr left
  simp [exec1,x86_add,Dispatch.Low.put,Dispatch.Low.touch,XSt.set,XSt.r,X86.upd,one,zero,ptr,left,
    wr_nat hn,RSP]
  exact ⟨⟨gp,one,zero,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

private theorem loop {x p n} (r : Ready x p n) (hn : n < W)
    (hits : ∀ i, i < n → Hit x.m (8*(p+i)) true) :
    ∃ y, XSteps reset 11 x 22 y (11*n+2) ∧ Stable x y ∧ y.r RSP = x.r RSP ∧
      (∀ i, i < n → y.m.mem (8*(p+i)) = 0) ∧
      ∀ a, (∀ i, i < n → a ≠ 8*(p+i)) → y.m.mem a = x.m.mem a := by
  induction n generalizing x p with
  | zero =>
    refine ⟨exec1 (.test 11) x, .step (i := .test 11) rfl (pc' := 12) rfl
      (.step (i := .jz 10) rfl (pc' := 22) ?_ .refl), ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,
      rfl, by simp, fun _ _ => rfl⟩
    simp [next,exec1,r.left]
  | succ n ih =>
    let t := exec1 (.test 11) x
    have a : XSteps reset 11 x 13 t 2 := by
      refine .step (i := .test 11) rfl (pc' := 12) rfl
        (.step (i := .jz 10) rfl (pc' := 13) ?_ .refl)
      simp [next,exec1,r.left]
    have b : XSteps reset 13 t 21 (execL iter t) 8 :=
      run_seq reset (reset.drop 21) iter (reset.take 13) t rfl (by decide)
    have c : XSteps reset 21 (execL iter t) 11 (execL iter t) 1 :=
      .one (i := .jmp (-10)) rfl rfl
    obtain ⟨rr,s,sp,m⟩ := tick (x := t) (p := p) (n := n)
      ⟨r.gp,r.one,r.zero,r.ptr,r.left⟩ (by omega) (hits 0 (by omega))
    obtain ⟨y,d,st,sy,z,f⟩ := ih rr (by omega) (by
      intro i hi
      rw [Nat.add_assoc]; exact s.hit (hits _ (by omega)))
    refine ⟨y, ?_, Stable.trans (t := x) ⟨s.tlb,s.cr3,s.cpl,s.smap,s.ac,s.pkru⟩ st,
      sy.trans sp, ?_, ?_⟩
    · rw [show 11*(n+1)+2 = 2+8+1+(11*n+2) by omega]
      exact ((a.trans b).trans c).trans d
    · intro i hi
      cases i with
      | zero => rw [f _ (by intros; omega),m]; simp [X86.upd]
      | succ i => rw [show p+i.succ = p+1+i by omega]; exact z _ (by omega)
    · intro q hq
      rw [f q (by intro i hi; rw [Nat.add_assoc]; exact hq _ (by omega)), m,
        X86.upd, ite_eq_right (show q ≠ 8*p from hq 0 (by omega))]; rfl

private def initRegs : List XInstr := [.movI 15 0,.movI 0 1,.movI 10 0,.lea 11 6 10,.lea 3 7 10]

private theorem setup (u : XSt) : Ready (execL initRegs u) (u.r 7) (u.r 6) ∧
    Stable u (execL initRegs u) ∧ (execL initRegs u).r RSP = u.r RSP ∧
    (execL initRegs u).m.mem = u.m.mem := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

/-- form_reset's only register-pointer store `MOV [R14],R10` (0x1006fd) writes
exactly the words `8*(p+i)`, `i < n`. With its six saves `[top-48, top)`
these are the only memory words changed, for any RDI = p, RSI = n. -/
theorem reset_any {top p n : Nat} {x : XSt} (rdi : x.r 7 = p) (rsi : x.r 6 = n)
    (sp : x.r RSP = top) (hn : n < W) (big : 48 ≤ top)
    (data : ∀ i, i < n → Hit x.m (8*(p+i)) true)
    (slots : ∀ a, top - 48 ≤ a → a < top → ∀ w, Hit x.m a w)
    (apart : ∀ i, i < n → 8*(p+i) + 8 ≤ top - 48 ∨ top ≤ 8*(p+i)) :
    ∃ y, XSteps reset 0 x 28 y (11*n+19) ∧ fetchX reset 28 = some .ret ∧
      Stable x y ∧ y.r RSP = top ∧ y.df = x.df ∧ (∀ q ∈ saved, y.r q = x.r q) ∧
      (∀ i, i < n → y.m.mem (8*(p+i)) = 0) ∧
      ∀ a, (a < top - 48 ∨ top ≤ a) → (∀ i, i < n → a ≠ 8*(p+i)) →
        y.m.mem a = x.m.mem a := by
  let u := execL (saved.map .push) x
  obtain ⟨regs,slotsW,other,st⟩ := Dispatch.Low.pushes saved x (by decide)
    (by rw [sp]; exact big) (by
      intro k hk; change k < 6 at hk; rw [sp]; exact slots _ (by omega) (by omega) _)
  change ∀ q, u.r q = if q = RSP then x.r RSP - 48 else x.r q at regs
  let t := execL initRegs u
  have run : XSteps reset 0 x 11 t 11 := by
    have a : XSteps reset 0 x 6 u 6 :=
      run_seq reset (reset.drop 6) (saved.map .push) [] x rfl (by decide)
    have b : XSteps reset 6 u 11 t 5 :=
      run_seq reset (reset.drop 11) initRegs (reset.take 6) u rfl (by decide)
    exact a.trans b
  obtain ⟨r,st',sp',mem⟩ := setup u
  rw [regs 7,regs 6,ite_eq_right (show 7 ≠ RSP by decide),
    ite_eq_right (show 6 ≠ RSP by decide),rdi,rsi] at r
  have ts : Stable x t := st.trans st'
  obtain ⟨v,b,s,vsp,z,f⟩ := loop r hn (fun i hi => ts.hit (data i hi))
  have vs := ts.trans s
  have vsP : v.r RSP = top - 48 := by rw [vsp,sp',regs,ite_eq_left rfl,sp]
  have slot : ∀ k (hk : k < 6), v.m.mem (top - 8*(k+1)) = x.r saved[k] := by
    intro k hk
    rw [f _ (by intro i hi; have := apart i hi; omega),mem]
    have e := slotsW k hk
    rw [sp] at e; exact e
  let y := execL epi v
  have ep : XSteps reset 22 v 28 y 6 :=
    run_seq reset [.ret] epi (pro 0 ++ body) v rfl (by decide)
  obtain ⟨ps,pr,_,pm,pt⟩ := Dispatch.Low.pops [15,14,13,12,5,3] v (by decide) (by decide)
    (by intro k hk; change k < 6 at hk; rw [vsP]; exact vs.hit (slots _ (by omega) (by omega) _))
  have full : XSteps reset 0 x 28 y (11*n+19) := by
    have := (run.trans b).trans ep
    rwa [show 11 + (11*n+2) + 6 = 11*n+19 by omega] at this
  change y.m.mem = v.m.mem at pm
  refine ⟨y,full,rfl,vs.trans pt,?_,full.df,?_,?_,?_⟩
  · change y.r RSP = v.r RSP + 48 at ps; rw [ps,vsP]; omega
  · intro q hq
    have rev : ∀ k (hk : k < 6), y.r saved[k] = x.r saved[k] := by
      intro k hk
      have e := pr (5-k) (by simp; omega)
      rw [vsP,show top - 48 + 8*(5-k) = top - 8*(k+1) by omega,slot k hk] at e
      have ix : [15,14,13,12,5,3][5-k]'(by simp; omega) = saved[k] := by
        have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      rw [ix] at e; exact e
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hq
    exact rev k hk
  · rw [pm]; exact z
  · intro a ho ha
    rw [pm,f _ ha,mem]; apply other
    rw [sp]; exact ho

/-! ## Regions -/

/-- `[lo, hi)` lies inside `[a, b)`. -/
def Within (lo hi a b : Nat) : Prop := a ≤ lo ∧ hi ≤ b
/-- `[lo, hi)` and `[a, b)` are disjoint. -/
def Apart (lo hi a b : Nat) : Prop := hi ≤ a ∨ b ≤ lo

def savedSP : Nat × Nat := (0x117010, 0x117018)
def superStack : Nat × Nat := (0x117020, 0x11b020)
def arenaA : Nat × Nat := (0x107000, 0x109000)
def frameA : Nat × Nat := (0x10cf50, 0x10d000)
def mailbox (base : Nat) : Nat × Nat := (base, base + 608)
def staging (base : Nat) : Nat × Nat := (base + 608, base + 2656)

/-- A range outside the stack top-level region misses `savedSP` and every
slot of the suspended supervisor stack. -/
def Clear (lo hi : Nat) : Prop :=
  Apart lo hi savedSP.1 savedSP.2 ∧ Apart lo hi superStack.1 superStack.2

/-! ## enter_guest (0x10040f..0x100506) -/

/-- Pinned operands: RDI = 0x107000 for REP MOVSQ (0x100456), RDI = 0x10cf50
and RCX = 22 for REP STOSQ (0x100465), and the nine `[RDI+d]` displacements
0x10046d..0x1004d9 (72, 80, 88, 96, 136 three times, 144, 152, 160, 168). -/
theorem enter_operands {b : ByteArray} (ok : ServicePilotEnter.check b) :
    let c := ServicePilotEnter.code b
    ServicePilotEnter.imm c 0x44f = 0x107000 ∧
    ServicePilotEnter.imm c 0x45a = 0x10cf50 ∧ ServicePilotEnter.imm c 0x45f = 22 ∧
    ServicePilotEnter.imm c 0x469 = 0x10cf50 ∧
    [0x470,0x474,0x47c,0x480].map (fun i => ServicePilotEnter.imm c i 1) = [72,80,88,96] ∧
    [0x484,0x49a,0x4b0,0x4bb,0x4c6,0x4d1,0x4dc].map (fun i => ServicePilotEnter.imm c i) =
      [136,136,136,144,152,160,168] := by
  have o := ServicePilotEnter.operands ok
  have i := (ServicePilotEnter.iret ok).1
  have f : BootInterrupt.frame false = 0x10cf50 := by decide
  rw [f] at o
  exact ⟨o.2.2.1,o.2.2.2.1,o.2.2.2.2.1,o.2.2.2.2.2.1,o.2.2.2.2.2.2.1,i⟩

def enterDisps : List Nat := [72,80,88,96,136,144,152,160,168]

theorem enter_targets (count : Nat) (small : count ≤ 256) :
    Within 0x107000 (0x107000 + 8*count) arenaA.1 arenaA.2 ∧
    Clear 0x107000 (0x107000 + 8*count) ∧
    Within 0x10cf50 (0x10cf50 + 8*22) frameA.1 frameA.2 ∧ Clear 0x10cf50 (0x10cf50 + 8*22) ∧
    ∀ d ∈ enterDisps, Within (0x10cf50+d) (0x10cf50+d+8) frameA.1 frameA.2 ∧
      Clear (0x10cf50+d) (0x10cf50+d+8) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals first
    | (simp only [Within,Clear,Apart,arenaA,frameA,savedSP,superStack]; omega)
    | (intro d hd; simp only [enterDisps,List.mem_cons,List.not_mem_nil,or_false] at hd
       simp only [Within,Clear,Apart,frameA,savedSP,superStack]; omega)

/-! ## end_service (0x10051d..0x1005f9) -/

/-- End-service REP STOSQ (0x1005c3, RDI = 0x10cf50, RCX = 22) and the absolute
stores are projected by `ServicePilotReturn.cleanup`: it leaves `savedSP`
and the whole supervisor stack untouched. -/
theorem endService_targets (m : Nat → Nat) (a : Nat)
    (h : (savedSP.1 ≤ a ∧ a < savedSP.2) ∨ superStack.1 ≤ a) :
    ServicePilotReturn.cleanup m a = m a := by
  simp only [savedSP,superStack] at h
  unfold ServicePilotReturn.cleanup
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]

theorem endService_operands :
    (ServicePilotCommitBytes.endServiceBytes.data.toList.drop (0x1005b9 - 0x10051d)).take 15 =
      [0xbf,0x50,0xcf,0x10,0x00,0xb9,0x16,0x00,0x00,0x00,0xf3,0x48,0xab,0x48,0xc7] := by
  decide +kernel

/-- end_service's form_reset (0x1006fd `MOV [R14],R10`, arena A, 1024 words)
leaves `savedSP` and the suspended caller unchanged. -/
theorem endService_reset {b : ByteArray} (ok : ServicePilotReset.check b) {x : XSt}
    (h : ServicePilotReset.Ready x) :
    ∃ y, XSteps reset 0 (ServicePilotReset.enter x) 28 y 11283 ∧
      (∀ a, savedSP.1 ≤ a → a < savedSP.2 → y.m.mem a = x.m.mem a) ∧
      (∀ a, ServicePilotReset.suspended x ≤ a → y.m.mem a = x.m.mem a) := by
  obtain ⟨_,y,run,_,_,_,_,_,_,caller,r⟩ := ServicePilotReset.execute ok h
  obtain ⟨_,mem,_⟩ := ServicePilotReset.enter_stack h
  have room := h.room
  refine ⟨y,run,?_,caller⟩
  intro a lo hi
  simp only [savedSP] at lo hi
  have base : first .a = 0x107000/8 := rfl
  rw [r.frame a (.inl (by omega)) (by intro i hi'; rw [base]; omega),mem]
  exact ite_eq_right (by omega)

/-! ## `.controller` (0x11d0a0..0x11ddbf) -/

def ctrlAt (va : Nat) (l : List UInt8) : Bool :=
  (ServicePilotCommitBytes.controllerBytes.data.toList.drop (va - 0x11d0a0)).take l.length == l

/-- Every store site and the instructions fixing its base register. -/
def ctrlPins : List (Nat × List UInt8) := [
  -- service entry: turn ≤ 1, R8 = RDI, R15 = (-turn) & 0x10f, frame 0x48
  (0x11d1a4,[0x48,0x83,0xf8,0x01]), (0x11d1ed,[0x48,0x83,0xec,0x48]),
  (0x11d201,[0x49,0x89,0xf8]), (0x11d204,[0x41,0x81,0xe3,0x0f,0x01,0,0]),
  (0x11d20b,[0x48,0x89,0x0f]), (0x11d211,[0x4a,0x89,0x54,0xd7,0x08]),
  (0x11d2be,[0x48,0xc1,0xe0,0x04]), (0x11d2c2,[0x4c,0x01,0xc0]),
  (0x11d2f1,[0x48,0x89,0x48,0x18]), (0x11d2f5,[0x48,0x89,0x50,0x20]),
  (0x11d4a8,[0x48,0x89,0x78,0x18]),
  (0x11d305,[0x49,0x89,0x94,0xc0,0x60,0x02,0,0]),
  (0x11d325,[0x49,0x8d,0x98,0x60,0x02,0,0]), (0x11d339,[0x49,0xc1,0xee,0x03]),
  (0x11d34a,[0xbe,0,0x01,0,0]), (0x11d34f,[0x4c,0x89,0xf7]),
  (0x11d35e,[0x4c,0x8b,0x44,0x24,0x08]),
  -- commit publish
  (0x11d429,[0x43,0xc6,0x44,0x38,0x40,0]), (0x11d42f,[0x4b,0x8d,0x94,0x38,0x4f,0x01,0,0]),
  (0x11d437,[0x4b,0x8d,0x44,0x38,0x41]), (0x11d440,[0xc6,0,0]),
  (0x11d443,[0x48,0x83,0xc0,0x02]), (0x11d447,[0xc6,0x40,0xff,0]),
  (0x11d450,[0x4d,0x69,0xd2,0x0f,0x01,0,0]),
  (0x11d45e,[0x43,0x88,0x74,0x10,0x43]), (0x11d463,[0x47,0x88,0x5c,0x10,0x44]),
  (0x11d468,[0x49,0x89,0x40,0x38]), (0x11d471,[0x66,0x43,0x89,0x44,0x10,0x40]),
  -- release, called with RDI = 0x11bba0, RSI = 0
  (0x11d130,[0x83,0xfe,0x01]), (0x11d15a,[0x81,0xe6,0x0f,0x01,0,0]),
  (0x11d160,[0xc6,0x44,0x37,0x40,0]), (0x11d165,[0x48,0x8d,0x94,0x37,0x4f,0x01,0,0]),
  (0x11d16d,[0x48,0x8d,0x44,0x37,0x41]), (0x11d180,[0xc6,0,0]),
  (0x11d183,[0x48,0x83,0xc0,0x02]), (0x11d187,[0xc6,0x40,0xff,0]),
  (0x11dc70,[0xbf,0xa0,0xbb,0x11,0]), (0x11dd27,[0x31,0xf6]),
  (0x11dd2c,[0xbf,0xa0,0xbb,0x11,0]),
  -- service locals [RSP+d]
  (0x11d1fc,[0x4c,0x89,0x7c,0x24,0x40]), (0x11d24e,[0x48,0x89,0x6c,0x24,0x28]),
  (0x11d253,[0x4c,0x89,0x64,0x24,0x30]), (0x11d286,[0x4c,0x89,0x74,0x24,0x38]),
  (0x11d2ec,[0x48,0x89,0x5c,0x24,0x20]), (0x11d320,[0x4c,0x89,0x54,0x24,0x18]),
  (0x11d32c,[0x44,0x88,0x5c,0x24,0x17]), (0x11d334,[0x44,0x89,0x4c,0x24,0x10]),
  (0x11d33d,[0x4c,0x89,0x44,0x24,0x08]), (0x11d352,[0x48,0x89,0x14,0x24])]

theorem ctrl_pinned : ctrlPins.all (fun (va,l) => ctrlAt va l) := by decide +kernel

/-- `CommitBytes.check` pins the same bytes in the image. -/
theorem ctrl_image {b : ByteArray} (ok : ServicePilotCommitBytes.check b) :
    b.extract 0x180a0 0x18dbf = ServicePilotCommitBytes.controllerBytes := by
  simp only [ServicePilotCommitBytes.check,Bool.and_eq_true,beq_iff_eq] at ok
  exact ok.1.1.2

/-- The pinned mailbox immediate is a checked device layout. -/
theorem mailbox_device : ServicePilotFrame.DeviceAt 0x11bba0 := ⟨by decide,by decide,by decide⟩

/-- Mailbox stores (site, lo, hi) for object `base` and turn `t`. The loop
sites write byte pairs `[rax]`,`[rax-1]` from `+0x41` up to `+0x14f`
(0x10e bytes, even, so the `cmp/jne` exit is exact). -/
def mailboxSites (base t : Nat) : List (Nat × Nat × Nat) :=
  let s := base + 0x10f*t
  [(0x11d20b, base, base+8), (0x11d211, base+8+8*t, base+16+8*t),
   (0x11d2f1, base+0x18+16*t, base+0x20+16*t), (0x11d2f5, base+0x20+16*t, base+0x28+16*t),
   (0x11d4a8, base+0x18+16*t, base+0x20+16*t),
   (0x11d429, s+0x40, s+0x41), (0x11d440, s+0x41, s+0x14f), (0x11d447, s+0x41, s+0x14f),
   (0x11d45e, s+0x43, s+0x44), (0x11d463, s+0x44, s+0x45), (0x11d471, s+0x40, s+0x42),
   (0x11d468, base+0x38, base+0x40),
   (0x11d160, s+0x40, s+0x41), (0x11d180, s+0x41, s+0x14f), (0x11d187, s+0x41, s+0x14f)]

theorem ctrl_mailbox {base t : Nat} (h : ServicePilotFrame.DeviceAt base) (ht : t ≤ 1) :
    ∀ e ∈ mailboxSites base t, Within e.2.1 e.2.2 (mailbox base).1 (mailbox base).2 ∧
      Clear e.2.1 e.2.2 := by
  obtain ⟨lo,_,_⟩ := h
  intro e he
  simp only [mailboxSites,List.mem_cons,List.not_mem_nil,or_false] at he
  simp only [Within,Clear,Apart,mailbox,savedSP,superStack]
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega

/-- 0x11d305 `MOV [R8+0x260+8i],RDX`, `i < 256` (loop bound RBP = length ≤ 256). -/
theorem ctrl_staging {base i : Nat} (h : ServicePilotFrame.DeviceAt base) (hi : i < 256) :
    Within (base+0x260+8*i) (base+0x260+8*i+8) (staging base).1 (staging base).2 ∧
      Clear (base+0x260+8*i) (base+0x260+8*i+8) := by
  obtain ⟨lo,up,_⟩ := h
  simp only [Within,Clear,Apart,staging,savedSP,superStack]; omega

/-- form_reset from 0x11d359: RDI = (base+0x260)>>3, RSI = 0x100, called at
service RSP `R` so its CALL word is `[R-8, R)` and its saves `[R-56, R-8)`.
It writes only staging words and those saves: `savedSP` and every other
supervisor-stack word, including the service frame `[R, R+80)`, survive. -/
theorem controller_reset {base R : Nat} {x : XSt} (h : ServicePilotFrame.DeviceAt base)
    (rdi : x.r 7 = (base+0x260)/8) (rsi : x.r 6 = 0x100) (sp : x.r RSP = R-8)
    (room : 0x117060 + 56 ≤ R) (limit : R ≤ 0x11b020)
    (data : ∀ i, i < 256 → Hit x.m (8*((base+0x260)/8+i)) true)
    (slots : ∀ a, R-56 ≤ a → a < R-8 → ∀ w, Hit x.m a w) :
    ∃ y, XSteps reset 0 x 28 y (11*256+19) ∧ fetchX reset 28 = some .ret ∧
      y.r RSP = R-8 ∧
      (∀ i, i < 256 → Within (8*((base+0x260)/8+i)) (8*((base+0x260)/8+i)+8)
        (staging base).1 (staging base).2 ∧ y.m.mem (8*((base+0x260)/8+i)) = 0) ∧
      ∀ a, ((savedSP.1 ≤ a ∧ a < savedSP.2) ∨ (superStack.1 ≤ a ∧ a < superStack.2 ∧
        (a < R-56 ∨ R-8 ≤ a))) → y.m.mem a = x.m.mem a := by
  obtain ⟨lo,up,al⟩ := h
  have e : 8*((base+0x260)/8) = base+0x260 := by omega
  obtain ⟨y,run,ret,_,ysp,_,_,z,f⟩ := reset_any (top := R-8) rdi rsi sp (by decide) (by omega)
    data (by intro a l u w; exact slots a (by omega) u w)
    (by intro i _; right; omega)
  refine ⟨y,run,ret,ysp,fun i hi => ⟨?_,z i hi⟩,?_⟩
  · simp only [Within,staging]; omega
  · intro a ha
    simp only [savedSP,superStack] at ha
    exact f a (by omega) (by intro i _; omega)

/-- Service-local RSP stores (site, displacement, width), all inside the
0x48-byte frame `[R, R+72)` set up by `SUB RSP,0x48` at 0x11d1ed. -/
def localSites : List (Nat × Nat × Nat) :=
  [(0x11d1fc,0x40,8),(0x11d24e,0x28,8),(0x11d253,0x30,8),(0x11d286,0x38,8),
   (0x11d2ec,0x20,8),(0x11d320,0x18,8),(0x11d32c,0x17,1),(0x11d334,0x10,4),
   (0x11d33d,0x08,8),(0x11d352,0,8)]

/-- With `R` the service RSP at `CALL enter_guest` (0x11d345), enter_guest's
save is `[R-56, R-8)` (its stored RSP `s = R-56` is `suspended`) and the CALL
word `[R-8, R)`; the CALL service word is `[R+72, R+80)`. Each local store
misses all of them and `savedSP`, and stays inside the supervisor stack. -/
theorem locals_apart {R : Nat} (room : 0x117060 + 56 ≤ R) (limit : R + 80 ≤ 0x11b020) :
    ∀ e ∈ localSites, e.2.1 + e.2.2 ≤ 72 ∧
      Within (R+e.2.1) (R+e.2.1+e.2.2) superStack.1 superStack.2 ∧
      Apart (R+e.2.1) (R+e.2.1+e.2.2) savedSP.1 savedSP.2 ∧
      Apart (R+e.2.1) (R+e.2.1+e.2.2) (R-56) (R-8) ∧
      Apart (R+e.2.1) (R+e.2.1+e.2.2) (R-8) R ∧
      Apart (R+e.2.1) (R+e.2.1+e.2.2) (R+72) (R+80) := by
  intro e he
  simp only [localSites,List.mem_cons,List.not_mem_nil,or_false] at he
  simp only [Within,Apart,savedSP,superStack]
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega

end FormLang.Architecture.ServicePilotStoreTargets
