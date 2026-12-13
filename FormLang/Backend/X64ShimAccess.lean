import FormLang.Backend.X64GuestShim

/-! Data effects of every prefix after the yield. No well-formed request or
agreement of live header words with the image is required. The byte walks
are separate from the word-keyed `X86.step` memory effect. -/
namespace FormLang.Backend.X64.Guest.ShimAccess
open Sys KBootPages KService KInvoke Placement PairedService Shim

structure Start (b : ByteArray) (t : Tenant) (x : XSt) : Prop where
  hit : Low.Hit t x.m
  stack : Writable t x.m
  cr : x.m.cr3 = jobCR3 b t
  ptr : x.r 12 = dataVA t
  rsp : x.r RSP = 0x205000

structure CheckedByte (b : ByteArray) (t : Tenant) (x : XSt) (w : Bool) (v p : Nat) : Prop where
  user : x.m.cpl = 3
  low : v < X86.KBASE
  own : privateByte t p
  isolated : ¬ privateByte (peer t) p
  live : X86.xlate x.m v w = (some p,x.m.tlb,0,x.m.mem)
  image : ∀ k a, Walk b (x.m.cr3 / 4096) k v a ↔ k ≠ .fetch ∧ a = p

variable {b : ByteArray} {t : Tenant} {x : XSt}

theorem header_byte (pages : KBootPages.accept b) (s : Start b t x) {d : Nat} (hd : d < 24) :
    CheckedByte b t x false (dataVA t + d) (dataPA t + d) := by
  have lo : dataVA t + d < X86.KBASE := by
    cases t <;> simp [dataVA,slot,X86.KBASE] <;> omega
  refine ⟨s.hit.1,lo,by unfold privateByte dataPA; omega,?_,?_,?_⟩
  · cases t <;> simp [privateByte,peer,dataPA,root] <;> omega
  · obtain ⟨_,f,l,perm,fr⟩ := s.hit
    have vpn : X86.vpn (dataVA t + d) = X86.vpn (dataVA t) := by
      cases t <;> simp [X86.vpn,dataVA,slot] <;> omega
    have off : (dataVA t + d) % 4096 = d := by
      cases t <;> simp [dataVA,slot] <;> omega
    simp only [X86.xlate,Nat.not_le.mpr lo,ite_false,X86.hitOk,vpn,l,Bool.not_false,
      Bool.true_or,ite_true,Option.getD_some,perm,fr,off]
  · intro k a; rw [s.cr,data_walk pages t k (by omega)]

theorem push_byte (pages : KBootPages.accept b) (s : Start b t x) {i : Nat} (hi : i < 8) :
    CheckedByte b t x true (x.r RSP - 8 + i) (slotPA t + i) := by
  rw [s.rsp,show 0x205000 - 8 = 0x204ff8 by decide]
  have lo : 0x204ff8 + i < X86.KBASE := by unfold X86.KBASE; omega
  refine ⟨s.hit.1,lo,by unfold privateByte slotPA; omega,?_,?_,?_⟩
  · cases t <;> simp [privateByte,peer,slotPA,root] <;> omega
  · obtain ⟨f,l,dirty,perm,fr⟩ := s.stack
    have vpn : X86.vpn (0x204ff8 + i) = X86.vpn 0x204ff8 := by unfold X86.vpn; omega
    simp only [X86.xlate,Nat.not_le.mpr lo,ite_false,X86.hitOk,vpn,l,Bool.not_true,
      Bool.false_or,dirty,ite_true,Option.getD_some,perm,fr,
      show (0x204ff8+i) % 4096 = 4088+i by omega,slotPA,Nat.add_assoc]
  · intro k a
    have hv : frame sp (0x204ff8+i) := by rw [frame_bytes]; omega
    rw [s.cr,stack_walk pages t k hv]
    rw [show 0x204ff8+i-0x204000 = 4088+i by omega,slotPA,Nat.add_assoc]

/-- Addresses use the actual pre-instruction R12 and RSP. CALL writes only
its return word, even if the slot previously contained arbitrary data. -/
def Safe (b : ByteArray) (t : Tenant) (pc : Nat) (x : XSt) : Op → Prop
  | .load _ d => (d = 0 ∨ d = 8 ∨ d = 16) ∧ x.r 12 = dataVA t ∧
      ∀ i < 8, CheckedByte b t x false (x.r 12 + d + i) (dataPA t + d + i)
  | .call d => pc = 0x200034 ∧ d = 23 ∧ x.r RSP = 0x205000 ∧
      (∀ i < 8, CheckedByte b t x true (x.r RSP - 8 + i) (slotPA t + i)) ∧
      (pushRA x 0x200039).m.mem = X86.upd x.m.mem (slotPA t) 0x200039
  | _ => True

private theorem call_safe (pages : KBootPages.accept b) (s : Start b t x) :
    Safe b t 0x200034 x (.call 23) := by
  refine ⟨rfl,rfl,s.rsp,fun _ hi => push_byte pages s hi,?_⟩
  let u := (x.set 0 0x200039).set RSP ((x.set 0 0x200039).r RSP - 8)
  have a : u.m.reg RSP = 0x204ff8 := by
    change u.r RSP = _; simp [u,show RSP ≠ 0 by decide,s.rsp]
  have tr : X86.xlate u.m 0x204ff8 true = (some (slotPA t),u.m.tlb,0,x.m.mem) := by
    have h := (push_byte pages s (i := 0) (by decide)).live
    rw [s.rsp] at h
    exact h
  change (x86 (.st RSP 0) u).m.mem = _
  simp only [x86,X86.step,a,tr]; rfl

private theorem read_info (pages : KBootPages.accept b) (s : Start b t x) {r d : Nat}
    (hd : d = 0 ∨ d = 8 ∨ d = 16) (hr : r ≠ 12) (hs : r ≠ RSP) (pc : Nat) :
    Safe b t pc x (.load r d) ∧ Start b t (load x r d) ∧ (load x r d).m.mem = x.m.mem ∧
    (load x r d).m.reg = X86.upd x.m.reg r (x.m.mem (dataPA t + d)) := by
  refine ⟨⟨hd,s.ptr,?_⟩,?_⟩
  · intro i hi
    rw [s.ptr,Nat.add_assoc,Nat.add_assoc]
    exact header_byte pages s (by omega)
  let u := x.set r (x.r 12 + d)
  have a : u.m.reg r = dataVA t + d := by change u.r r = _; simp [u,s.ptr]
  have tr : X86.xlate u.m (dataVA t+d) false = (some (dataPA t+d),u.m.tlb,0,x.m.mem) :=
    (header_byte pages s (d := d) (by omega)).live
  have reg : X86.upd u.m.reg r (x.m.mem (dataPA t+d)) =
      X86.upd x.m.reg r (x.m.mem (dataPA t+d)) := by
    funext j; by_cases hj : j = r <;> simp [u,XSt.set,X86.upd,hj]
  unfold Shim.load
  change Start b t (exec1 (.ld r r) u) ∧ (exec1 (.ld r r) u).m.mem = x.m.mem ∧
    (exec1 (.ld r r) u).m.reg = _
  simp only [exec1,x86,X86.step,a,tr,reg]
  refine ⟨⟨s.hit,s.stack,s.cr,?_,?_⟩,by trivial,by trivial⟩
  · simpa only [XSt.r,X86.upd,ite_eq_right (Ne.symm hr)] using s.ptr
  · simpa only [XSt.r,X86.upd,ite_eq_right (Ne.symm hs)] using s.rsp

/-- Exactly the three unsigned guards. A length/gas mismatch alone is not
rejected by this shim. -/
def InRange (t : Tenant) (x : XSt) : Prop :=
  x.m.mem (dataPA t) ≤ 255 ∧ x.m.mem (dataPA t+8) ≤ 256 ∧ x.m.mem (dataPA t+16) ≤ 256

def Outcome (t : Tenant) (x : XSt) (p : Nat) (y : XSt) : Prop :=
  (InRange t x ∧ p = 0x200050 ∧ y.m.mem = X86.upd x.m.mem (slotPA t) 0x200039) ∨
  (¬ InRange t x ∧ p = 0x200044 ∧ y.m.mem = x.m.mem)

-- A finite checked spine. Determinism below transfers its annotations to
-- arbitrary `Run` prefixes, including prefixes ending immediately before CALL.
private inductive Spine (b : ByteArray) (t : Tenant) (x : XSt) : Nat → XSt → Prop where
  | stop {p y} : Outcome t x p y → Spine b t x p y
  | cons {p y i k p' z} : fetch Shim.expected p = some (i,k) → Safe b t p y i → y.m.mem = x.m.mem →
      step (p+k) y i = some (p',z) → Spine b t x p' z → Spine b t x p y

private theorem guards (pages : KBootPages.accept b) {y} (s : Start b t y)
    (mem : y.m.mem = x.m.mem) (arg : y.r 7 = x.m.mem (dataPA t))
    (len : y.r 2 = x.m.mem (dataPA t+8)) (gas : y.r 1 = x.m.mem (dataPA t+16)) :
    Spine b t x 0x200010 y := by
  have test : InRange t x ↔ y.r 7 ≤ 255 ∧ y.r 2 ≤ 256 ∧ y.r 1 ≤ 256 := by
    rw [arg,len,gas,InRange]
  let a := cmp y 7 255
  let n := cmp a 2 256
  let g := cmp n 1 256
  refine .cons (i := .cmp 7 255) (k := 7) rfl trivial mem rfl ?_
  refine .cons (i := .ja 43) (k := 2) rfl trivial mem (branches y 7 255 43 _) ?_
  by_cases ha : 255 < y.r 7
  · rw [ite_eq_left ha]; exact .stop (.inr ⟨fun h => Nat.not_le_of_lt ha (test.mp h).1,rfl,mem⟩)
  rw [ite_eq_right ha]
  refine .cons (i := .cmp 2 256) (k := 7) rfl trivial mem rfl ?_
  refine .cons (i := .ja 34) (k := 2) rfl trivial mem (branches a 2 256 34 _) ?_
  by_cases hn : 256 < a.r 2
  · rw [ite_eq_left hn]; exact .stop (.inr ⟨fun h => Nat.not_le_of_lt hn (test.mp h).2.1,rfl,mem⟩)
  rw [ite_eq_right hn]
  refine .cons (i := .cmp 1 256) (k := 7) rfl trivial mem rfl ?_
  refine .cons (i := .ja 25) (k := 2) rfl trivial mem (branches n 1 256 25 _) ?_
  by_cases hg : 256 < n.r 1
  · rw [ite_eq_left hg]; exact .stop (.inr ⟨fun h => Nat.not_le_of_lt hg (test.mp h).2.2,rfl,mem⟩)
  rw [ite_eq_right hg]
  refine .cons (i := .lea24) (k := 5) rfl trivial mem rfl ?_
  refine .cons (i := .shr3) (k := 4) rfl trivial mem rfl ?_
  let z := shift (g.set 6 (g.r 12 + 24))
  have ok := call_safe pages (show Start b t z from ⟨s.hit,s.stack,s.cr,s.ptr,s.rsp⟩)
  refine .cons (i := .call 23) (k := 5) rfl ok mem rfl (.stop (.inl ⟨?_,rfl,?_⟩))
  · exact test.mpr ⟨Nat.le_of_not_gt ha,Nat.le_of_not_gt hn,Nat.le_of_not_gt hg⟩
  · exact ok.2.2.2.2.trans (congrArg (fun m => X86.upd m (slotPA t) 0x200039) mem)

private theorem spine (pages : KBootPages.accept b) (s : Start b t x) :
    Spine b t x 0x200002 x := by
  let u := Shim.load x 7 0
  let v := Shim.load u 2 8
  obtain ⟨sa,a,ma,ra⟩ := read_info pages s (r := 7) (d := 0) (by decide) (by decide)
    (by decide) 0x200002
  obtain ⟨sn,n,mn,rn⟩ := read_info pages (x := u) a (r := 2) (d := 8) (by decide)
    (by decide) (by decide) 0x200006
  obtain ⟨sg,g,mg,rg⟩ := read_info pages (x := v) n (r := 1) (d := 16) (by decide)
    (by decide) (by decide) 0x20000b
  refine .cons (k := 4) rfl sa rfl rfl <| .cons (k := 5) rfl sn ma rfl <|
    .cons (k := 5) rfl sg (mn.trans ma) rfl <|
    guards pages g (mg.trans (mn.trans ma)) ?_ ?_ ?_
  all_goals dsimp only [v,u] at rg rn mn
  all_goals simp [XSt.r,rg,rn,ra,mn,ma,X86.upd]

private theorem Spine.follow {p y q z n} (h : Spine b t x p y)
    (run : Run Shim.expected p y q z n) : Spine b t x q z := by
  induction run with
  | done => exact h
  | cons f st _ ih =>
    cases h with
    | stop fin =>
      rcases fin with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩
      · rw [show fetch Shim.expected 0x200050 = none by rfl] at f; cases f
      · rw [show fetch Shim.expected 0x200044 = some (.ud2,2) by rfl] at f
        cases f; contradiction
    | cons f' _ _ st' tail =>
      cases f.symm.trans f'
      cases st.symm.trans st'
      exact ih tail

private theorem Spine.finish {p y} (h : Spine b t x p y) :
    ∃ q z n, Run Shim.expected p y q z n ∧ Outcome t x q z := by
  induction h with
  | stop fin => exact ⟨_,_,_,.done,fin⟩
  | cons f _ _ st _ ih =>
    obtain ⟨_,_,_,tail,fin⟩ := ih
    exact ⟨_,_,_,.cons f st tail,fin⟩

/-- All prefixes, including those on rejected inputs, preserve the peer's
memory. Every next decoded operation has its footprint justified. -/
theorem every_prefix (pages : KBootPages.accept b) (bytes : Shim.check b) (s : Start b t x)
    {p y n} (run : Run (region b) 0x200002 x p y n) :
    (∀ i k, fetch (region b) p = some (i,k) → Safe b t p y i) ∧
    (∀ a, privateByte (peer t) a → y.m.mem a = x.m.mem a) ∧
    (¬ InRange t x → y.m.mem = x.m.mem) ∧
    ∃ q z m, Run (region b) p y q z m ∧ Outcome t x q z := by
  rw [show region b = Shim.expected from eq_of_beq bytes] at run ⊢
  have reached := (spine pages s).follow run
  have finish := reached.finish
  cases reached with
  | stop fin =>
    rcases fin with ⟨good,rfl,mem⟩ | ⟨_,rfl,mem⟩
    · refine ⟨?_,?_,fun bad => (bad good).elim,finish⟩
      · intro i k f; rw [show fetch Shim.expected 0x200050 = none by rfl] at f; cases f
      · intro a peerByte
        have ne : a ≠ slotPA t := by
          rintro rfl; exact (push_byte pages s (i := 0) (by decide)).isolated peerByte
        rw [mem,X86.upd,ite_eq_right ne]
    · refine ⟨?_,fun a _ => congrFun mem a,fun _ => mem,finish⟩
      intro i k f; rw [show fetch Shim.expected 0x200044 = some (.ud2,2) by rfl] at f
      cases f; trivial
  | cons f ok mem _ _ =>
    refine ⟨?_,fun a _ => congrFun mem a,fun _ => mem,finish⟩
    intro i k fi; cases fi.symm.trans f; exact ok

/-- Out-of-range live fields branch to the pinned UD2, without a CALL store.
UD2 is a boundary, not a model of fault delivery. -/
theorem rejected (pages : KBootPages.accept b) (bytes : Shim.check b) (s : Start b t x)
    (bad : ¬ InRange t x) :
    ∃ y n, Run (region b) 0x200002 x 0x200044 y n ∧ y.m.mem = x.m.mem ∧
      fetch (region b) 0x200044 = some (.ud2,2) ∧ step 0x200046 y .ud2 = none := by
  rw [show region b = Shim.expected from eq_of_beq bytes]
  obtain ⟨_,_,_,run,(⟨h,_,_⟩ | ⟨_,rfl,mem⟩)⟩ := (spine pages s).finish
  · exact (bad h).elim
  · exact ⟨_,_,run,mem,rfl,rfl⟩

/-- The actual CALL step (with its decoded length) implies all guards passed,
and the only change to the initial memory is the return word. -/
theorem every_call (pages : KBootPages.accept b) (bytes : Shim.check b) (s : Start b t x)
    {p y n d k q z} (run : Run (region b) 0x200002 x p y n)
    (f : fetch (region b) p = some (.call d,k))
    (st : step (p+k) y (.call d) = some (q,z)) :
    InRange t x ∧ p+k = 0x200039 ∧ q = 0x200050 ∧
      z.m.mem = X86.upd x.m.mem (slotPA t) 0x200039 ∧
      (∀ i < 8, CheckedByte b t y true (y.r RSP - 8 + i) (slotPA t + i)) := by
  obtain ⟨safe,_,_,u,v,m,tail,fin⟩ := every_prefix pages bytes s run
  obtain ⟨rfl,rfl,_,slot,_⟩ := safe _ _ f
  rw [(targets bytes).2.2.2] at f
  cases f
  cases st
  cases tail with
  | done => rcases fin with ⟨_,h,_⟩ | ⟨_,h,_⟩ <;> exact absurd h (by decide)
  | cons f' st' rest =>
    rw [(targets bytes).2.2.2] at f'
    cases f'
    cases st'
    cases rest with
    | done =>
      rcases fin with ⟨good,_,mem⟩ | ⟨_,h,_⟩
      · exact ⟨good,rfl,rfl,mem,slot⟩
      · exact absurd h (by decide)
    | cons impossible _ _ =>
      rw [show region b = Shim.expected from eq_of_beq bytes] at impossible
      change none = some _ at impossible
      cases impossible

end FormLang.Backend.X64.Guest.ShimAccess
