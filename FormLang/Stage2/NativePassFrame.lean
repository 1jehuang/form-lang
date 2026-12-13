import FormLang.Stage2.NativeBasicSafe
import FormLang.Stage2.NativePassProof
import FormLang.Stage2.NativeElf
import FormLang.Stage2.NativePatchProof
import FormLang.Stage2.SysReloc

/-! Frame guarantees independent of successful branch relocation. -/
namespace FormLang.Stage2.NativePass
open Isa SelfHost SelfHost.Stage1 NativeRuntime NativeCompiler

theorem image_gap {C : List Instr} (fits : C.length ≤ maxRecords) (m : Nat → Nat)
    (a : Nat) (lo : table + maxRecords < a) (hi : a < payload) :
    image C m table payload a = m a :=
  image_frame _ _ _ _ _ (.inr (by omega)) (.inl hi)

/-- The table includes the final entry, but ends strictly before publication.
The payload starts after the entire ELF shell. -/
theorem image_shell {C : List Instr} (fits : C.length ≤ maxRecords) (m : Nat → Nat)
    {a : Nat} (lo : NativeElf.base - 1 ≤ a) (hi : a < payload) :
    image C m table payload a = m a := by
  have sep : table + maxRecords < NativeElf.base - 1 := layout.2.1
  exact image_frame _ _ _ _ _ (.inr (by omega)) (.inl hi)

theorem image_publication {C : List Instr} (fits : C.length ≤ maxRecords) (m : Nat → Nat) :
    image C m table payload (NativeElf.base - 1) = m (NativeElf.base - 1) :=
  image_shell fits m (Nat.le_refl _) (by decide)

/-- No assumption on the branch targets or distances is needed. -/
theorem pass_publication (C : List Instr) (ok : ∀ i ∈ C, Admitted i)
    (fits : C.length ≤ maxRecords) (s : MSt) (input : At s.mem OUT (assemble C))
    (len : s.mem (OUT-1) = OUT + 4*C.length) :
    let D := compile (Sys.gen (pass NativeLiteral.emit))
    ∃ t c, Steps D 0 s D.length t c ∧ RelocationReady C t ∧
      t.mem (NativeElf.base - 1) = s.mem (NativeElf.base - 1) := by
  obtain ⟨t,c,run,ready,mem⟩ := pass_correct C ok fits s input len
  exact ⟨t,c,run,ready,by rw [mem,image_publication fits]⟩

end FormLang.Stage2.NativePass

namespace FormLang.Stage2.NativeReloc
open Isa SelfHost SelfHost.Stage1 NativeRuntime NativeBranch Backend.Rv64 NativePass SafeLink

-- A rejected patch is allowed to clear the remaining count. Even on an
-- inconsistent pair of addresses it may only store through the original r14.
private def scratch (r : Nat) : Bool := r != 1 && r != 10 && r != 11 && r != 13 && r != 14

private def confined : Stmt → Bool
  | .basic (.li r n) => scratch r || (r == 10 && n == 0)
  | .basic (.add r ..) | .basic (.sub r ..) => scratch r
  | .basic (.st r _) => r == 14
  | .seq a b | .ifz _ a b => confined a && confined b
  | .asm [] => true
  | _ => false

private def Frame (s t : MSt) := t.regs 1 = s.regs 1 ∧ t.regs 10 ≤ s.regs 10 ∧
  t.regs 11 = s.regs 11 ∧ t.regs 13 = s.regs 13 ∧ ∀ a, a < payload → t.mem a = s.mem a

private theorem confined_frame (p : Stmt) (ok : confined p = true) (s : MSt)
    (lo : payload ≤ s.regs 14) : Frame s (brun p s) ∧ (brun p s).regs 14 = s.regs 14 := by
  induction p generalizing s with
  | basic b =>
    cases b <;> simp [confined,scratch] at ok
    case li r n =>
      rcases ok with ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ | ⟨rfl,rfl⟩
      · simp [Frame,brun,execB,upd,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e]
      · simp [Frame,brun,execB,upd]
    case st => subst_vars; simp [Frame,brun,execB,upd]; intro a ha; omega
    all_goals
      obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := ok
      simp [Frame,brun,execB,upd,Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e]
  | seq a b ia ib =>
    simp only [confined,Bool.and_eq_true] at ok
    obtain ⟨⟨x,y,z,w,m⟩,r⟩ := ia ok.1 s lo
    obtain ⟨⟨x',y',z',w',m'⟩,r'⟩ := ib ok.2 (brun a s) (by rwa [r])
    exact ⟨⟨x'.trans x,Nat.le_trans y' y,z'.trans z,w'.trans w,
      fun i h => (m' i h).trans (m i h)⟩,r'.trans r⟩
  | ifz r a b ia ib =>
    simp only [confined,Bool.and_eq_true] at ok
    rw [brun]; split
    · exact ia ok.1 s lo
    · exact ib ok.2 s lo
  | asm => simp [Frame,brun]
  | whilenz => simp [confined] at ok

private def Good (s : MSt) := s.regs 11 = table ∧ s.regs 13 + s.regs 10 ≤ maxRecords ∧
  payload ≤ s.mem (table + s.regs 13) ∧ s.mem (table + s.regs 13) < Resource.memoryEnd

private def Framed (p : Stmt) (s : MSt) := ∃ t, Run p s t ∧ Frame s t

private theorem patch_frame (j : Bool) (s : MSt) (hr : j = false → s.regs 4 ≤ 26)
    (lo : payload ≤ s.regs 14) (hi : s.regs 14 < Resource.memoryEnd) : Framed (patchStmt j) s :=
  ⟨_,patch_safe j s hr hi,(confined_frame _ (by cases j <;> decide +kernel :
    confined (patchStmt j) = true) s lo).1⟩

private def Keep (s t : MSt) := t.regs 1 = s.regs 1 ∧ t.regs 10 ≤ s.regs 10 ∧
  t.regs 11 = s.regs 11 ∧ t.regs 13 = s.regs 13 ∧ t.mem = s.mem

private theorem Keep.frame {s t} (h : Keep s t) : Frame s t :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun _ _ => congrFun h.2.2.2.2 _⟩

private theorem Keep.good {s t} (h : Keep s t) (g : Good s) : Good t := by
  obtain ⟨_,n,b,p,m⟩ := h
  unfold Good at *; rw [b,p,m]; exact ⟨g.1,by omega,g.2.2⟩

private theorem Keep.trans {s t u} (h : Keep s t) (k : Frame t u) : Frame s u := by
  obtain ⟨x,y,z,w,m⟩ := h.frame
  obtain ⟨x',y',z',w',m'⟩ := k
  exact ⟨x'.trans x,Nat.le_trans y' y,z'.trans z,w'.trans w,fun i a => (m' i a).trans (m i a)⟩

private def Reg (s : MSt) := s.regs 3 = 0 → s.regs 4 ≤ 26

private def patches := Stmt.ifz 3 (patchStmt false) (patchStmt true)

private theorem pair_frame (s : MSt) (g : Good s) (reg : Reg s) (bound : s.regs 15 ≤ maxRecords) :
    Framed (.seq (Sys.gen readPair) patches) s := by
  let v := lrun (Sys.gen readPair) s
  have size := g.2.1
  have safe : OK (Sys.gen readPair) s := by
    change ((s.regs 11 + s.regs 13 < W ∧ s.regs 11 + s.regs 13 < Resource.memoryEnd) ∧
      s.regs 11 + s.regs 15 < W) ∧ s.regs 11 + s.regs 15 < Resource.memoryEnd
    have := g.1
    have : table + maxRecords < Resource.memoryEnd := by decide
    have : Resource.memoryEnd < W := by decide
    omega
  have ptr : v.regs 14 = s.mem (table + s.regs 13) := by rw [← g.1]; rfl
  have patch : Framed patches v := by
    have lo := ptr.symm ▸ g.2.2.1
    have hi := ptr.symm ▸ g.2.2.2
    by_cases z : v.regs 3 = 0
    · obtain ⟨t,run,f⟩ := patch_frame false v (fun _ => reg z) lo hi
      exact ⟨t,.ifz_z z run,f⟩
    · obtain ⟨t,run,f⟩ := patch_frame true v (by simp) lo hi
      exact ⟨t,.ifz_nz z run,f⟩
  obtain ⟨t,run,f⟩ := patch
  exact ⟨t,.seq (Run.lf rfl safe) run,(show Keep s v from ⟨rfl,Nat.le_refl _,rfl,rfl,rfl⟩).trans f⟩

private def resolve := Stmt.seq (Sys.gen targetIndex) (.ifz 12
  (.seq (Sys.gen readPair) patches) .skip)

private theorem resolve_frame (s : MSt) (g : Good s) (reg : Reg s) : Framed resolve s := by
  let v := lrun (Sys.gen targetIndex) s
  have size := g.2.1
  have big : maxRecords < W := by decide
  have idx : OK (Sys.gen targetIndex) s ∧ Keep s v ∧ Reg v ∧
      (v.regs 12 = 0 → v.regs 15 ≤ maxRecords) := by
    have code : Sys.gen targetIndex = .ifz 5
      (.seq (.basic (.sub 8 6 10)) (.ifz 8 (.basic (.add 15 13 6)) rejectStmt))
      (.seq (.basic (.sub 8 6 13)) (.ifz 8 (.ifz 6 rejectStmt (.basic (.sub 15 13 6))) rejectStmt)) := rfl
    unfold Reg at reg
    by_cases z : s.regs 5 = 0
    · by_cases a : s.regs 6 - s.regs 10 = 0 <;>
        simp [v,code,OK,Safe,lrun,execB,upd,rejectStmt,Keep,Reg,z,a] <;> omega
    by_cases a : s.regs 6 - s.regs 13 = 0
    · by_cases b : s.regs 6 = 0 <;>
        simp [v,code,OK,Safe,lrun,execB,upd,rejectStmt,Keep,Reg,z,a,b] <;> omega
    simp [v,code,OK,Safe,lrun,execB,upd,rejectStmt,Keep,Reg,z,a]; omega
  obtain ⟨ok,keep,r,b⟩ := idx
  by_cases z : v.regs 12 = 0
  · obtain ⟨t,run,f⟩ := pair_frame v (keep.good g) r (b z)
    exact ⟨t,.seq (Run.lf rfl ok) (.ifz_z z run),keep.trans f⟩
  exact ⟨v,.seq (Run.lf rfl ok) (.ifz_nz z .skip),keep.frame⟩

private def norm := Stmt.seq (.seq (.basic (.li 9 6)) (.basic (.sub 3 3 9)))
    (.ifz 3 (boundedStmt 4 26 .skip) (canonicalStmt 6
      (.seq (.seq (.basic (.li 9 0)) (.basic (.add 6 5 9))) (.basic (.add 5 4 9)))))

private def reloc := Stmt.seq norm (.ifz 12 (boundedStmt 5 1 resolve) .skip)

private theorem norm_frame (s : MSt) (g : Good s) (x : s.regs 4 < W) (y : s.regs 5 < W) :
    Framed reloc s := by
  let v := lrun norm s
  have h : OK norm s ∧ Keep s v ∧ (v.regs 12 = 0 → Reg v) := by
    by_cases z : s.regs 3 - 6 = 0
    · by_cases a : 27 - s.regs 4 = 0 <;>
        simp [v,norm,OK,Safe,lrun,execB,upd,boundedStmt,rejectStmt,Keep,Reg,z,a] <;> omega
    by_cases b : s.regs 6 = 0 <;>
      simp [v,norm,OK,Safe,lrun,execB,upd,canonicalStmt,rejectStmt,Keep,Reg,z,b,x,y]
  obtain ⟨ok,k,r⟩ := h
  by_cases z : v.regs 12 = 0
  · let pre := Stmt.basic (.li 9 2)
    let u := execB (.sub 8 9 5) (lrun pre v)
    have ku : Keep v u := ⟨rfl,Nat.le_refl _,rfl,rfl,rfl⟩
    have mid : Framed (.ifz 8 rejectStmt resolve) u := by
      by_cases a : u.regs 8 = 0
      · exact ⟨_,.ifz_z a (Run.lf (a := rejectStmt) rfl ⟨trivial,trivial⟩),
          (show Keep u (lrun rejectStmt u) from ⟨rfl,Nat.zero_le _,rfl,rfl,rfl⟩).frame⟩
      obtain ⟨t,run,f⟩ := resolve_frame u (ku.good (k.good g)) (r z)
      exact ⟨t,.ifz_nz a run,f⟩
    obtain ⟨t,run,f⟩ := mid
    exact ⟨t,.seq (Run.lf rfl ok) (.ifz_z z (.seq (.basic trivial) (.seq (.basic trivial) run))),
      k.trans (ku.trans f)⟩
  exact ⟨v,.seq (Run.lf rfl ok) (.ifz_nz z .skip),k.frame⟩

private def select := Stmt.ifz 8 .skip (boundedStmt 3 7 reloc)

private theorem select_frame (s : MSt) (g : Good s) (x : s.regs 4 < W) (y : s.regs 5 < W) :
    Framed select s := by
  by_cases z : s.regs 8 = 0
  · exact ⟨s,.ifz_z z .skip,by simp [Frame]⟩
  let u := execB (.sub 8 9 3) (execB (.li 9 8) s)
  have k : Keep s u := ⟨rfl,Nat.le_refl _,rfl,rfl,rfl⟩
  have mid : Framed (.ifz 8 rejectStmt reloc) u := by
    by_cases a : u.regs 8 = 0
    · exact ⟨_,.ifz_z a (Run.lf (a := rejectStmt) rfl ⟨trivial,trivial⟩),
        (show Keep u (lrun rejectStmt u) from ⟨rfl,Nat.zero_le _,rfl,rfl,rfl⟩).frame⟩
    obtain ⟨t,run,f⟩ := norm_frame u (k.good g) x y
    exact ⟨t,.ifz_nz a run,f⟩
  obtain ⟨t,run,f⟩ := mid
  exact ⟨t,.ifz_nz z (.seq (.basic trivial) (.seq (.basic trivial) run)),k.trans f⟩

private def prefixStmt := Stmt.seq (.seq readStmt (.basic (.li 9 5))) (.basic (.sub 8 3 9))
private def body := Stmt.seq (.seq (.seq (.seq prefixStmt select) (.basic (.li 9 1)))
  (.basic (.add 13 13 9))) (.basic (.sub 10 10 9))
private def init := Stmt.seq (.seq (.basic (.li 1 OUT)) (.basic (.li 12 0))) (.basic (.li 13 0))

-- Compare the fixed generated tree once. Definitional equality alone replays
-- nested Sys blocks exponentially. No machine inputs are enumerated.
set_option maxRecDepth 8192 in
private theorem generated (alloc : Nat) : Sys.gen NativeBranch.codegen alloc =
    .seq init (.whilenz 10 body) := by cbv

private def Region (n : Nat) (s : MSt) :=
  s.regs 1 = OUT + 4*s.regs 13 ∧ s.regs 11 = table ∧ s.regs 13 + s.regs 10 ≤ n ∧
  (∀ a, OUT ≤ a → a < OUT + 4*n → s.mem a < W) ∧
  ∀ k, k < n → payload ≤ s.mem (table + k) ∧ s.mem (table + k) < Resource.memoryEnd

private theorem step_frame {n : Nat} (size : n ≤ maxRecords) (s : MSt) (inv : Region n s)
    (nz : s.regs 10 ≠ 0) : ∃ t, Run body s t ∧ t.regs 10 < s.regs 10 ∧ Region n t ∧
      ∀ a, a < payload → t.mem a = s.mem a := by
  obtain ⟨src,base,num,words,tab⟩ := inv
  have room := NativePass.layout.1
  have small : table + maxRecords < payload := by decide
  have top : payload < Resource.memoryEnd := by decide
  let v := brun prefixStmt s
  have read : Run prefixStmt s v :=
    .seq (.seq (read_safe s (by omega)) (.basic trivial)) (.basic trivial)
  have g : Good v := ⟨base,show s.regs 13 + s.regs 10 ≤ maxRecords by omega,tab _ (by
    change s.regs 13 < n; omega)⟩
  have x : v.regs 4 < W := words (s.regs 1 + 1) (by omega) (by omega)
  have y : v.regs 5 < W := words (s.regs 1 + 2) (by omega) (by omega)
  obtain ⟨u,run,ptr,left,b,pc,mem⟩ := select_frame v g x y
  change u.regs 1 = s.regs 1 + 4 at ptr
  change u.regs 10 ≤ s.regs 10 at left
  change u.regs 13 = s.regs 13 at pc
  change ∀ a, a < payload → u.mem a = s.mem a at mem
  have big : maxRecords < W := by decide
  have plus : u.regs 13 + 1 < W := by omega
  refine ⟨_,.seq (.seq (.seq (.seq read run) (.basic trivial)) (.basic plus)) (.basic trivial),
    ?_,⟨?_,b.trans base,?_,?_,?_⟩,mem⟩
  · change u.regs 10 - 1 < s.regs 10; omega
  · change u.regs 1 = OUT + 4*(u.regs 13 + 1); omega
  · change u.regs 13 + 1 + (u.regs 10 - 1) ≤ n; omega
  · intro a lo hi
    change u.mem a < W; rw [mem a (by omega)]; exact words a lo hi
  · intro k hk
    change payload ≤ u.mem (table + k) ∧ u.mem (table + k) < Resource.memoryEnd
    rw [mem _ (by omega)]; exact tab k hk

private theorem loop_frame {n : Nat} (size : n ≤ maxRecords) (s : MSt) (inv : Region n s) :
    ∃ t, Run (.whilenz 10 body) s t ∧ ∀ a, a < payload → t.mem a = s.mem a := by
  by_cases z : s.regs 10 = 0
  · exact ⟨s,.w_z z,fun _ _ => rfl⟩
  obtain ⟨v,run,lt,next,mem⟩ := step_frame size s inv z
  obtain ⟨t,rest,f⟩ := loop_frame size v next
  exact ⟨t,.w_nz z run rest,fun a h => (f a h).trans (mem a h)⟩
termination_by s.regs 10

/-- No reference lowering or valid targets are assumed. The runtime checks
may abort after earlier successful patches, but all stores stay above the shell. -/
theorem codegen_frame {C : List Instr} {s : MSt} (alloc : Nat)
    (ready : RelocationReady C s) (size : C.length ≤ maxRecords)
    (words : ∀ a, OUT ≤ a → a < OUT + 4*C.length → s.mem a < W) :
    ∃ t, SafeLink.Run (Sys.gen NativeBranch.codegen alloc) s t ∧
      ∀ a, a < payload → t.mem a = s.mem a := by
  have inv : Region C.length (lrun init s) := by
    refine ⟨rfl,ready.base,?_,words,?_⟩
    · change 0 + s.regs 10 ≤ C.length; simp only [Nat.le_refl,Nat.zero_add,ready.count]
    intro k hk
    change payload ≤ s.mem (table + k) ∧ s.mem (table + k) < Resource.memoryEnd
    rw [ready.lookup k (by omega)]
    have := SysReloc.capacity C k
    have := NativePass.layout.2.2
    unfold Resource.memoryEnd; omega
  obtain ⟨t,run,f⟩ := loop_frame size _ inv
  rw [generated]
  exact ⟨t,.seq (Run.lf (a := init) rfl ⟨⟨trivial,trivial⟩,trivial⟩) run,f⟩

end FormLang.Stage2.NativeReloc
