import FormLang.Stage2.NativeElf

/-! Execution of the production Sys ELF writer on arbitrary, possibly dirty memory. -/
namespace FormLang.Stage2.NativeElf
open Isa SysCodegen Backend
-- Resolve private helpers for compositional proofs without exporting a second writer.
open Lean in
local macro "writer%" n:ident : term =>
  pure (mkIdent (Name.num `_private.FormLang.Stage2.NativeElf 0 ++ (`FormLang.Stage2.NativeElf ++ n.getId)))

private abbrev Mem := Nat → Nat
private def Runs (m : Sys.Sys Unit) (s t : MSt) : Prop :=
  ∃ a c, Emits m a ∧ Eval a s t c

private theorem seq {a b : Sys.Sys Unit} {s t u : MSt}
    (x : Runs a s t) (y : Runs b t u) : Runs (thenBlock a b) s u := by
  obtain ⟨_,_,ha,ea⟩ := x
  obtain ⟨_,_,hb,eb⟩ := y
  exact ⟨_,_,seq_ok ha hb,.seq ea eb⟩

private theorem op (b : Basic) (s : MSt) :
    Runs (Sys.emit (.basic b)) s (execB b s) := ⟨_,_,emit_ok _,.basic⟩

private theorem nop (s : MSt) : Runs (Sys.emit .skip) s s :=
  ⟨_,_,emit_ok _,.asm .refl⟩

private def Writes (m : Sys.Sys Unit) (s : MSt) (f : Mem) : Prop :=
  ∃ t, Runs m s t ∧ t.regs 2 = s.regs 2 ∧ t.regs 9 = s.regs 9 ∧ t.mem = f

private theorem put_run (p v : Nat) (s : MSt) :
    Writes ((writer% put) p v) s (upd s.mem p v) :=
  ⟨_,seq (op (.li 3 p) s) (seq (op (.li 4 v) _) (op (.st 3 4) _)),rfl,rfl,rfl⟩

private def patch (m : Mem) (p n k : Nat) (f : Mem) : Mem := fun a =>
  if p ≤ a ∧ a < p + n*k ∧ (a-p)%k = 0 then f ((a-p)/k) else m a

private theorem patch_step (m : Mem) (p v d n k : Nat) (hk : k = 1 ∨ k = 2) :
    patch (upd m p v) (p+k) n k (fun i => v+d+i*d) = patch m p (n+1) k (fun i => v+i*d) := by
  funext a
  by_cases h : a = p
  · subst a; simp [patch,upd,show ¬p+k ≤ p by omega,show p < p+(n+1)*k by rcases hk with rfl|rfl <;> omega]
  simp only [patch,upd,ite_eq_right h]
  have iff : (p+k ≤ a ∧ a < p+k+n*k ∧ (a-(p+k))%k = 0) ↔
      (p ≤ a ∧ a < p+(n+1)*k ∧ (a-p)%k = 0) := by rcases hk with rfl|rfl <;> omega
  simp only [← iff]; split
  · rw [show (a-p)/k = (a-(p+k))/k+1 by rcases hk with rfl|rfl <;> omega,Nat.succ_mul]; omega
  · rfl

private def loopBody : Stmt := .seq (.basic (.st 3 4)) (.seq (.basic (.add 3 3 6))
  (.seq (.basic (.add 4 4 7)) (.basic (.sub 5 5 9))))

private theorem loop_run (n k d : Nat) (hk : k = 1 ∨ k = 2) (s : MSt)
    (h5 : s.regs 5 = n) (h6 : s.regs 6 = k) (h7 : s.regs 7 = d) (h9 : s.regs 9 = 1) :
    ∃ t c, Eval (.whilenz 5 loopBody) s t c ∧ t.regs 2 = s.regs 2 ∧ t.regs 9 = 1 ∧
      t.mem = patch s.mem (s.regs 3) n k (fun i => s.regs 4 + i*d) := by
  induction n generalizing s with
  | zero =>
    refine ⟨s,_,.w_z h5,rfl,h9,?_⟩
    funext a; simp [patch]; omega
  | succ n ih =>
    let u := execB (.sub 5 5 9) (execB (.add 4 4 7) (execB (.add 3 3 6) (execB (.st 3 4) s)))
    obtain ⟨t,c,e,h2,hn,hm⟩ := ih u (by simp [u,execB,upd,h5,h9]) h6 h7 h9
    refine ⟨t,_,.w_nz (by omega) (.seq .basic (.seq .basic (.seq .basic .basic))) e,h2,hn,?_⟩
    rw [hm]
    change patch (upd s.mem (s.regs 3) (s.regs 4)) (s.regs 3 + s.regs 6) n k
      (fun i => s.regs 4 + s.regs 7 + i*d) = _
    rw [h6,h7,patch_step _ _ _ _ _ _ hk]

private theorem fill_run (p n k v d : Nat) (hk : k = 1 ∨ k = 2) (s : MSt) (h9 : s.regs 9 = 1) :
    Writes ((writer% fill) p n k v d) s (patch s.mem p n k (fun i => v + i*d)) := by
  let u := execB (.li 7 d) (execB (.li 6 k) (execB (.li 5 n) (execB (.li 4 v) (execB (.li 3 p) s))))
  obtain ⟨t,c,e,h2,hn,hm⟩ := loop_run n k d hk u rfl rfl rfl h9
  refine ⟨t,seq (op (.li 3 p) s) (seq (op (.li 4 v) _) (seq (op (.li 5 n) _)
    (seq (op (.li 6 k) _) (seq (op (.li 7 d) _) ?_)))),h2,hn.trans h9.symm,hm⟩
  exact ⟨_,c,loop_ok (Sys.arg 5) (seq_ok (emit_ok _) (seq_ok (emit_ok _) (seq_ok (emit_ok _) (emit_ok _)))),e⟩

private theorem literals_run (ws : Array Nat) (j n p : Nat) (s : MSt)
    (h3 : s.regs 3 = p) (h9 : s.regs 9 = 1) :
    ∃ t, Runs ((writer% literals) ws j n) s t ∧ t.regs 2 = s.regs 2 ∧ t.regs 9 = 1 ∧
      t.regs 3 = p+n ∧ t.mem = patch s.mem p n 1 (fun i => ws[j+i]!) := by
  match n with
  | 0 =>
    rw [writer% literals.eq_1]
    refine ⟨s,nop s,rfl,h9,h3,?_⟩
    funext a; simp [patch]; omega
  | 1 =>
    rw [writer% literals.eq_2]
    refine ⟨_,seq (op (.li 4 ws[j]!) s) (seq (op (.st 3 4) _) (op (.add 3 3 9) _)),rfl,h9,?_,?_⟩
    · simp [execB,upd,h3,h9]
    · funext a; simp [execB,upd,patch,h3]; by_cases e : a = p
      · subst a; simp
      · simp [e]; omega
  | n+2 =>
    rw [writer% literals.eq_3]
    let k := (n+2)/2
    obtain ⟨u,eu,h2u,h9u,h3u,hu⟩ := literals_run ws j k p s h3 h9
    obtain ⟨t,et,h2t,h9t,h3t,ht⟩ := literals_run ws (j+k) (n+2-k) (p+k) u h3u h9u
    refine ⟨t,seq eu et,h2t.trans h2u,h9t,by dsimp [k] at *; omega,?_⟩
    rw [ht,hu]; funext a
    have : k ≤ n+2 := by unfold k; omega
    simp [patch,Nat.mod_one]; repeat' split <;> try omega
    rw [show j+k+(a-(p+k)) = j+(a-p) by omega]
termination_by n
decreasing_by all_goals omega

private theorem stub_run (p : Nat) (ws : List Nat) (s : MSt) (h9 : s.regs 9 = 1) :
    Writes ((writer% stub) p ws) s (patch s.mem p ws.length 1 (fun i => ws.toArray[i]!)) := by
  obtain ⟨t,e,h2,h9t,_,hm⟩ := literals_run ws.toArray 0 ws.length p (execB (.li 3 p) s) rfl h9
  exact ⟨t,seq (op (.li 3 p) s) e,h2,h9t.trans h9.symm,by simpa [execB] using hm⟩

private def Spec (m : Sys.Sys Unit) (f : Nat → Mem → Mem) : Prop :=
  ∀ s : MSt, s.regs 9 = 1 → Writes m s (f (s.regs 2) s.mem)

private theorem join {a b : Sys.Sys Unit} {f g : Nat → Mem → Mem}
    (ha : Spec a f) (hb : Spec b g) :
    Spec (thenBlock a b) (fun r m => g r (f r m)) := by
  intro s h9
  obtain ⟨u,eu,h2,h9u,hu⟩ := ha s h9
  obtain ⟨t,et,h2t,h9t,ht⟩ := hb u (h9u.trans h9)
  exact ⟨t,seq eu et,h2t.trans h2,h9t.trans h9u,by rw [ht,h2,hu]⟩

private theorem setCell (p v : Nat) :
    Spec ((writer% put) p v) (fun _ m => upd m p v) := fun s _ => put_run p v s

private def seg := base + 1024
private def bytes (r : Nat) := (r-seg)*4
private def sizes (r : Nat) (m : Mem) := upd (upd m (base+24) (bytes r)) (base+26) (bytes r)
local infixr:30 " >>> " => thenBlock
private theorem sizes_run : Spec
    ((writer% li) 3 seg >>> (writer% sub) 4 2 3 >>> (writer% add) 4 4 4 >>>
    (writer% add) 4 4 4 >>> (writer% li) 3 (base+24) >>> (writer% store) 3 4 >>>
    (writer% li) 3 (base+26) >>> (writer% store) 3 4) sizes := by
  intro s _
  refine ⟨_,seq (op (.li 3 seg) s) (seq (op (.sub 4 2 3) _) (seq (op (.add 4 4 4) _)
    (seq (op (.add 4 4 4) _) (seq (op (.li 3 (base+24)) _) (seq (op (.st 3 4) _)
    (seq (op (.li 3 (base+26)) _) (op (.st 3 4) _))))))),rfl,rfl,?_⟩
  simp [execB,upd,sizes,bytes,show ∀ n : Nat, n+n+(n+n) = n*4 by intro n; omega]

private def hdr (r : Nat) (m : Mem) := sizes r <|
  [(0,0x464c457f),(1,0x10102),(4,0xf30002),(5,1),(6,Rv64.RAM),(8,64),
    (13,0x380040),(14,0x400001),(16,1),(17,7),(18,0x1000),(20,Rv64.RAM),
    (22,Rv64.RAM),(28,0x1000)].foldl (fun f iv => upd f (base+iv.1) iv.2) m

private theorem hdr_run : Spec (writer% header) hdr := by
  have h :=
    join (setCell base 0x464c457f) <| join (setCell (base+1) 0x10102) <|
    join (setCell (base+4) 0xf30002) <| join (setCell (base+5) 1) <|
    join (setCell (base+6) Rv64.RAM) <| join (setCell (base+8) 64) <|
    join (setCell (base+13) 0x380040) <| join (setCell (base+14) 0x400001) <|
    join (setCell (base+16) 1) <| join (setCell (base+17) 7) <|
    join (setCell (base+18) 0x1000) <| join (setCell (base+20) Rv64.RAM) <|
    join (setCell (base+22) Rv64.RAM) <| join (setCell (base+28) 0x1000) sizes_run
  exact h

private def root := seg + 1024
private def l1 := root + 1024
private def l0 := l1 + 1024
private def uart := Sys.Mmio.UART.base * 8 / 4096
private def mega := Rv64.pteLeafRW (Rv64.BIG_PA + 0x200000)
private def small := Rv64.pteLeafRW Rv64.DATA_PA
private def tbl (m : Mem) :=
  let a := upd m (root+2) (Rv64.pteTable Rv64.L1)
  let b := upd a (root+4) (Rv64.pteLeafRWX Rv64.RAM)
  let c := upd b l1 (Rv64.pteTable Rv64.L0)
  let d := patch c (l1+2) 63 2 (fun i => mega + i*524288)
  let e := patch d l0 512 2 (fun i => small + i*1024)
  upd e (l0+2*uart) (Rv64.pteLeafRW Rv64.UART_PA)

private theorem tbl_run : Spec (writer% tables) (fun _ => tbl) := by
  have h :=
    join (setCell (root+2) (Rv64.pteTable Rv64.L1)) <|
    join (setCell (root+4) (Rv64.pteLeafRWX Rv64.RAM)) <|
    join (setCell l1 (Rv64.pteTable Rv64.L0)) <|
    join (f := fun _ m => patch m (l1+2) 63 2 (fun i => mega+i*524288))
      (fill_run (l1+2) 63 2 mega 524288 (.inr rfl)) <|
    join (f := fun _ m => patch m l0 512 2 (fun i => small+i*1024))
      (fill_run l0 512 2 small 1024 (.inr rfl)) <|
    setCell (l0+2*uart) (Rv64.pteLeafRW Rv64.UART_PA)
  exact h

private def boot := Rv64.boot (Rv64.RAM+0x800)
private def paste (p : Nat) (ws : List Nat) (m : Mem) :=
  patch m p ws.length 1 (fun i => ws.toArray[i]!)
private def clear (m : Mem) := patch m base (payload-base) 1 (fun _ => 0)
private def shell (r : Nat) (m : Mem) :=
  tbl (paste (seg+512) Rv64.handler (paste seg boot (hdr r (clear m))))

private theorem publish : Spec ((writer% li) 3 (base-1) >>> (writer% store) 3 2)
    (fun r m => upd m (base-1) r) := fun s _ =>
  ⟨_,seq (op (.li 3 (base-1)) s) (op (.st 3 2) _),rfl,rfl,rfl⟩

private theorem construct_run : Spec (writer% construct) (fun r m => upd (shell r m) (base-1) r) := by
  have h :=
    join (f := fun _ => clear) (fill_run base (payload-base) 1 0 0 (.inl rfl)) <|
    join hdr_run <| join (f := fun _ => paste seg boot) (stub_run seg boot) <|
    join (f := fun _ => paste (seg+512) Rv64.handler) (stub_run (seg+512) Rv64.handler) <|
    join tbl_run publish
  exact h

private theorem branch_run (s : MSt) (h9 : s.regs 9 = 1) :
    Writes (Sys.ifZero (Sys.arg 4) (writer% construct) (Sys.emit .skip)) s
      (if s.regs 4 = 0 then upd (shell (s.regs 2) s.mem) (base-1) (s.regs 2) else s.mem) := by
  obtain ⟨t,⟨a,c,ha,ea⟩,h2,hn,hm⟩ := construct_run s h9
  split
  · exact ⟨t,⟨_,_,branch_ok (Sys.arg 4) ha (emit_ok _),.ifz_z (by assumption) ea⟩,h2,hn,hm⟩
  · exact ⟨s,⟨_,_,branch_ok (Sys.arg 4) ha (emit_ok _),.ifz_nz (by assumption) (.asm .refl)⟩,rfl,rfl,rfl⟩

private def output (r : Nat) (m : Mem) :=
  let stale := upd m (base-1) 0
  if payload < r ∧ r ≤ payload + maxWords then upd (shell r stale) (base-1) r else stale

private theorem package_run (s : MSt) (alloc : Nat) :
    ∃ t c, Eval (Sys.gen package alloc) s t c ∧ t.regs 2 = s.regs 2 ∧
      t.mem = output (s.regs 2) s.mem := by
  obtain ⟨u,eu,h2,_,hu⟩ := put_run (base-1) 0 s
  let v := execB (.add 4 4 5) (execB (.sub 5 2 3) (execB (.li 3 (payload+maxWords))
    (execB (.sub 4 3 2) (execB (.li 3 (payload+1)) (execB (.li 9 1) u)))))
  obtain ⟨t,et,h2t,_,ht⟩ := branch_run v rfl
  have run : Runs package s t := seq eu (seq (op (.li 9 1) u) (seq (op (.li 3 (payload+1)) _)
    (seq (op (.sub 4 3 2) _) (seq (op (.li 3 (payload+maxWords)) _) (seq (op (.sub 5 2 3) _)
    (seq (op (.add 4 4 5) _) et))))))
  obtain ⟨a,c,ha,ea⟩ := run
  refine ⟨t,c,by rwa [emits_gen ha],h2t.trans h2,?_⟩
  have cond : v.regs 4 = 0 ↔ payload < s.regs 2 ∧ s.regs 2 ≤ payload + maxWords := by
    simp [v,execB,upd,h2]; omega
  simp only [ht,cond,show v.regs 2 = s.regs 2 from h2,show v.mem = _ from hu,output]

private theorem boot_fits : boot.length ≤ 512 := by decide +kernel
private theorem handler_fits : Rv64.handler.length ≤ 512 := by decide +kernel

private theorem hdr_frame (r : Nat) (m : Mem) (a : Nat) (h : a < base ∨ base+30 ≤ a) :
    hdr r m a = m a := by
  simp only [hdr,List.foldl_cons,List.foldl_nil,sizes,upd]
  repeat' first | rw [ite_eq_right (by omega)] | rfl

private theorem tbl_frame (m : Mem) (a : Nat) (h : a < root ∨ payload ≤ a) : tbl m a = m a := by
  rw [show payload = root+3072 by decide +kernel] at h
  unfold tbl l0 l1
  rw [show uart = 8 by decide +kernel]
  generalize root = p at *
  simp only [patch,upd]
  repeat' first | rw [ite_eq_right (by omega)] | rfl

private theorem paste_frame (p : Nat) (ws : List Nat) (m : Mem) (a : Nat)
    (h : a < p ∨ p+ws.length ≤ a) : paste p ws m a = m a := by
  simp only [paste,patch,Nat.mul_one,ite_eq_right (show ¬(p ≤ a ∧ a < p+ws.length ∧ (a-p)%1 = 0) by omega)]

private theorem shell_frame (r : Nat) (m : Mem) (a : Nat) (h : a < base ∨ payload ≤ a) :
    shell r m a = m a := by
  have hb := boot_fits
  have hh := handler_fits
  simp only [show payload = 5248000 from rfl,base] at h
  unfold shell
  rw [tbl_frame _ a (by change a < 5244928 ∨ 5248000 ≤ a; omega),
    paste_frame (seg+512) Rv64.handler _ a (by rw [show seg+512 = 5244416 from rfl]; omega),
    paste_frame seg boot _ a (by change a < 5243904 ∨ 5243904+boot.length ≤ a; omega),
    hdr_frame _ _ a (by unfold base; omega)]
  simp only [clear,patch,base,show payload = 5248000 from rfl]; split <;> first | rfl | omega

/-- The compiled writer always terminates. On rejection only the stale publication
is cleared. On success r2 is published and the payload and all adjacent memory survive. -/
theorem package_bounds (s : MSt) (alloc : Nat) :
    let code := compile (Sys.gen package alloc)
    ∃ t c, Steps code 0 s code.length t c ∧ t.regs 2 = s.regs 2 ∧
      (if payload < s.regs 2 ∧ s.regs 2 ≤ payload + maxWords then
        t.mem (base-1) = s.regs 2 ∧ ∀ a, a < base-1 ∨ payload ≤ a → t.mem a = s.mem a
       else t.mem = upd s.mem (base-1) 0) := by
  obtain ⟨t,c,e,h2,hm⟩ := package_run s alloc
  refine ⟨t,c,compile_run e,h2,?_⟩
  rw [hm]; unfold output; dsimp only; split
  · refine ⟨by simp [upd],?_⟩
    intro a ha
    have : base < payload := by decide
    simp only [upd,ite_eq_right (show a ≠ base-1 by omega),shell_frame _ _ a (by omega)]
  · rfl
end FormLang.Stage2.NativeElf
