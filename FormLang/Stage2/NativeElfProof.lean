import FormLang.Stage2.NativeElf
import FormLang.Stage2.SafeLink

/-! Execution of the production Sys ELF writer on arbitrary, possibly dirty memory. -/
namespace FormLang.Stage2.NativeElf
open Isa SysCodegen Backend
open scoped Backend.Rv64
-- Resolve private helpers for compositional proofs without exporting a second writer.
open Lean in
local macro "writer%" n:ident : term =>
  pure (mkIdent (Name.num `_private.FormLang.Stage2.NativeElf 0 ++ (`FormLang.Stage2.NativeElf ++ n.getId)))

private abbrev Mem := Nat → Nat
-- Keep unconditional evaluation for the rejection theorem. Only accepted
-- lengths have to fit the target arithmetic, and r2 is preserved throughout.
private def Valid (s : MSt) := payload < s.regs 2 ∧ s.regs 2 ≤ payload + maxWords

private def Runs (m : Sys.Sys Unit) (s t : MSt) : Prop :=
  ∃ a c, Emits m a ∧ Eval a s t c ∧ (Valid s → SafeLink.Run a s t) ∧ t.regs 2 = s.regs 2

private theorem seq {a b : Sys.Sys Unit} {s t u : MSt}
    (x : Runs a s t) (y : Runs b t u) :
    Runs (thenBlock a b) s u := by
  obtain ⟨_,_,ha,ea,sa,h2⟩ := x
  obtain ⟨_,_,hb,eb,sb,k2⟩ := y
  exact ⟨_,_,seq_ok ha hb,.seq ea eb,fun h => .seq (sa h) (sb (by unfold Valid; rwa [h2])),k2.trans h2⟩

private theorem op (b : Basic) (s : MSt)
    (safe : Valid s → SafeLink.SafeAt Resource.memoryEnd (.basic b) s := by intro; exact True.intro)
    (keep : ∀ t : MSt, (execB b t).regs 2 = t.regs 2 := by intro; rfl) :
    Runs (Sys.emit (.basic b)) s (execB b s) :=
  ⟨_,_,emit_ok _,.basic,fun h => .basic (safe h),keep s⟩

private theorem nop (s : MSt) : Runs (Sys.emit .skip) s s :=
  ⟨_,_,emit_ok _,.asm .refl,fun _ => .skip,rfl⟩

private def Writes (m : Sys.Sys Unit) (s : MSt) (f : Mem) : Prop :=
  ∃ t, Runs m s t ∧ t.regs 2 = s.regs 2 ∧ t.regs 9 = s.regs 9 ∧ t.mem = f

private theorem put_run (p v : Nat) (s : MSt) (hp : 0x1200 ≤ p ∧ p < Resource.memoryEnd) :
    Writes ((writer% put) p v) s (upd s.mem p v) :=
  ⟨_,seq (op (.li 3 p) s) (seq (op (.li 4 v) _) (op (.st 3 4) _ (fun _ => hp))),rfl,rfl,rfl⟩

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
    (h5 : s.regs 5 = n) (h6 : s.regs 6 = k) (h7 : s.regs 7 = d) (h9 : s.regs 9 = 1)
    (lo : 0x1200 ≤ s.regs 3) (addr : s.regs 3 + n*k ≤ Resource.memoryEnd) (value : s.regs 4 + n*d < W) :
    ∃ t, SafeLink.Run (.whilenz 5 loopBody) s t ∧ t.regs 2 = s.regs 2 ∧ t.regs 9 = 1 ∧
      t.mem = patch s.mem (s.regs 3) n k (fun i => s.regs 4 + i*d) := by
  induction n generalizing s with
  | zero =>
    refine ⟨s,.w_z h5,rfl,h9,?_⟩
    funext a; simp [patch]; omega
  | succ n ih =>
    let u := execB (.sub 5 5 9) (execB (.add 4 4 7) (execB (.add 3 3 6) (execB (.st 3 4) s)))
    rw [Nat.succ_mul] at addr value
    have store : 0x1200 ≤ s.regs 3 ∧ s.regs 3 < Resource.memoryEnd := by omega
    have inc : s.regs 3 + s.regs 6 < W := by unfold Resource.memoryEnd at addr; omega
    have step : s.regs 4 + s.regs 7 < W := by omega
    obtain ⟨t,e,h2,hn,hm⟩ := ih u (by simp [u,execB,upd,h5,h9]) h6 h7 h9
      (by change _ ≤ s.regs 3 + s.regs 6; omega)
      (by change s.regs 3 + s.regs 6 + n*k ≤ _; omega)
      (by change s.regs 4 + s.regs 7 + n*d < _; omega)
    refine ⟨t,.w_nz (by omega) (.seq (.basic store) (.seq (.basic inc)
      (.seq (.basic step) (.basic trivial)))) e,h2,hn,?_⟩
    rw [hm]
    change patch (upd s.mem (s.regs 3) (s.regs 4)) (s.regs 3 + s.regs 6) n k
      (fun i => s.regs 4 + s.regs 7 + i*d) = _
    rw [h6,h7,patch_step _ _ _ _ _ _ hk]

private theorem fill_run (p n k v d : Nat) (hk : k = 1 ∨ k = 2)
    (lo : 0x1200 ≤ p) (addr : p + n*k ≤ Resource.memoryEnd) (value : v + n*d < W) (s : MSt) (h9 : s.regs 9 = 1) :
    Writes ((writer% fill) p n k v d) s (patch s.mem p n k (fun i => v + i*d)) := by
  let u := execB (.li 7 d) (execB (.li 6 k) (execB (.li 5 n) (execB (.li 4 v) (execB (.li 3 p) s))))
  obtain ⟨t,e,h2,hn,hm⟩ := loop_run n k d hk u rfl rfl rfl h9 lo addr value
  obtain ⟨c,ev⟩ := e.eval
  refine ⟨t,seq (op (.li 3 p) s) (seq (op (.li 4 v) _) (seq (op (.li 5 n) _)
    (seq (op (.li 6 k) _) (seq (op (.li 7 d) _) ?_)))),h2,hn.trans h9.symm,hm⟩
  exact ⟨_,c,loop_ok (Sys.arg 5) (seq_ok (emit_ok _) (seq_ok (emit_ok _) (seq_ok (emit_ok _) (emit_ok _)))),
    ev,fun _ => e,h2⟩

private theorem literals_run (ws : Array Nat) (j n p : Nat) (s : MSt)
    (h3 : s.regs 3 = p) (h9 : s.regs 9 = 1) (lo : 0x1200 ≤ p) (addr : p+n ≤ Resource.memoryEnd) :
    ∃ t, Runs ((writer% literals) ws j n) s t ∧ t.regs 2 = s.regs 2 ∧ t.regs 9 = 1 ∧
      t.regs 3 = p+n ∧ t.mem = patch s.mem p n 1 (fun i => ws[j+i]!) := by
  induction n using Nat.strongRecOn generalizing j p s with
  | ind n ih =>
  match n with
  | 0 =>
    rw [writer% literals.eq_1]
    refine ⟨s,nop s,rfl,h9,h3,?_⟩
    funext a; simp [patch]; omega
  | 1 =>
    rw [writer% literals.eq_2]
    have store : 0x1200 ≤ s.regs 3 ∧ s.regs 3 < Resource.memoryEnd := by omega
    have inc : s.regs 3 + s.regs 9 < W := by unfold Resource.memoryEnd at addr; omega
    refine ⟨_,seq (op (.li 4 ws[j]!) s) (seq (op (.st 3 4) _ (fun _ => store))
      (op (.add 3 3 9) _ (fun _ => inc))),rfl,h9,?_,?_⟩
    · simp [execB,upd,h3,h9]
    · funext a; simp [execB,upd,patch,h3]; by_cases e : a = p
      · subst a; simp
      · simp [e]; omega
  | n+2 =>
    rw [writer% literals.eq_3]
    let k := (n+2)/2
    have hk : k < n+2 := by unfold k; omega
    obtain ⟨u,eu,h2u,h9u,h3u,hu⟩ := ih k hk j p s h3 h9 lo (by omega)
    obtain ⟨t,et,h2t,h9t,h3t,ht⟩ := ih (n+2-k) (by unfold k; omega)
      (j+k) (p+k) u h3u h9u (by omega) (by omega)
    refine ⟨t,seq eu et,h2t.trans h2u,h9t,by omega,?_⟩
    rw [ht,hu]; funext a
    simp [patch,Nat.mod_one]; repeat' split <;> try omega
    rw [show j+k+(a-(p+k)) = j+(a-p) by omega]

private theorem stub_run (p : Nat) (ws : List Nat) (lo : 0x1200 ≤ p) (addr : p+ws.length ≤ Resource.memoryEnd)
    (s : MSt) (h9 : s.regs 9 = 1) :
    Writes ((writer% stub) p ws) s (patch s.mem p ws.length 1 (fun i => ws.toArray[i]!)) := by
  obtain ⟨t,e,h2,h9t,_,hm⟩ := literals_run ws.toArray 0 ws.length p (execB (.li 3 p) s) rfl h9 lo addr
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

private theorem setCell (p v : Nat) (hp : 0x1200 ≤ p ∧ p < Resource.memoryEnd := by decide) :
    Spec ((writer% put) p v) (fun _ m => upd m p v) := fun s _ => put_run p v s hp

private def seg := base + 1024
private def bytes (r : Nat) := (r-seg)*4
private def sizes (r : Nat) (m : Mem) := upd (upd m (base+24) (bytes r)) (base+26) (bytes r)
local infixr:30 " >>> " => thenBlock
private theorem sizes_run : Spec
    ((writer% li) 3 seg >>> (writer% sub) 4 2 3 >>> (writer% add) 4 4 4 >>>
    (writer% add) 4 4 4 >>> (writer% li) 3 (base+24) >>> (writer% store) 3 4 >>>
    (writer% li) 3 (base+26) >>> (writer% store) 3 4) sizes := by
  intro s _
  have fits (h : Valid s) : (s.regs 2-seg)*4 < W := by
    have bound : (payload + maxWords)*4 < W := by decide
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.sub_le _ _) h.2)) bound
  refine ⟨_,seq (op (.li 3 seg) s) (seq (op (.sub 4 2 3) _) (seq (op (.add 4 4 4) _ ?_)
    (seq (op (.add 4 4 4) _ ?_) (seq (op (.li 3 (base+24)) _) (seq (op (.st 3 4) _ ?_)
    (seq (op (.li 3 (base+26)) _) (op (.st 3 4) _ ?_))))))),rfl,rfl,?_⟩
  · intro h; have := fits h; simp [SafeLink.SafeAt,execB,upd]; omega
  · intro h; have := fits h; simp [SafeLink.SafeAt,execB,upd]; omega
  · exact fun _ => (show 0x1200 ≤ base+24 ∧ base+24 < Resource.memoryEnd by decide)
  · exact fun _ => (show 0x1200 ≤ base+26 ∧ base+26 < Resource.memoryEnd by decide)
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
      (fill_run (l1+2) 63 2 mega 524288 (.inr rfl) (by decide) (by decide) (by decide)) <|
    join (f := fun _ m => patch m l0 512 2 (fun i => small+i*1024))
      (fill_run l0 512 2 small 1024 (.inr rfl) (by decide) (by decide) (by decide)) <|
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
  ⟨_,seq (op (.li 3 (base-1)) s)
    (op (.st 3 2) _ (fun _ => (show 0x1200 ≤ base-1 ∧ base-1 < Resource.memoryEnd by decide))),rfl,rfl,rfl⟩

private theorem boot_fits : boot.length ≤ 512 := by decide +kernel
private theorem handler_fits : Rv64.handler.length ≤ 512 := by decide +kernel

private theorem construct_run : Spec (writer% construct) (fun r m => upd (shell r m) (base-1) r) := by
  have h :=
    join (f := fun _ => clear) (fill_run base (payload-base) 1 0 0 (.inl rfl) (by decide) (by decide) (by decide)) <|
    join hdr_run <| join (f := fun _ => paste seg boot)
      (stub_run seg boot (by decide) (Nat.le_trans (Nat.add_le_add_left boot_fits seg) (by decide))) <|
    join (f := fun _ => paste (seg+512) Rv64.handler)
      (stub_run (seg+512) Rv64.handler (by decide) (Nat.le_trans (Nat.add_le_add_left handler_fits _) (by decide))) <|
    join tbl_run publish
  exact h

private theorem branch_run (s : MSt) (h9 : s.regs 9 = 1) :
    Writes (Sys.ifZero (Sys.arg 4) (writer% construct) (Sys.emit .skip)) s
      (if s.regs 4 = 0 then upd (shell (s.regs 2) s.mem) (base-1) (s.regs 2) else s.mem) := by
  obtain ⟨t,⟨a,c,ha,ea,sa,_⟩,h2,hn,hm⟩ := construct_run s h9
  split
  · exact ⟨t,⟨_,_,branch_ok (Sys.arg 4) ha (emit_ok _),.ifz_z (by assumption) ea,
      fun h => .ifz_z (by assumption) (sa h),h2⟩,h2,hn,hm⟩
  · exact ⟨s,⟨_,_,branch_ok (Sys.arg 4) ha (emit_ok _),.ifz_nz (by assumption) (.asm .refl),
      fun _ => .ifz_nz (by assumption) .skip,rfl⟩,rfl,rfl,rfl⟩

private def output (r : Nat) (m : Mem) :=
  let stale := upd m (base-1) 0
  if payload < r ∧ r ≤ payload + maxWords then upd (shell r stale) (base-1) r else stale

private theorem package_exec (s : MSt) (alloc : Nat) :
    ∃ t c, Eval (Sys.gen package alloc) s t c ∧ (Valid s → SafeLink.Run (Sys.gen package alloc) s t) ∧
      t.regs 2 = s.regs 2 ∧
      t.mem = output (s.regs 2) s.mem := by
  obtain ⟨u,eu,h2,_,hu⟩ := put_run (base-1) 0 s (by decide)
  let v := execB (.add 4 4 5) (execB (.sub 5 2 3) (execB (.li 3 (payload+maxWords))
    (execB (.sub 4 3 2) (execB (.li 3 (payload+1)) (execB (.li 9 1) u)))))
  obtain ⟨t,et,h2t,_,ht⟩ := branch_run v rfl
  have cond : v.regs 4 = 0 ↔ Valid s := by
    simp [Valid,v,execB,upd,h2]; omega
  have run : Runs package s t := seq eu (seq (op (.li 9 1) u) (seq (op (.li 3 (payload+1)) _)
    (seq (op (.sub 4 3 2) _) (seq (op (.li 3 (payload+maxWords)) _) (seq (op (.sub 5 2 3) _)
    (seq (op (.add 4 4 5) _ (by
      intro h
      change Valid u at h
      unfold Valid at h
      rw [h2] at h
      change v.regs 4 < W
      rw [cond.mpr h]; decide)) et))))))
  obtain ⟨a,c,ha,ea,sa,_⟩ := run
  refine ⟨t,c,by rwa [emits_gen ha],by rwa [emits_gen ha],h2t.trans h2,?_⟩
  simp only [ht,cond,Valid,show v.regs 2 = s.regs 2 from h2,show v.mem = _ from hu,output]

private theorem package_run (s : MSt) (alloc : Nat) :
    ∃ t c, Eval (Sys.gen package alloc) s t c ∧ t.regs 2 = s.regs 2 ∧
      t.mem = output (s.regs 2) s.mem := by
  obtain ⟨t,c,e,_,h2,hm⟩ := package_exec s alloc
  exact ⟨t,c,e,h2,hm⟩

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

/-! ## Serialization of the published words -/

private def readWords (m : Mem) (p n : Nat) := (List.range n).map (fun i => m (p+i))
private theorem read_split (m : Mem) (p n k : Nat) :
    readWords m p (n+k) = readWords m p n ++ readWords m (p+n) k := by
  simp [readWords,List.range_add,List.map_map,Function.comp_def,Nat.add_assoc]


private def preamble (n : Nat) :=
  [0x464c457f,0x10102,0,0,0xf30002,1,Rv64.RAM,0,64,0,0,0,0,0x380040,0x400001,0,
    1,7,0x1000,0,Rv64.RAM,0,Rv64.RAM,0,n,0,n,0,0x1000,0]

private theorem read_first (m : Mem) (r : Nat) :
    readWords (hdr r (clear m)) base 30 = preamble (bytes r) := by rfl

private theorem clear_at (m : Mem) (a : Nat) (h : base ≤ a ∧ a < base+5120) : clear m a = 0 := by
  unfold clear; rw [show payload-base = 5120 by decide +kernel]
  simp [patch,Nat.mod_one,h.1,h.2]

private theorem read_hdr (m : Mem) (r : Nat) :
    readWords (upd (shell r m) (base-1) r) base 1024 =
      preamble (bytes r) ++ List.replicate 994 0 := by
  have eq : readWords (upd (shell r m) (base-1) r) base 1024 =
      readWords (hdr r (clear m)) base 1024 := by
    unfold readWords; apply List.map_congr_left
    intro i hi
    replace hi := List.mem_range.mp hi
    simp only [upd,ite_eq_right (show base+i ≠ base-1 by unfold base; omega)]
    unfold shell
    rw [tbl_frame _ (base+i) (.inl (by unfold root seg; omega)),
      paste_frame (seg+512) _ _ (base+i) (.inl (by unfold seg; omega)),
      paste_frame seg _ _ (base+i) (.inl (by unfold seg; omega))]
  rw [eq,show 1024 = 30+994 from rfl,read_split,read_first]
  apply congrArg (List.append _)
  have h : readWords (hdr r (clear m)) (base+30) 994 = (List.range 994).map (fun _ => 0) := by
    unfold readWords; apply List.map_congr_left
    intro i hi
    replace hi := List.mem_range.mp hi
    rw [hdr_frame _ _ _ (.inr (by omega)),clear_at _ _ (by omega)]
  rw [h,List.map_const',List.length_range]

private theorem le_size (n : Nat) (hn : n < 2^32) :
    Rv64.le n 8 = Rv64.le n 4 ++ Rv64.le 0 4 := by
  have hz (k : Nat) (h : 32 ≤ k) : HShiftRight.hShiftRight n k = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) h))
  change Rv64.le n 4 ++ (List.map (fun i : Nat => ((HShiftRight.hShiftRight n (8*i)) % 256).toUInt8) [4,5,6,7]) = _
  simp only [List.map_cons,List.map_nil,hz _ (by decide : 32 ≤ 8*4),hz _ (by decide : 32 ≤ 8*5),
    hz _ (by decide : 32 ≤ 8*6),hz _ (by decide : 32 ≤ 8*7)]
  rfl

private theorem bytes_zeros (n : Nat) :
    Rv64.words32 (List.replicate n 0) = List.replicate (n*4) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold Rv64.words32 at *
    rw [List.replicate_succ,List.flatMap_cons,ih,show Rv64.le 0 4 = List.replicate 4 0 by rfl,
      List.replicate_append_replicate,Nat.succ_mul,Nat.add_comm]

private theorem elf_pre (img : ByteArray) (hn : img.size < 2^32) :
    (Rv64.elf img).data.toList =
      Rv64.words32 (preamble img.size ++ List.replicate 994 0) ++ img.data.toList := by
  unfold Rv64.elf
  simp only [ByteArray.data_append,Array.toList_append]
  rw [show ∀ a b, Rv64.words32 (a ++ b) = Rv64.words32 a ++ Rv64.words32 b from
    fun _ _ => List.flatMap_append,bytes_zeros,le_size _ hn]
  rfl

private theorem words_length (ws : List Nat) : (Rv64.words32 ws).length = ws.length * 4 := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    unfold Rv64.words32 at *
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,
      show (Rv64.le x 4).length = 4 from rfl,Nat.add_comm]

private def fixed := tbl (paste (seg+512) Rv64.handler (paste seg boot (fun _ => 0)))

/-- The fixed boot and trap stubs and Sv39 tables followed by the actual payload. -/
def bootImage (ws : List Nat) : ByteArray :=
  ⟨(Rv64.words32 (readWords fixed seg 4096 ++ ws)).toArray⟩

private theorem image_size (ws : List Nat) : (bootImage ws).size = (4096 + ws.length)*4 := by
  change (Rv64.words32 _).toArray.size = _
  rw [List.size_toArray,words_length,List.length_append]
  unfold readWords; rw [List.length_map,List.length_range]

private theorem paste_congr (p : Nat) (ws : List Nat) {m f : Mem} (a : Nat) (h : m a = f a) :
    paste p ws m a = paste p ws f a := by simp only [paste,patch,h]

private theorem tbl_congr {m f : Mem} (a : Nat) (h : m a = f a) : tbl m a = tbl f a := by
  simp only [tbl,patch,upd,h]

private theorem read_fixed (m : Mem) (r : Nat) :
    readWords (upd (shell r m) (base-1) r) seg 4096 = readWords fixed seg 4096 := by
  unfold readWords
  apply List.map_congr_left
  intro i hi
  replace hi := List.mem_range.mp hi
  simp only [upd,ite_eq_right (show seg+i ≠ base-1 by unfold seg; omega)]
  apply tbl_congr
  apply paste_congr
  apply paste_congr
  rw [hdr_frame _ _ _ (.inr (by unfold seg; omega)),clear_at _ _ (by unfold seg; omega)]

private theorem read_payload (s : MSt) (r : Nat) (ws : List Nat)
    (hw : ∀ i (h : i < ws.length), s.mem (payload+i) = ws[i]) :
    readWords (upd (shell r (upd s.mem (base-1) 0)) (base-1) r) payload ws.length = ws := by
  apply List.ext_getElem
  · simp [readWords]
  intro i _ hi
  have h : base < payload := by decide
  simp only [readWords,List.getElem_map,List.getElem_range,upd,
    ite_eq_right (show payload+i ≠ base-1 by omega),shell_frame _ _ (payload+i) (.inr (by omega)),hw i hi]

/-- The published ELF words serialize exactly as `Rv64.elf` for any accepted payload. -/
theorem package_elf (s : MSt) (alloc : Nat) (ws : List Nat)
    (hr : s.regs 2 = payload + ws.length) (hn : 0 < ws.length) (hm : ws.length ≤ maxWords)
    (hw : ∀ i (h : i < ws.length), s.mem (payload+i) = ws[i]) :
    let code := compile (Sys.gen package alloc)
    ∃ t c, Steps code 0 s code.length t c ∧ t.regs 2 = s.regs 2 ∧ t.mem (base-1) = s.regs 2 ∧
      Rv64.words32 ((List.range (s.regs 2 - base)).map fun i => t.mem (base+i)) =
        (Rv64.elf (bootImage ws)).data.toList := by
  obtain ⟨t,c,e,h2,ht⟩ := package_run s alloc
  have h : payload < s.regs 2 ∧ s.regs 2 ≤ payload + maxWords := by omega
  simp only [output,ite_eq_left h] at ht
  refine ⟨t,c,compile_run e,h2,by rw [ht]; simp [upd],?_⟩
  change Rv64.words32 (readWords t.mem base (s.regs 2-base)) = _
  have len : s.regs 2-base = 1024+(4096+ws.length) := by rw [hr,show payload = base+5120 from rfl]; omega
  have count : bytes (s.regs 2) = (bootImage ws).size := by
    rw [image_size,bytes,hr,show payload = seg+4096 from rfl]; apply congrArg (· * 4); omega
  have bound : (bootImage ws).size < 2^32 := by rw [image_size]; unfold maxWords at hm; omega
  rw [ht,len,read_split,read_hdr,show base+1024 = seg from rfl,read_split,read_fixed,
    show seg+4096 = payload from rfl,read_payload s _ ws hw,count,elf_pre _ bound]
  unfold bootImage Rv64.words32
  rw [List.flatMap_append]

/-! ## Agreement of the fixed segment with the reference flat image -/

private def putRange (a : Array Nat) (p start n : Nat) (f : Mem) :=
  (List.range' start n).foldl (fun b i => b.set! (p+i) (f i)) a

private theorem putRange_len (a : Array Nat) (p start n : Nat) (f : Mem) :
    (putRange a p start n f).toList.length = a.toList.length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold putRange at *
    rw [List.range'_1_concat,List.foldl_append,List.foldl_cons,List.foldl_nil,
      Array.toList_set!,List.length_set,ih]

private theorem putRange_get (a : Array Nat) (p start n : Nat) (f : Mem) (i : Nat)
    (h : i < (putRange a p start n f).toList.length) :
    (putRange a p start n f).toList[i] =
      if p+start ≤ i ∧ i < p+start+n then f (i-p) else a.toList[i]'(by rwa [putRange_len] at h) := by
  induction n with
  | zero => rw [ite_eq_right (by omega)]; rfl
  | succ n ih =>
    have eq : putRange a p start (n+1) f = (putRange a p start n f).set! (p+(start+n)) (f (start+n)) := by
      simp only [putRange,List.range'_1_concat,List.foldl_append,List.foldl_cons,List.foldl_nil]
    simp only [eq,Array.toList_set!,List.getElem_set,ih] at *
    split
    · subst i; rw [ite_eq_left (by omega),Nat.add_sub_cancel_left]
    · split <;> split <;> first | rfl | omega

private def skeleton :=
  (((Array.replicate 1536 0).set! 1 (Rv64.pteTable Rv64.L1)).set! 2
    (Rv64.pteLeafRWX Rv64.RAM)).set! 512 (Rv64.pteTable Rv64.L0)
private def dataPTE (i : Nat) :=
  Rv64.pteLeafRW (if i = uart then Rv64.UART_PA else Rv64.DATA_PA + 4096*i)
private def megaPTE (i : Nat) := Rv64.pteLeafRW (Rv64.BIG_PA + 0x200000*i)

private theorem tables_eq : Rv64.pageTables =
    putRange (putRange skeleton 1024 0 512 dataPTE) 512 1 63 megaPTE := by
  unfold Rv64.pageTables
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl]
  rfl

private theorem tables_len : Rv64.pageTables.toList.length = 1536 := by
  rw [tables_eq,putRange_len,putRange_len]
  simp only [skeleton,Array.toList_set!,List.length_set,Array.toList_replicate,List.length_replicate]

private def pte (i : Nat) :=
  if 513 ≤ i ∧ i < 576 then megaPTE (i-512) else
  if 1024 ≤ i ∧ i < 1536 then dataPTE (i-1024) else
  if 512 = i then Rv64.pteTable Rv64.L0 else
  if 2 = i then Rv64.pteLeafRWX Rv64.RAM else
  if 1 = i then Rv64.pteTable Rv64.L1 else 0

private theorem tables_list : Rv64.pageTables.toList = (List.range 1536).map pte := by
  apply List.ext_getElem
  · rw [tables_len,List.length_map,List.length_range]
  intro i hi _
  simp only [List.getElem_map,List.getElem_range,tables_eq,putRange_get,skeleton,
    Array.toList_set!,List.getElem_set,Array.toList_replicate,List.getElem_replicate]
  rfl

private theorem leaf_add (p i : Nat) :
    Rv64.pteLeafRW (p + 4096*i) = Rv64.pteLeafRW p + i*1024 := by
  unfold Rv64.pteLeafRW
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by decide : 0xc7 < 2^10),
      ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 0xc7 < 2^10),
      Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  omega

private theorem pte_eq (i : Nat) : pte i =
    (if i = 1032 then Rv64.pteLeafRW Rv64.UART_PA else
    if 1024 ≤ i ∧ i < 1536 then small+(i-1024)*1024 else
    if 513 ≤ i ∧ i < 576 then mega+(i-513)*524288 else
    if 512 = i then Rv64.pteTable Rv64.L0 else
    if 2 = i then Rv64.pteLeafRWX Rv64.RAM else
    if 1 = i then Rv64.pteTable Rv64.L1 else 0) := by
  unfold pte
  by_cases hm : 513 ≤ i ∧ i < 576
  · rw [ite_eq_left hm,ite_eq_right (show i ≠ 1032 by omega),
      ite_eq_right (show ¬(1024 ≤ i ∧ i < 1536) by omega),ite_eq_left hm]
    unfold megaPTE mega
    rw [show Rv64.BIG_PA + 0x200000*(i-512) = Rv64.BIG_PA + 0x200000 + 4096*(512*(i-513)) by omega,
      leaf_add]; omega
  rw [ite_eq_right hm]
  by_cases hd : 1024 ≤ i ∧ i < 1536
  · rw [ite_eq_left hd,ite_eq_left hd]
    unfold dataPTE small; rw [show uart = 8 by decide +kernel]
    simp only [show i-1024 = 8 ↔ i = 1032 by omega]; split
    · rfl
    · exact leaf_add _ _
  rw [ite_eq_right hd,ite_eq_right (show i ≠ 1032 by omega),ite_eq_right hd,ite_eq_right hm]

private theorem pte_bound (i : Nat) : pte i < 2^32 := by
  rw [pte_eq]
  simp only [show small = 537133255 by decide +kernel,show mega = 545784007 by decide +kernel]
  repeat' split
  all_goals first | decide +kernel | omega

private theorem tbl_lo (i : Nat) : tbl (fun _ => 0) (root + i*2) = pte i := by
  rw [pte_eq]
  unfold tbl l0 l1
  rw [show uart = 8 by decide +kernel]
  generalize root = p
  simp only [upd,patch]
  have e1 : p+i*2 = p+1024+1024+2*8 ↔ i = 1032 := by omega
  have e2 : (p+1024+1024 ≤ p+i*2 ∧ p+i*2 < p+1024+1024+512*2 ∧
    (p+i*2-(p+1024+1024))%2 = 0) ↔ 1024 ≤ i ∧ i < 1536 := by omega
  have e3 : (p+1024+2 ≤ p+i*2 ∧ p+i*2 < p+1024+2+63*2 ∧
    (p+i*2-(p+1024+2))%2 = 0) ↔ 513 ≤ i ∧ i < 576 := by omega
  simp only [e1,e2,e3,show (p+i*2-(p+1024+1024))/2 = i-1024 by omega,
    show (p+i*2-(p+1024+2))/2 = i-513 by omega,show p+i*2 = p+1024 ↔ 512 = i by omega,
    show p+i*2 = p+4 ↔ 2 = i by omega,show p+i*2 = p+2 ↔ 1 = i by omega]

private theorem tbl_hi (i : Nat) : tbl (fun _ => 0) (root+i*2+1) = 0 := by
  unfold tbl l0 l1
  rw [show uart = 8 by decide +kernel]
  generalize root = p
  simp only [patch,upd]
  repeat' first | rw [ite_eq_right (by omega)] | rfl

private theorem fixed_table (a : Nat) (h : root ≤ a) : fixed a = tbl (fun _ => 0) a := by
  apply tbl_congr
  have hb := boot_fits
  have hh := handler_fits
  unfold root at h
  generalize seg = p at *
  rw [paste_frame (p+512) Rv64.handler _ a (.inr (by omega)),
    paste_frame p boot _ a (.inr (by omega))]

private theorem read_pair (i : Nat) :
    Rv64.words32 (readWords fixed (root+i*2) 2) = Rv64.le (pte i) 8 := by
  rw [le_size _ (pte_bound i)]
  change Rv64.words32 [fixed (root+i*2),fixed (root+i*2+1)] = _
  rw [fixed_table _ (by omega),fixed_table _ (by omega),tbl_lo,tbl_hi]
  simp only [Rv64.words32,List.flatMap_cons,List.flatMap_nil,List.append_nil]

private theorem read_pairs (n : Nat) : Rv64.words32 (readWords fixed root (n*2)) =
    ((List.range n).map pte).flatMap (Rv64.le · 8) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul,read_split,List.range_succ,List.map_append,List.flatMap_append]
    unfold Rv64.words32 at *
    rw [List.flatMap_append,ih]
    simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [← read_pair]; rfl

private theorem read_stub (p : Nat) (ws : List Nat) (h : ws.length ≤ 512)
    (e : ∀ i, i < 512 → fixed (p+i) = paste p ws (fun _ => 0) (p+i)) :
    readWords fixed p 512 = ws ++ List.replicate (512-ws.length) 0 := by
  have eq : readWords fixed p ws.length = ws := by
    apply List.ext_getElem
    · simp [readWords]
    intro i _ hi
    simp only [readWords,List.getElem_map,List.getElem_range]
    rw [e i (by omega)]
    simp only [paste,patch,Nat.mul_one,Nat.add_lt_add_iff_left,
      Nat.add_sub_cancel_left,Nat.div_one,Nat.mod_one,hi,ite_true,and_true,Nat.le_add_right]
    rw [getElem!_pos _ _ (by simpa using hi),List.getElem_toArray]
  have tail : readWords fixed (p+ws.length) (512-ws.length) = List.replicate (512-ws.length) 0 := by
    apply List.ext_getElem
    · simp [readWords]
    intro i hi _
    simp only [readWords,List.length_map,List.length_range] at hi
    simp only [readWords,List.getElem_map,List.getElem_range,List.getElem_replicate,Nat.add_assoc]
    rw [e _ (by omega),paste_frame _ _ _ _ (.inr (by omega))]
  exact (congrArg (readWords fixed p) (Nat.add_sub_of_le h).symm).trans
    ((read_split ..).trans (by rw [eq,tail]))

private theorem read_boot : readWords fixed seg 512 = boot ++ List.replicate (512-boot.length) 0 := by
  apply read_stub _ _ boot_fits
  intro i h
  unfold fixed
  rw [tbl_frame _ _ (.inl (by unfold root; omega)),paste_frame _ _ _ _ (.inl (by omega))]

private theorem read_handler : readWords fixed (seg+512) 512 =
    Rv64.handler ++ List.replicate (512-Rv64.handler.length) 0 := by
  apply read_stub _ _ handler_fits
  intro i h
  unfold fixed
  rw [tbl_frame _ _ (.inl (by unfold root; omega))]
  apply paste_congr
  have hb := boot_fits
  generalize seg = p
  rw [paste_frame _ _ _ _ (.inr (by omega))]

private def padded (ws : List Nat) :=
  Rv64.words32 ws ++ List.replicate (2048-(Rv64.words32 ws).length) 0

private theorem words_append (xs ys : List Nat) :
    Rv64.words32 (xs ++ ys) = Rv64.words32 xs ++ Rv64.words32 ys := List.flatMap_append

private theorem words_pad (ws : List Nat) :
    Rv64.words32 (ws ++ List.replicate (512-ws.length) 0) = padded ws := by
  rw [words_append,bytes_zeros,padded,words_length,Nat.sub_mul]

private def tableBytes := Rv64.pageTables.toList.flatMap (Rv64.le · 8)

private theorem fixed_bytes : Rv64.words32 (readWords fixed seg 4096) =
    padded boot ++ padded Rv64.handler ++ tableBytes := by
  rw [show 4096 = 1024+1536*2 from rfl,read_split,words_append,show seg+1024 = root from rfl,
    read_pairs,← tables_list,show 1024 = 512+512 from rfl,read_split,read_boot,read_handler,
    words_append,words_pad,words_pad]
  rfl

private def copyBytes (a : Array UInt8) (off : Nat) (bs : List UInt8) (j : Nat := 0) :=
  (bs.zipIdx j).foldl (fun b (x,i) => b.set! (off+i) x) a

private theorem copy_spec (a : Array UInt8) (off : Nat) (bs : List UInt8) (j : Nat)
    (pre : List UInt8) (n : Nat) (len : pre.length = off+j)
    (ha : a.toList = pre ++ List.replicate (bs.length+n) 0) :
    (copyBytes a off bs j).toList = pre ++ bs ++ List.replicate n 0 := by
  induction bs generalizing a j pre with
  | nil => simpa [copyBytes] using ha
  | cons x xs ih =>
    unfold copyBytes
    rw [List.zipIdx_cons,List.foldl_cons]
    have step : (a.set! (off+j) x).toList = (pre ++ [x]) ++ List.replicate (xs.length+n) 0 := by
      rw [Array.toList_set!,ha,List.set_append_right _ _ (by omega),len,Nat.sub_self,
        List.length_cons,Nat.succ_add,List.replicate_succ]
      simp
    simpa [copyBytes] using ih _ (j+1) (pre ++ [x]) (by simp [len,Nat.add_assoc]) step

private theorem copy_stub (a : Array UInt8) (off : Nat) (ws : List Nat) (pre : List UInt8)
    (n : Nat) (len : pre.length = off) (hw : ws.length ≤ 512)
    (ha : a.toList = pre ++ List.replicate (2048+n) 0) :
    (copyBytes a off (Rv64.words32 ws)).toList = pre ++ padded ws ++ List.replicate n 0 := by
  have bound : (Rv64.words32 ws).length ≤ 2048 := by rw [words_length]; omega
  rw [copy_spec _ _ _ 0 pre (2048-(Rv64.words32 ws).length+n) len (by
    rw [show (Rv64.words32 ws).length + (2048-(Rv64.words32 ws).length+n) = 2048+n by omega,ha])]
  rw [padded,List.append_assoc,List.append_assoc,List.append_assoc,List.replicate_append_replicate]

private theorem table_len : tableBytes.length = 12288 := by
  have eq (l : List Nat) : (l.flatMap (Rv64.le · 8)).length = l.length * 8 := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,
        show (Rv64.le x 8).length = 8 from rfl,Nat.add_comm]
  rw [tableBytes,eq,tables_len]

private theorem padded_len (ws : List Nat) (hw : ws.length ≤ 512) : (padded ws).length = 2048 := by
  rw [padded,List.length_append,List.length_replicate,words_length]; omega

private def reference := copyBytes (copyBytes (copyBytes (Array.replicate 16384 0) 0
  (Rv64.words32 boot)) 2048 (Rv64.words32 Rv64.handler)) 4096 tableBytes

private theorem reference_eq : reference.toList = Rv64.words32 (readWords fixed seg 4096) := by
  have first := copy_stub (Array.replicate 16384 0) 0 boot [] 14336 rfl boot_fits
    (by rw [Array.toList_replicate,List.nil_append])
  rw [List.nil_append] at first
  have second := copy_stub _ 2048 Rv64.handler (padded boot) 12288 (padded_len _ boot_fits) handler_fits first
  have len : (padded boot ++ padded Rv64.handler).length = 4096 := by
    rw [List.length_append,padded_len _ boot_fits,padded_len _ handler_fits]
  rw [fixed_bytes,reference,copy_spec _ _ _ 0 _ 0 len (by rw [table_len]; exact second),
    List.replicate_zero,List.append_nil]

/-- Relocation success and the packager limit suffice for the reference image to
succeed, with precisely the bytes used by `package_elf`. -/
theorem image_eq (C : List Instr) (ws : List Nat) (hw : Rv64.Reloc.words C = .ok ws)
    (hm : ws.length ≤ maxWords) : Rv64.image C = .ok (bootImage ws) := by
  have hb : ¬(Rv64.boot (Rv64.RAM+0x800)).length*4 > 0x800 := by
    change ¬boot.length*4 > 2048; have := boot_fits; omega
  have hh : ¬Rv64.handler.length*4 > 0x800 := by have := handler_fits; omega
  have hp : ¬(Rv64.words32 ws).length > 0xec000 := by rw [words_length]; unfold maxWords at hm; omega
  have e : reference ++ (Rv64.words32 ws).toArray = (bootImage ws).data := by
    apply Array.toList_inj.mp
    rw [Array.toList_append,reference_eq,List.toList_toArray,bootImage,words_append]
  simp only [Rv64.image,hw,bind,Except.bind,hb,hh,hp,↓reduceIte,pure,Except.pure]
  change Except.ok (ε := String) (ByteArray.mk (reference ++ (Rv64.words32 ws).toArray)) = _
  rw [e]
end FormLang.Stage2.NativeElf
