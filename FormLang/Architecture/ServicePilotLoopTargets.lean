import FormLang.Architecture.ServicePilotGdtAll

/-! Store targets of the `_start` IDT writer loop and the `.controller` head
zeroing loops, derived by executing decoded pilot bytes (closing the
"pinned by bytes, not executed" gap of `ServicePilotGdtAll`).

Machine (`St`): `pc`, registers `r` (0 RAX, 1 RCX, 2 RDX, 4 RSP, 6 RSI, 7 RDI),
`df`, word memory `mem` (slot `a / 8`, as in `ServicePilotStubScan.commit`) and
a store log `log` of `(byte address, new slot value)`, so that
`mem = commit mem₀ log` (`Ext`). Byte stores (`wr`) update the slot of each
byte. `fetch` decodes the real `pilot` bytes at a VA (.text VA = file + 0xff000,
.controller VA = file + 0x105000) with `dec`; `step` executes; `run n` is `n`
steps. Only the encodings on these paths are decoded, all else is `none`
(stuck). CALL/RET use an aligned 8-byte slot and fault (`pc := 0`) if RSP is
misaligned; the runs below show RSP is aligned, so this restriction is not used.

Results, for every starting state:
* `start_idt`: from VA 0x100053 (`MOV ESP,0x10cf50` .. `LTR`, TSS patch,
  then the IDT setup) 392 projected steps reach the `LIDT` at 0x1000c1, with
  RDI = 0x102820. After the 8-step prefix (`prefix_run`: RSP = 0x10cf50) every
  logged store has its byte address in `[0x102000,0x102210)`,
  `[0x102800,0x102820)` (the writer's 4·35 two-byte stores: 33 gates, the
  LOOP runs exactly 32 times from ECX = 32, then 2 gates at 0x102800) or the
  return slot `[0x10cf48,0x10cf50)` of the 35 CALLs (`idtG`).
* `ctrl_head`: from VA 0x11d000 (`CLI; CLD; XOR EAX,EAX` then the two
  `REP STOSQ`), 0xc00 + 0x16c0 + 9 steps reach 0x11d01e, with all stores in
  `[0x107000,0x10d000) ∪ [0x111000,0x11c600)` (`ctrlG`).
* `start_idt_gdt`, `ctrl_head_gdt`: composed with `ServicePilotGdtAll.region_keeps`,
  `ImageGdt` of the word memory is preserved over both loops.

Gaps: `LTR` is modeled without its memory effect (the CPU sets the busy bit
in the TSS descriptor at 0x10109d, inside the GDT word 0x101098, as
`ServicePilotGdtStable.tss_keeps` covers); the prefix's TSS patch stores
are tracked separately by `tssG` and included in `start_idt_gdt`; the
model has no interrupts/NMI (IF = 0 after `CLI` at 0x100010/0x11d000), no
paging/faults on stores, and reaching 0x100053 from `_start`
(LGDT, CR writes, far JMP) is not executed. LODS's value and RAX/RDX contents
are modeled but do not affect any store address or control flow. -/
namespace FormLang.Architecture.ServicePilotLoopTargets
open ServicePilotIretFields (bytesAt)
open ServicePilotWitnessElf (pilot pilotView)
open ServicePilotGdtStable (ImageGdt gdtHi)
open ServicePilotStubScan (commit)

/-! ## Decoding -/

inductive Op
  | movImm (d v : Nat)
  | movImm16 (d v : Nat)
  | stAbs (w : Nat) (hi : Bool) (a : Nat)
  | shr (d k : Nat)
  | ltr | cli | cld
  | xor32 (d : Nat)
  | lods
  | call (t : Nat)
  | loop (t : Nat)
  | stInd (disp src : Nat)
  | stIndImm (disp v : Nat)
  | addImm (d k : Nat)
  | ret
  | repStosq
  deriving DecidableEq, Repr

def le32 (a b c d : Nat) : Nat := a + 256 * (b + 256 * (c + 256 * d))

/-- Decode one instruction at VA `pc`: `(op, length)`. -/
def dec (pc : Nat) : List Nat → Option (Op × Nat)
  | 0x66 :: 0x89 :: 0x04 :: 0x25 :: a0 :: a1 :: a2 :: a3 :: _ =>
    some (.stAbs 2 false (le32 a0 a1 a2 a3), 8)
  | 0x88 :: 0x04 :: 0x25 :: a0 :: a1 :: a2 :: a3 :: _ => some (.stAbs 1 false (le32 a0 a1 a2 a3), 7)
  | 0x88 :: 0x24 :: 0x25 :: a0 :: a1 :: a2 :: a3 :: _ => some (.stAbs 1 true (le32 a0 a1 a2 a3), 7)
  | 0x66 :: 0x89 :: m :: d :: _ =>
    if m / 64 = 0 ∧ m % 8 = 7 then some (.stInd 0 (m / 8 % 8), 3)
    else if m / 64 = 1 ∧ m % 8 = 7 ∧ d < 128 then some (.stInd d (m / 8 % 8), 4) else none
  | 0x66 :: 0xc7 :: 0x47 :: d :: i0 :: i1 :: _ =>
    if d < 128 then some (.stIndImm d (i0 + 256 * i1), 6) else none
  | 0x66 :: b :: i0 :: i1 :: _ =>
    if 0xb8 ≤ b ∧ b < 0xc0 then some (.movImm16 (b - 0xb8) (i0 + 256 * i1), 4) else none
  | 0xc1 :: m :: k :: _ =>
    if m / 64 = 3 ∧ m / 8 % 8 = 5 ∧ k < 32 then some (.shr (m % 8) k, 3) else none
  | 0x0f :: 0x00 :: 0xd8 :: _ => some (.ltr, 3)
  | 0xfa :: _ => some (.cli, 1)
  | 0xfc :: _ => some (.cld, 1)
  | 0x31 :: 0xc0 :: _ => some (.xor32 0, 2)
  | 0xad :: _ => some (.lods, 1)
  | 0xe8 :: r0 :: r1 :: r2 :: r3 :: _ =>
    if r3 = 0 then some (.call (pc + 5 + le32 r0 r1 r2 r3), 5) else none
  | 0xe2 :: r :: _ => some (.loop (if r < 128 then pc + 2 + r else pc + 2 + r - 256), 2)
  | 0x48 :: 0x83 :: m :: k :: _ =>
    if m / 64 = 3 ∧ m / 8 % 8 = 0 ∧ k < 128 then some (.addImm (m % 8) k, 4) else none
  | 0xc3 :: _ => some (.ret, 1)
  | 0xf3 :: 0x48 :: 0xab :: _ => some (.repStosq, 3)
  | b :: v0 :: v1 :: v2 :: v3 :: _ =>
    if 0xb8 ≤ b ∧ b < 0xc0 then some (.movImm (b - 0xb8) (le32 v0 v1 v2 v3), 5) else none
  | _ => none

def fileOf (pc : Nat) : Nat := if 0x11d000 ≤ pc then pc - 0x105000 else pc - 0xff000

def fetch (pc : Nat) : Option (Op × Nat) := dec pc (bytesAt (fileOf pc) (fileOf pc + 8))

/-- Every instruction executed below, decoded from the image. -/
def table : List (Nat × Op × Nat) :=
  [(0x100053, .movImm 4 0x10cf50, 5), (0x100058, .movImm 0 0x1010c0, 5),
   (0x10005d, .stAbs 2 false 0x10109a, 8), (0x100065, .shr 0 16, 3),
   (0x100068, .stAbs 1 false 0x10109c, 7), (0x10006f, .stAbs 1 true 0x10109f, 7),
   (0x100076, .movImm16 0 0x28, 4), (0x10007a, .ltr, 3),
   (0x10007d, .movImm 7 0x102000, 5), (0x100082, .movImm 6 0x100740, 5),
   (0x100087, .movImm 1 0x20, 5), (0x10008c, .lods, 1), (0x10008d, .movImm 2 0x8e00, 5),
   (0x100092, .call 0x100125, 5), (0x100097, .loop 0x10008c, 2),
   (0x100099, .movImm 0 0x100223, 5), (0x10009e, .call 0x100125, 5),
   (0x1000a3, .movImm 7 0x102800, 5), (0x1000a8, .movImm 0 0x100229, 5),
   (0x1000ad, .movImm 2 0xee00, 5), (0x1000b2, .call 0x100125, 5),
   (0x1000b7, .movImm 0 0x100232, 5), (0x1000bc, .call 0x100125, 5),
   (0x100125, .stInd 0 0, 3), (0x100128, .stIndImm 2 8, 6), (0x10012e, .stInd 4 2, 4),
   (0x100132, .shr 0 16, 3), (0x100135, .stInd 6 0, 4), (0x100139, .addImm 7 16, 4),
   (0x10013d, .ret, 1),
   (0x11d000, .cli, 1), (0x11d001, .cld, 1), (0x11d002, .xor32 0, 2),
   (0x11d004, .movImm 7 0x107000, 5), (0x11d009, .movImm 1 0xc00, 5), (0x11d00e, .repStosq, 3),
   (0x11d011, .movImm 7 0x111000, 5), (0x11d016, .movImm 1 0x16c0, 5), (0x11d01b, .repStosq, 3)]

theorem table_ok : table.all (fun e => fetch e.1 == some e.2) = true := by
  simp only [table, fetch, fileOf, bytesAt, pilotView.extract]
  decide +kernel

theorem fetch_of {pc : Nat} {e : Op × Nat} (h : (pc, e) ∈ table) : fetch pc = some e := by
  have := List.all_eq_true.mp table_ok _ h
  simpa using this

/-! ## Semantics -/

@[irreducible] def M : Nat := 18446744073709551616

theorem M_eq : M = 18446744073709551616 := by unfold M; rfl

structure St where
  pc : Nat
  r : Nat → Nat
  df : Bool
  mem : Nat → Nat
  log : List (Nat × Nat)

def setR (r : Nat → Nat) (i v : Nat) : Nat → Nat := fun j => if j = i then v else r j

def byte (m : Nat → Nat) (a : Nat) : Nat := m (a / 8) / 256 ^ (a % 8) % 256
def setByte (v j b : Nat) : Nat := v - v / 256 ^ j % 256 * 256 ^ j + b * 256 ^ j

def wrByte (a b : Nat) (s : St) : St :=
  let nv := setByte (s.mem (a / 8)) (a % 8) b
  { s with mem := Sys.X86Trap.upd s.mem (a / 8) nv, log := s.log ++ [(a, nv)] }

def wr : Nat → Nat → Nat → St → St
  | 0, _, _, s => s
  | w + 1, a, v, s => wr w (a + 1) (v / 256) (wrByte a (v % 256) s)

def rd : Nat → (Nat → Nat) → Nat → Nat
  | 0, _, _ => 0
  | n + 1, m, a => byte m a + 256 * rd n m (a + 1)

def pushRet (s : St) (t p v : Nat) : St :=
  { pc := t, r := setR s.r 4 p, df := s.df, mem := Sys.X86Trap.upd s.mem (p / 8) v,
    log := s.log ++ [(p, v)] }

def exec (op : Op) (len : Nat) (s : St) : St :=
  let nx := s.pc + len
  match op with
  | .movImm d v => { s with pc := nx, r := setR s.r d v }
  | .movImm16 d v => { s with pc := nx, r := setR s.r d (s.r d - s.r d % 65536 + v) }
  | .stAbs w hi a =>
    { wr w a (if hi then s.r 0 / 256 % 256 else s.r 0 % 256 ^ w) s with pc := nx }
  | .shr d k => { s with pc := nx, r := setR s.r d (s.r d % 4294967296 / 2 ^ k) }
  | .ltr => { s with pc := nx }
  | .cli => { s with pc := nx }
  | .cld => { s with pc := nx, df := false }
  | .xor32 d => { s with pc := nx, r := setR s.r d 0 }
  | .lods =>
    let si := (s.r 6 + (if s.df then M - 4 else 4)) % M
    { s with pc := nx, r := setR (setR s.r 0 (rd 4 s.mem (s.r 6))) 6 si }
  | .call t =>
    let p := (s.r 4 + M - 8) % M
    if p % 8 = 0 then pushRet s t p nx else { s with pc := 0 }
  | .loop t =>
    let c := (s.r 1 + M - 1) % M
    { s with pc := if c = 0 then nx else t, r := setR s.r 1 c }
  | .stInd disp src => { wr 2 ((s.r 7 + disp) % M) (s.r src % 65536) s with pc := nx }
  | .stIndImm disp v => { wr 2 ((s.r 7 + disp) % M) v s with pc := nx }
  | .addImm d k => { s with pc := nx, r := setR s.r d ((s.r d + k) % M) }
  | .ret =>
    if s.r 4 % 8 = 0 then { s with pc := s.mem (s.r 4 / 8), r := setR s.r 4 ((s.r 4 + 8) % M) }
    else { s with pc := 0 }
  | .repStosq =>
    if s.r 1 = 0 then { s with pc := nx }
    else
      let u := wr 8 (s.r 7) (s.r 0) s
      let di := (s.r 7 + (if s.df then M - 8 else 8)) % M
      { u with r := setR (setR s.r 7 di) 1 (s.r 1 - 1) }

def step (s : St) : St :=
  match fetch s.pc with
  | some (op, len) => exec op len s
  | none => s

def run : Nat → St → St
  | 0, s => s
  | n + 1, s => run n (step s)

theorem run_add (a b : Nat) (s : St) : run (a + b) s = run b (run a s) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih => rw [Nat.add_right_comm]; exact ih _

theorem run_one (s : St) : run 1 s = step s := rfl

theorem step_of {s : St} {op : Op} {len : Nat} (h : (s.pc, op, len) ∈ table) :
    step s = exec op len s := by
  simp [step, fetch_of h]

/-! ## Store log as a word-memory commit -/

/-- `t` extends `s` by stores `X` whose byte addresses satisfy `G`, and
`t.mem = commit s.mem X`. -/
def Ext (G : Nat → Prop) (s t : St) : Prop :=
  ∃ X, t.log = s.log ++ X ∧ t.mem = commit s.mem X ∧ ∀ p ∈ X, G p.1

theorem commit_append (m : Nat → Nat) (X Y : List (Nat × Nat)) :
    commit m (X ++ Y) = commit (commit m X) Y := by
  induction X generalizing m with
  | nil => rfl
  | cons p X ih => obtain ⟨a, v⟩ := p; exact ih _

theorem Ext.refl (G : Nat → Prop) (s : St) : Ext G s s := ⟨[], by simp, rfl, by simp⟩

theorem Ext.of_eq {G : Nat → Prop} {s t : St} (hl : t.log = s.log) (hm : t.mem = s.mem) :
    Ext G s t := ⟨[], by simp [hl], hm, by simp⟩

theorem Ext.trans {G : Nat → Prop} {s t u : St} (a : Ext G s t) (b : Ext G t u) : Ext G s u := by
  obtain ⟨X, hl, hm, hg⟩ := a
  obtain ⟨Y, hl', hm', hg'⟩ := b
  refine ⟨X ++ Y, by rw [hl', hl, List.append_assoc], by rw [hm', hm, commit_append], ?_⟩
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact hg p h
  · exact hg' p h

theorem Ext.mono {G H : Nat → Prop} {s t : St} (a : Ext G s t) (h : ∀ x, G x → H x) :
    Ext H s t := by
  obtain ⟨X, hl, hm, hg⟩ := a
  exact ⟨X, hl, hm, fun p hp => h _ (hg p hp)⟩

theorem Ext.frame {G : Nat → Prop} {s t : St} (a : Ext G s t) {q : Nat}
    (h : ∀ x, G x → x / 8 ≠ q) : t.mem q = s.mem q := by
  obtain ⟨X, -, hm, hg⟩ := a
  rw [hm]
  clear hm
  induction X generalizing s with
  | nil => rfl
  | cons p X ih =>
    obtain ⟨a, v⟩ := p
    show commit (Sys.X86Trap.upd s.mem (a / 8) v) X q = s.mem q
    have := ih (s := { s with mem := Sys.X86Trap.upd s.mem (a / 8) v })
      (fun p hp => hg p (by simp [hp]))
    rw [this]
    have ne := h a (hg (a, v) (by simp))
    simp [Sys.X86Trap.upd, Ne.symm ne]

theorem wrByte_ext {G : Nat → Prop} (a b : Nat) (s : St) (h : G a) : Ext G s (wrByte a b s) :=
  ⟨[(a, _)], rfl, rfl, by simpa using h⟩

theorem wr_ext {G : Nat → Prop} : ∀ (w a v : Nat) (s : St), (∀ i, i < w → G (a + i)) →
    Ext G s (wr w a v s)
  | 0, _, _, s, _ => Ext.refl G s
  | w + 1, a, v, s, h =>
    (wrByte_ext a _ s (by simpa using h 0 (by omega))).trans
      (wr_ext w (a + 1) _ _ fun i hi => by rw [Nat.add_assoc, Nat.add_comm 1]; exact h _ (by omega))

theorem wr_fields : ∀ (w a v : Nat) (s : St),
    (wr w a v s).pc = s.pc ∧ (wr w a v s).r = s.r ∧ (wr w a v s).df = s.df
  | 0, _, _, _ => ⟨rfl, rfl, rfl⟩
  | w + 1, a, v, s => wr_fields w (a + 1) (v / 256) (wrByte a (v % 256) s)

@[simp] theorem wr_pc (w a v : Nat) (s : St) : (wr w a v s).pc = s.pc := (wr_fields w a v s).1
@[simp] theorem wr_r (w a v : Nat) (s : St) : (wr w a v s).r = s.r := (wr_fields w a v s).2.1
@[simp] theorem wr_df (w a v : Nat) (s : St) : (wr w a v s).df = s.df := (wr_fields w a v s).2.2

attribute [irreducible] wr

@[simp] theorem setR_same (r : Nat → Nat) (i v : Nat) : setR r i v i = v := by simp [setR]
theorem setR_ne (r : Nat → Nat) {i j : Nat} (v : Nat) (h : j ≠ i) : setR r i v j = r j := by
  simp [setR, h]

/-! ## The IDT writer (VA 0x100125) -/

theorem run_succ_of {s : St} {op : Op} {len n : Nat} (h : (s.pc, op, len) ∈ table) :
    run (n + 1) s = run n (exec op len s) := by
  rw [Nat.add_comm, run_add, run_one, step_of h]

/-! ## Per-instruction effects -/

/-- The effect on `pc`, registers and `df`. -/
structure Eff (t : St) (pc : Nat) (r : Nat → Nat) (df : Bool) : Prop where
  pc : t.pc = pc
  r : t.r = r
  df : t.df = df

theorem x_none {G : Nat → Prop} {s t : St} (hl : t.log = s.log) (hm : t.mem = s.mem) :
    Ext G s t := Ext.of_eq hl hm

theorem x_movImm (d v len : Nat) (s : St) :
    Eff (exec (.movImm d v) len s) (s.pc + len) (setR s.r d v) s.df ∧
    ∀ G, Ext G s (exec (.movImm d v) len s) := ⟨⟨rfl, rfl, rfl⟩, fun _ => x_none rfl rfl⟩
theorem x_movImm16 (d v len : Nat) (s : St) :
    Eff (exec (.movImm16 d v) len s) (s.pc + len) (setR s.r d (s.r d - s.r d % 65536 + v)) s.df ∧
    ∀ G, Ext G s (exec (.movImm16 d v) len s) := ⟨⟨rfl, rfl, rfl⟩, fun _ => x_none rfl rfl⟩
theorem x_shr (d k len : Nat) (s : St) :
    Eff (exec (.shr d k) len s) (s.pc + len) (setR s.r d (s.r d % 4294967296 / 2 ^ k)) s.df ∧
    ∀ G, Ext G s (exec (.shr d k) len s) := ⟨⟨rfl, rfl, rfl⟩, fun _ => x_none rfl rfl⟩
theorem x_ltr (len : Nat) (s : St) :
    Eff (exec .ltr len s) (s.pc + len) s.r s.df ∧ ∀ G, Ext G s (exec .ltr len s) :=
  ⟨⟨rfl, rfl, rfl⟩, fun _ => x_none rfl rfl⟩
theorem x_cli (len : Nat) (s : St) :
    Eff (exec .cli len s) (s.pc + len) s.r s.df ∧ ∀ G, Ext G s (exec .cli len s) :=
  ⟨⟨rfl, rfl, rfl⟩, fun _ => x_none rfl rfl⟩
theorem x_cld (len : Nat) (s : St) :
    Eff (exec .cld len s) (s.pc + len) s.r false ∧ ∀ G, Ext G s (exec .cld len s) :=
  ⟨⟨rfl, rfl, rfl⟩, fun _ => x_none rfl rfl⟩
theorem x_xor (d len : Nat) (s : St) :
    Eff (exec (.xor32 d) len s) (s.pc + len) (setR s.r d 0) s.df ∧
    ∀ G, Ext G s (exec (.xor32 d) len s) := ⟨⟨rfl, rfl, rfl⟩, fun _ => x_none rfl rfl⟩
theorem x_lods (len : Nat) (s : St) : (∃ v w,
    Eff (exec .lods len s) (s.pc + len) (setR (setR s.r 0 v) 6 w) s.df) ∧
    ∀ G, Ext G s (exec .lods len s) := ⟨⟨_, _, rfl, rfl, rfl⟩, fun _ => x_none rfl rfl⟩
theorem x_addImm (d k len : Nat) (s : St) :
    Eff (exec (.addImm d k) len s) (s.pc + len) (setR s.r d ((s.r d + k) % M)) s.df ∧
    ∀ G, Ext G s (exec (.addImm d k) len s) := ⟨⟨rfl, rfl, rfl⟩, fun _ => x_none rfl rfl⟩
theorem dec_mod {c : Nat} (h : c < M) : (c + 1 + M - 1) % M = c := by
  rw [show c + 1 + M - 1 = c + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt h]

theorem x_loop (t len : Nat) (s : St) {c : Nat} (hc : s.r 1 = c + 1) (hM : c < M) :
    Eff (exec (.loop t) len s) (if c = 0 then s.pc + len else t) (setR s.r 1 c) s.df ∧
    ∀ G, Ext G s (exec (.loop t) len s) := by
  have e : (s.r 1 + M - 1) % M = c := by rw [hc]; exact dec_mod hM
  simp only [exec, e]
  exact ⟨⟨rfl, rfl, rfl⟩, fun _ => x_none rfl rfl⟩

theorem Ext.pc {G : Nat → Prop} {s u : St} (x : Nat) (h : Ext G s u) : Ext G s { u with pc := x } := h

theorem Ext.congr {G : Nat → Prop} {s u t : St} (h : Ext G s u) (hl : t.log = u.log)
    (hm : t.mem = u.mem) : Ext G s t := by
  obtain ⟨X, a, b, c⟩ := h; exact ⟨X, hl.trans a, hm.trans b, c⟩

theorem x_stInd (disp src len : Nat) (s : St) (h : s.r 7 + disp + 2 ≤ M) :
    Eff (exec (.stInd disp src) len s) (s.pc + len) s.r s.df ∧
    Ext (fun x => s.r 7 + disp ≤ x ∧ x < s.r 7 + disp + 2) s (exec (.stInd disp src) len s) := by
  have e : (s.r 7 + disp) % M = s.r 7 + disp := Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨rfl, wr_r .., wr_df ..⟩, Ext.pc _ ?_⟩
  rw [e]; exact wr_ext 2 _ _ s fun i hi => ⟨Nat.le_add_right _ _, by omega⟩

theorem x_stIndImm (disp v len : Nat) (s : St) (h : s.r 7 + disp + 2 ≤ M) :
    Eff (exec (.stIndImm disp v) len s) (s.pc + len) s.r s.df ∧
    Ext (fun x => s.r 7 + disp ≤ x ∧ x < s.r 7 + disp + 2) s (exec (.stIndImm disp v) len s) := by
  have e : (s.r 7 + disp) % M = s.r 7 + disp := Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨rfl, wr_r .., wr_df ..⟩, Ext.pc _ ?_⟩
  rw [e]; exact wr_ext 2 _ _ s fun i hi => ⟨Nat.le_add_right _ _, by omega⟩

theorem x_stAbs (w : Nat) (hi : Bool) (a len : Nat) (s : St) :
    Eff (exec (.stAbs w hi a) len s) (s.pc + len) s.r s.df ∧
    Ext (fun x => a ≤ x ∧ x < a + w) s (exec (.stAbs w hi a) len s) :=
  ⟨⟨rfl, wr_r .., wr_df ..⟩, Ext.pc _ (wr_ext w a _ s fun i h => ⟨Nat.le_add_right _ _, by omega⟩)⟩

theorem x_call (tg len : Nat) (s : St) {p : Nat} (hp : s.r 4 = p + 8) (al : p % 8 = 0)
    (hM : p + 8 < M) :
    Eff (exec (.call tg) len s) tg (setR s.r 4 p) s.df ∧
    (exec (.call tg) len s).mem (p / 8) = s.pc + len ∧
    Ext (fun x => p ≤ x ∧ x < p + 8) s (exec (.call tg) len s) := by
  have e : (s.r 4 + M - 8) % M = p := by
    rw [hp, show p + 8 + M - 8 = p + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  simp only [exec, e, al, ite_true]
  refine ⟨⟨rfl, rfl, rfl⟩, by simp [pushRet, Sys.X86Trap.upd], ⟨[(p, _)], rfl, rfl, ?_⟩⟩
  simp

theorem x_ret (len : Nat) (s : St) {p : Nat} (hp : s.r 4 = p) (al : p % 8 = 0)
    (hM : p + 8 < M) :
    Eff (exec .ret len s) (s.mem (p / 8)) (setR s.r 4 (p + 8)) s.df ∧
    ∀ G, Ext G s (exec .ret len s) := by
  have e : (p + 8) % M = p + 8 := Nat.mod_eq_of_lt hM
  simp only [exec, hp, al, e, ite_true]
  exact ⟨⟨rfl, rfl, rfl⟩, fun _ => x_none rfl rfl⟩

theorem x_rep0 (len : Nat) (s : St) (h : s.r 1 = 0) :
    Eff (exec .repStosq len s) (s.pc + len) s.r s.df ∧ ∀ G, Ext G s (exec .repStosq len s) := by
  simp only [exec, h, ite_true]
  exact ⟨⟨rfl, rfl, rfl⟩, fun _ => x_none rfl rfl⟩

theorem x_rep (len : Nat) (s : St) {k : Nat} (h : s.r 1 = k + 1) (df : s.df = false)
    (hM : s.r 7 + 8 < M) :
    Eff (exec .repStosq len s) s.pc (setR (setR s.r 7 (s.r 7 + 8)) 1 k) false ∧
    Ext (fun x => s.r 7 ≤ x ∧ x < s.r 7 + 8) s (exec .repStosq len s) := by
  have e : (s.r 7 + (if s.df then M - 8 else 8)) % M = s.r 7 + 8 := by
    simp only [df, Bool.false_eq_true, ite_false]; exact Nat.mod_eq_of_lt hM
  have ne : s.r 1 ≠ 0 := by omega
  have ex : exec .repStosq len s = { wr 8 (s.r 7) (s.r 0) s with
      r := setR (setR s.r 7 ((s.r 7 + (if s.df then M - 8 else 8)) % M)) 1 (s.r 1 - 1) } := by
    simp only [exec, ne, ite_false]
  rw [ex, e, h, Nat.add_sub_cancel]
  exact ⟨⟨wr_pc .., rfl, (wr_df ..).trans df⟩,
    Ext.congr (wr_ext 8 (s.r 7) (s.r 0) s fun i h => ⟨Nat.le_add_right _ _, by omega⟩) rfl rfl⟩

/-! ## Composing decoded steps

Keep intermediate states abstract. In particular the REP proofs induct on the
register count, never normalizing the memory or the growing store log. -/

structure Span (G : Nat → Prop) (n : Nat) (s t : St) : Prop where
  out : run n s = t
  stores : Ext G s t

variable {G H : Nat → Prop} {s t u : St} {n m pc len : Nat} {o : Op}

private theorem Span.thenDo (a : Span G n s t) (b : Span G m t u) : Span G (n+m) s u :=
  ⟨by rw [run_add, a.out, b.out], a.stores.trans b.stores⟩

private theorem Span.widen (a : Span G n s t) (h : ∀ x, G x → H x) : Span H n s t :=
  ⟨a.out, a.stores.mono h⟩

private theorem one (h : s.pc = pc) (atPC : (pc, o, len) ∈ table)
    (x : Ext G s (exec o len s)) : Span G 1 s (exec o len s) :=
  ⟨(run_one s).trans (step_of (by rw [h]; exact atPC)), x⟩

private theorem advance {r df} (h : s.pc = pc)
    (f : Eff (exec o len s) (s.pc + len) r df ∧ Ext G s (exec o len s))
    (atPC : (pc, o, len) ∈ table) :
    ∃ t, Span G 1 s t ∧ Eff t (pc + len) r df :=
  ⟨_, one h atPC f.2, h ▸ f.1⟩

private theorem straight (G : Nat → Prop) {r df} (h : s.pc = pc)
    (f : Eff (exec o len s) (s.pc + len) r df ∧ ∀ Q, Ext Q s (exec o len s))
    (atPC : (pc, o, len) ∈ table) :
    ∃ t, Span G 1 s t ∧ Eff t (pc + len) r df :=
  advance h ⟨f.1, f.2 G⟩ atPC

/-- A completed REP consumes one modeled step for every store plus the final
zero-count test. The cumulative store interval is computed from its input RDI. -/
private theorem rep_forward (atPC : (pc, Op.repStosq, 3) ∈ table) (k : Nat) (s : St)
    (p : s.pc = pc) (c : s.r 1 = k) (d : s.df = false) (bound : s.r 7 + 8*k < M) :
    ∃ t, Span (fun x => s.r 7 ≤ x ∧ x < s.r 7 + 8*k) (k+1) s t ∧
      t.pc = pc+3 ∧ t.r 1 = 0 ∧ t.r 7 = s.r 7 + 8*k ∧ t.df = false := by
  induction k generalizing s with
  | zero =>
    obtain ⟨u, a, f⟩ := straight (fun x => s.r 7 ≤ x ∧ x < s.r 7 + 8*0) p (x_rep0 3 s c) atPC
    exact ⟨u, a, f.pc, by rw [f.r, c], by rw [f.r]; rfl, f.df.trans d⟩
  | succ k ih =>
    obtain ⟨f, a⟩ := x_rep 3 s c d (by omega)
    have first := one p atPC a
    let z := exec .repStosq 3 s
    have di : z.r 7 = s.r 7 + 8 := by change (exec ..).r _ = _; rw [f.r]; simp [setR]
    have cnt : z.r 1 = k := by change (exec ..).r _ = _; rw [f.r]; simp [setR]
    obtain ⟨u, next, pu, cu, du, df⟩ := ih z (f.pc.trans p) cnt f.df (by omega)
    have both : Span (fun x => s.r 7 ≤ x ∧ x < s.r 7 + 8*(k+1)) (1+(k+1)) s u :=
      (first.widen (by intro x hx; omega)).thenDo
        (next.widen (by intro x hx; omega))
    rw [Nat.add_comm 1] at both
    exact ⟨u, both, pu, cu, by omega, df⟩

/-- Controller zeroing runs, excluding the gap containing B's tables. -/
def ctrlG (a : Nat) : Prop :=
  (0x107000 ≤ a ∧ a < 0x10d000) ∨ (0x111000 ≤ a ∧ a < 0x11c600)

theorem ctrl_head (s : St) (p : s.pc = 0x11d000) :
    ∃ t, Span ctrlG (0xc00 + 0x16c0 + 9) s t ∧ t.pc = 0x11d01e ∧
      t.r 1 = 0 ∧ t.r 7 = 0x11c600 ∧ t.df = false := by
  obtain ⟨s1, a, ha⟩ := straight ctrlG p (x_cli 1 s) (by decide)
  obtain ⟨s2, b, hb⟩ := straight ctrlG ha.pc (x_cld 1 s1) (by decide)
  obtain ⟨s3, c, hc⟩ := straight ctrlG hb.pc (x_xor 0 2 s2) (by decide)
  obtain ⟨s4, d, hd⟩ := straight ctrlG hc.pc (x_movImm 7 0x107000 5 s3) (by decide)
  obtain ⟨s5, e, he⟩ := straight ctrlG hd.pc (x_movImm 1 0xc00 5 s4) (by decide)
  have di : s5.r 7 = 0x107000 := by simp [he.r, hd.r, setR]
  obtain ⟨s6, f, pf, _, _, df⟩ := rep_forward (pc := 0x11d00e) (by decide) 0xc00 s5 he.pc
    (by simp [he.r]) (by rw [he.df, hd.df, hc.df, hb.df]) (by rw [di, M_eq]; decide)
  obtain ⟨s7, g, hg⟩ := straight ctrlG pf (x_movImm 7 0x111000 5 s6) (by decide)
  obtain ⟨s8, i, hi⟩ := straight ctrlG hg.pc (x_movImm 1 0x16c0 5 s7) (by decide)
  have dj : s8.r 7 = 0x111000 := by simp [hi.r, hg.r, setR]
  obtain ⟨t, j, pj, cj, rj, fj⟩ := rep_forward (pc := 0x11d01b) (by decide) 0x16c0 s8 hi.pc
    (by simp [hi.r]) (by rw [hi.df, hg.df, df]) (by rw [dj, M_eq]; decide)
  have first := ((((a.thenDo b).thenDo c).thenDo d).thenDo e).thenDo
    (f.widen (H := ctrlG) (by intro x hx; rw [di] at hx; exact Or.inl hx))
  have second := (g.thenDo i).thenDo
    (j.widen (H := ctrlG) (by intro x hx; rw [dj] at hx; exact Or.inr hx))
  exact ⟨t, first.thenDo second, pj, cj, by rw [rj, dj], fj⟩

private theorem Span.gdt (a : Span G n s t) (ok : ImageGdt (fun x => s.mem (x/8)))
    (high : ∀ x, G x → gdtHi ≤ x) : ImageGdt (fun x => t.mem (x/8)) := by
  obtain ⟨xs, _, hm, hs⟩ := a.stores
  rw [hm]
  exact ServicePilotGdtAll.region_keeps xs ok fun q h => high _ (hs q h)

theorem ctrl_head_gdt (s : St) (p : s.pc = 0x11d000) (ok : ImageGdt (fun x => s.mem (x/8))) :
    ImageGdt (fun x => (run (0xc00 + 0x16c0 + 9) s).mem (x/8)) := by
  obtain ⟨_, a, _⟩ := ctrl_head s p
  rw [a.out]
  exact a.gdt ok (by unfold ctrlG gdtHi; intro x h; omega)

#print axioms ctrl_head
#print axioms ctrl_head_gdt


/-! ## Interrupt gate initialization -/

/-- The only stores before the IDT setup are the base-field writes in the TSS
system descriptor. The modeled LTR has no store effect. -/
def tssG (a : Nat) : Prop := (0x10109a ≤ a ∧ a < 0x10109d) ∨ a = 0x10109f

theorem prefix_run (s : St) (p : s.pc = 0x100053) :
    ∃ t, Span tssG 8 s t ∧ t.pc = 0x10007d ∧ t.r 4 = 0x10cf50 := by
  obtain ⟨s1, a, ha⟩ := straight tssG p (x_movImm 4 0x10cf50 5 s) (by decide)
  obtain ⟨s2, b, hb⟩ := straight tssG ha.pc (x_movImm 0 0x1010c0 5 s1) (by decide)
  obtain ⟨s3, c, hc⟩ := advance hb.pc (x_stAbs 2 false 0x10109a 8 s2) (by decide)
  obtain ⟨s4, d, hd⟩ := straight tssG hc.pc (x_shr 0 16 3 s3) (by decide)
  obtain ⟨s5, e, he⟩ := advance hd.pc (x_stAbs 1 false 0x10109c 7 s4) (by decide)
  obtain ⟨s6, f, hf⟩ := advance he.pc (x_stAbs 1 true 0x10109f 7 s5) (by decide)
  obtain ⟨s7, g, hg⟩ := straight tssG hf.pc (x_movImm16 0 0x28 4 s6) (by decide)
  obtain ⟨t, i, hi⟩ := straight tssG hg.pc (x_ltr 3 s7) (by decide)
  have abcd := ((a.thenDo b).thenDo (c.widen (by unfold tssG; intro x hx; omega))).thenDo d
  have ef := (e.widen (H := tssG) (by unfold tssG; intro x hx; omega)).thenDo
    (f.widen (by unfold tssG; intro x hx; omega))
  exact ⟨t, (abcd.thenDo ef).thenDo (g.thenDo i), hi.pc, by
    simp [hi.r, hg.r, hf.r, he.r, hd.r, hc.r, hb.r, ha.r, setR]⟩

/-- Each gate has stride 16 but the writer fills only its low eight bytes. -/
def GateRange (x : Nat) : Prop := (0x102000 ≤ x ∧ x < 0x102210) ∨
  (0x102800 ≤ x ∧ x < 0x102820)

def idtG (x : Nat) : Prop := GateRange x ∨ (0x10cf48 ≤ x ∧ x < 0x10cf50)

/-- The writer up to (but not including) RET. No write is to the stack, so the
return slot set by CALL is still readable. The input gate number stays symbolic. -/
private theorem writer (s : St) (p : s.pc = 0x100125) {di : Nat} (hd : s.r 7 = di)
    (hi : di + 16 < M) :
    ∃ t, Span (fun x => di ≤ x ∧ x < di+8) 6 s t ∧ t.pc = 0x10013d ∧
      t.r 7 = di+16 ∧ t.r 1 = s.r 1 ∧ t.r 4 = s.r 4 := by
  let G := fun x => di ≤ x ∧ x < di+8
  obtain ⟨s1, a, ha⟩ := advance p (x_stInd 0 0 3 s (by omega)) (by decide)
  have h1 : s1.r 7 = di := by rw [ha.r, hd]
  obtain ⟨s2, b, hb⟩ := advance ha.pc (x_stIndImm 2 8 6 s1 (by omega)) (by decide)
  have h2 : s2.r 7 = di := by rw [hb.r, h1]
  obtain ⟨s3, c, hc⟩ := advance hb.pc (x_stInd 4 2 4 s2 (by omega)) (by decide)
  obtain ⟨s4, d, h4r⟩ := straight G hc.pc (x_shr 0 16 3 s3) (by decide)
  have h4 : s4.r 7 = di := by simp [h4r.r, hc.r, h2, setR]
  obtain ⟨s5, e, he⟩ := advance h4r.pc (x_stInd 6 0 4 s4 (by omega)) (by decide)
  obtain ⟨t, f, hf⟩ := straight G he.pc (x_addImm 7 16 4 s5) (by decide)
  have ab := (a.widen (H := G) (by intro x h; unfold G; omega)).thenDo
    (b.widen (by intro x h; unfold G; omega))
  have cd := (c.widen (H := G) (by intro x h; unfold G; omega)).thenDo d
  have ef := (e.widen (H := G) (by intro x h; unfold G; omega)).thenDo f
  refine ⟨t, (ab.thenDo cd).thenDo ef, hf.pc, ?_, ?_, ?_⟩
  · simp [hf.r, he.r, h4, Nat.mod_eq_of_lt hi]
  all_goals simp [hf.r, he.r, h4r.r, hc.r, hb.r, ha.r, setR]

private theorem call_writer {di : Nat} (s : St) (p : s.pc = pc)
    (site : (pc, Op.call 0x100125, 5) ∈ table) (sp : s.r 4 = 0x10cf50) (hd : s.r 7 = di)
    (gate : ∀ x, di ≤ x ∧ x < di+8 → GateRange x) :
    ∃ t, Span idtG 8 s t ∧ t.pc = pc+5 ∧ t.r 7 = di+16 ∧
      t.r 1 = s.r 1 ∧ t.r 4 = 0x10cf50 := by
  have low := gate di (by omega)
  unfold GateRange at low
  obtain ⟨f, saved, x⟩ := x_call 0x100125 5 s (p := 0x10cf48) sp (by decide) (by rw [M_eq]; decide)
  have a := (one p site x).widen (H := idtG) (fun _ h => Or.inr h)
  generalize exec (.call 0x100125) 5 s = z at a f saved
  have dest : z.r 7 = di := by simp [f.r, setR, hd]
  obtain ⟨u, b, pu, du, cu, su⟩ := writer z f.pc dest (by rw [M_eq]; omega)
  have stack : u.r 4 = 0x10cf48 := by rw [su]; simp [f.r]
  have slot : u.mem (0x10cf48 / 8) = pc+5 := by
    have eq := b.stores.frame (q := 0x10cf48 / 8) (by intro y hy; omega)
    exact eq.trans (saved.trans (by rw [p]))
  obtain ⟨r, rx⟩ := x_ret 1 u stack (by decide) (by rw [M_eq]; decide)
  have c := one pu (o := Op.ret) (len := 1) (by decide) (rx idtG)
  refine ⟨_, (a.thenDo (b.widen (fun y h => Or.inl (gate y h)))).thenDo c,
    r.pc.trans slot, ?_, ?_, ?_⟩
  · simp [r.r, setR, du]
  · simp [r.r, setR, cu, f.r]
  · simp [r.r]


/-- Each iteration fetches the vector, sets DX, calls the writer, and consumes
one count. The invariant RDI + 16*RCX = 0x102200 fixes both the entry and exit. -/
private theorem gate_loop (n : Nat) (bound : n ≤ 32) (s : St)
    (p : s.pc = if n = 0 then 0x100099 else 0x10008c)
    (sp : s.r 4 = 0x10cf50) (ct : s.r 1 = n) (di : s.r 7 + 16*n = 0x102200) :
    ∃ t, Span idtG (11*n) s t ∧ t.pc = 0x100099 ∧ t.r 7 = 0x102200 ∧
      t.r 1 = 0 ∧ t.r 4 = 0x10cf50 := by
  induction n generalizing s with
  | zero => exact ⟨s, ⟨rfl, Ext.refl _ _⟩, p, di, ct, sp⟩
  | succ n ih =>
    have pc0 : s.pc = 0x10008c := by simpa using p
    obtain ⟨⟨v, w, load⟩, ex⟩ := x_lods 1 s
    obtain ⟨u, a, ha⟩ := straight idtG (o := .lods) (len := 1) pc0 ⟨load, ex⟩ (by decide)
    obtain ⟨z, b, hb⟩ := straight idtG ha.pc (x_movImm 2 0x8e00 5 u) (by decide)
    have stack : z.r 4 = 0x10cf50 := by simp [hb.r, ha.r, setR, sp]
    have idx : z.r 7 = s.r 7 := by simp [hb.r, ha.r, setR]
    obtain ⟨y, c, pc1, dst, count, stack'⟩ := call_writer z hb.pc (by decide) stack idx
      (by intro x hx; left; omega)
    have cnt : y.r 1 = n + 1 := by simp [count, hb.r, ha.r, setR, ct]
    obtain ⟨eff, blank⟩ := x_loop 0x10008c 2 y cnt (by rw [M_eq]; omega)
    have d := one pc1 (o := .loop 0x10008c) (len := 2) (by decide) (blank idtG)
    generalize exec (.loop 0x10008c) 2 y = r at eff d
    obtain ⟨t, tail, rest⟩ := ih (by omega) r (by rw [eff.pc, pc1])
      (by simp [eff.r, setR, stack']) (by simp [eff.r]) (by simp [eff.r, setR, dst]; omega)
    have block := (((a.thenDo b).thenDo c).thenDo d).thenDo tail
    rw [show 11 * (n+1) = 1+1+8+1+11*n by omega]
    exact ⟨t, block, rest⟩

/-- Three final gates: IRQ0 at 0x102200, then the two software entry points. -/
private theorem final_gates (s : St) (p : s.pc = 0x100099) (di : s.r 7 = 0x102200)
    (sp : s.r 4 = 0x10cf50) :
    ∃ t, Span idtG 29 s t ∧ t.pc = 0x1000c1 ∧ t.r 7 = 0x102820 ∧ t.r 4 = 0x10cf50 := by
  obtain ⟨s1, a, ha⟩ := straight idtG p (x_movImm 0 0x100223 5 s) (by decide)
  obtain ⟨s2, b, pb, _, _, sb⟩ := call_writer (di := 0x102200) s1 ha.pc (by decide)
    (by simp [ha.r, setR, sp]) (by simp [ha.r, setR, di]) (by intro x hx; left; omega)
  obtain ⟨s3, c, hc⟩ := straight idtG pb (x_movImm 7 0x102800 5 s2) (by decide)
  obtain ⟨s4, d, hd⟩ := straight idtG hc.pc (x_movImm 0 0x100229 5 s3) (by decide)
  obtain ⟨s5, e, he⟩ := straight idtG hd.pc (x_movImm 2 0xee00 5 s4) (by decide)
  obtain ⟨s6, f, pf, df, _, sf⟩ := call_writer (di := 0x102800) s5 he.pc (by decide)
    (by simp [he.r, hd.r, hc.r, setR, sb]) (by simp [he.r, hd.r, hc.r, setR])
    (by intro x hx; right; omega)
  obtain ⟨s7, g, hg⟩ := straight idtG pf (x_movImm 0 0x100232 5 s6) (by decide)
  obtain ⟨t, i, pi, di', _, si⟩ := call_writer (di := 0x102810) s7 hg.pc (by decide)
    (by simp [hg.r, setR, sf]) (by simp [hg.r, setR, df]) (by intro x hx; right; omega)
  exact ⟨t, (((a.thenDo b).thenDo (c.thenDo d)).thenDo (e.thenDo f)).thenDo (g.thenDo i),
    pi, di', si⟩

theorem idt_run (s : St) (p : s.pc = 0x10007d) (sp : s.r 4 = 0x10cf50) :
    ∃ t, Span idtG 384 s t ∧ t.pc = 0x1000c1 ∧ t.r 7 = 0x102820 ∧ t.r 4 = 0x10cf50 := by
  obtain ⟨s1, a, ha⟩ := straight idtG p (x_movImm 7 0x102000 5 s) (by decide)
  obtain ⟨s2, b, hb⟩ := straight idtG ha.pc (x_movImm 6 0x100740 5 s1) (by decide)
  obtain ⟨s3, c, hc⟩ := straight idtG hb.pc (x_movImm 1 0x20 5 s2) (by decide)
  obtain ⟨s4, d, pd, dd, _, sd⟩ := gate_loop 32 (by decide) s3 hc.pc
    (by simp [hc.r, hb.r, ha.r, setR, sp]) (by simp [hc.r]) (by simp [hc.r, hb.r, ha.r, setR])
  obtain ⟨t, e, rest⟩ := final_gates s4 pd dd sd
  exact ⟨t, ((a.thenDo b).thenDo c).thenDo (d.thenDo e), rest⟩

/-- The prefix and writer have different store sets. Retain their order and the
actual final program counter instead of just bounding their union. -/
theorem start_idt (s : St) (p : s.pc = 0x100053) :
    let t := run 392 s
    t.pc = 0x1000c1 ∧ t.r 7 = 0x102820 ∧ t.r 4 = 0x10cf50 ∧
    Ext tssG s (run 8 s) ∧ Ext idtG (run 8 s) t := by
  obtain ⟨u, a, pu, su⟩ := prefix_run s p
  obtain ⟨t, b, pt, dt, st⟩ := idt_run u pu su
  have e : run 392 s = t := (run_add 8 384 s).trans (by rw [a.out, b.out])
  dsimp only
  rw [e, a.out]
  exact ⟨pt, dt, st, a.stores, b.stores⟩

theorem start_idt_gdt (s : St) (p : s.pc = 0x100053) (ok : ImageGdt (fun x => s.mem (x/8))) :
    ImageGdt (fun x => (run 392 s).mem (x/8)) := by
  obtain ⟨_, _, _, a, b⟩ := start_idt s p
  have mid : ImageGdt (fun x => (run 8 s).mem (x/8)) := by
    unfold ImageGdt at *
    exact ⟨(a.frame (by unfold tssG; intro x hx; omega)).trans ok.1,
      (a.frame (by unfold tssG; intro x hx; omega)).trans ok.2.1,
      (a.frame (by unfold tssG; intro x hx; omega)).trans ok.2.2⟩
  obtain ⟨xs, _, hm, hs⟩ := b
  rw [hm]
  apply ServicePilotGdtAll.region_keeps xs mid
  intro q h
  have := hs q h
  unfold idtG GateRange at this
  unfold gdtHi
  omega

#print axioms start_idt
#print axioms start_idt_gdt

end FormLang.Architecture.ServicePilotLoopTargets
