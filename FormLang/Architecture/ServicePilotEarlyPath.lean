import FormLang.Architecture.ServicePilotCallerReady

/-! The pilot handler path from its first instruction (CLD at 0x100239) to the
argument setup at 0x100295, discharging the register premises of
`ServicePilotCallerReady` (RBX, RSP, DF) from decoded pilot bytes, and
characterizing exactly which memory words the path writes.

Disassembly (`objdump` of `ServicePilotWitnessElf.pilot`, file offset = vaddr - 0xff000):

* 0x100239 `cld`; 0x10023a `cmpq $0x23,0x18(%rsp)`; 0x100240 `jne` (not taken: from CPL 3);
* 0x100246..0x10025b: 15 pushes, RAX RBX RCX RDX RSI RDI RBP R8..R15;
* 0x10025d `mov 0x101128,%rbx` (a *load*; the store of A's record to 0x101128 is
  done at runtime before the handler runs, the cold image holds 0 there);
* 0x100265 `lea 0x3f50(%rbx),%rax`; 0x10026c `cmp %rax,%rsp`; 0x10026f `jne` (not taken);
* 0x100275 `mov %cr3,%rax`; 0x100278 `cmp 0x8(%rbx),%rax`; 0x10027c `jne` (not taken);
* 0x100282 `cmpq $0x20,0x78(%rsp)`; 0x100288 `jne 0x100290` (taken for vector 0x80);
* 0x100290 `call 0x100506`: `mov 0x117000,%rax; cmp %rax,0x80(%rsp); jne 0x100629; ret`.

Projected semantics (`sem`): CMP/Jcc are flag-only (identity on the projected
state; the branch outcomes listed above are the path, not derived), CLD clears DF,
PUSH/RET are `exec1`, the absolute loads go through the scratch register `T`
(restored, as in `ServicePilotCallerReady.ldDisp`), CALL pushes its return
address through `T`.

Results:
* `segA_bytes`, `jne_bytes`, `segB_bytes`, `segC_bytes`: the bytes decode to `segA`,
  `75 06`, `call` and the callee `segC`.
* `path_run`: after the path, RBX = `[0x101128]`, RSP = entry RSP - 0x78, DF = 0,
  translation context stable, and memory changes only on the 16 words
  `[entry RSP - 0x80, entry RSP)` (15 pushes and the call's return address).
* `path_entry`: with `[0x101128] = token false` and the RSP check passing, the
  written words are exactly 0x10cf48..0x10cfc0, disjoint from 0x109010 (`[rbx+0x10]`),
  A's slot 0x109000, B's slot 0x113000 and `next` 0x101130; the state at
  0x100295 satisfies `ServicePilotCallerReady.Entry`.
* `run_keep_early`: composition with `yield_run` and `ServicePilotSiteRun.run`.

Finding on the drop path: the site 0x100310 is reached only by the JNE at
0x100300 with RDX ≠ 0, i.e. the yield (`keep = true`) path. On the fall-through,
`call 0x10051d` never returns to 0x100307: the callee either jumps to 0x100629
(fault exit to 0x11d000) or switches to the host stack (`mov 0x117010,%rsp`
at 0x100585) and returns from it at 0x1005f8. So `ServicePilotCallerReady.run_drop`'s
premise (reaching 0x100307 with balanced calls) is not met by the image; only
the keep composition is given here.

Remaining premises: `[0x101128] = token false` (runtime store), `[0x109010] = token true`
(as in the loaded image; untouched by the path), the RSP check passing, the TLB
`Hits` and a read hit on 0x117000, the branch outcomes above, and, for the
keep composition, `FlagsOnly` over 0x10029e..0x1002f8. -/

namespace FormLang.Architecture.ServicePilotEarlyPath
open Backend.X64 Backend.X64.Dispatch.Low
open BootPair (token result slot resume)
open BootWrapped (stack)
open ServicePilotWitnessElf (pilot pilotView)
open ServicePilotLoadedRun (loadedSt)
open ServicePilotCallerReady (bytesAt Hits Entry runPre setup yieldTail FlagsOnly)

/-! ## Decoding -/

inductive Op
  | cld
  | flags
  | push (r : Nat)
  | ldAbs (d a : Nat)
  | lea (d b disp : Nat)
  | movCr3 (d : Nat)
  | call (ret target : Nat)
  | ret
  deriving DecidableEq, Repr

def le32 (a b c d : Nat) : Nat := a + 256 * (b + 256 * (c + 256 * d))

/-- The encodings on this path; everything else is rejected. `0f 85 rel32` is a
not-taken JNE and decodes as `flags`. -/
def dec : Nat → List Nat → Option (List Op)
  | _, [] => some []
  | pc, 0xfc :: rest => (Op.cld :: ·) <$> dec (pc + 1) rest
  | pc, 0x48 :: 0x83 :: 0x7c :: 0x24 :: _ :: _ :: rest => (Op.flags :: ·) <$> dec (pc + 6) rest
  | pc, 0x0f :: 0x85 :: _ :: _ :: _ :: _ :: rest => (Op.flags :: ·) <$> dec (pc + 6) rest
  | pc, 0x41 :: b :: rest =>
    if 0x50 ≤ b ∧ b < 0x58 then (Op.push (b - 0x50 + 8) :: ·) <$> dec (pc + 2) rest else none
  | pc, 0x48 :: 0x8b :: m :: 0x25 :: a0 :: a1 :: a2 :: a3 :: rest =>
    if m / 64 = 0 ∧ m % 8 = 4 then
      (Op.ldAbs (m / 8 % 8) (le32 a0 a1 a2 a3) :: ·) <$> dec (pc + 8) rest else none
  | pc, 0x48 :: 0x8d :: m :: d0 :: d1 :: d2 :: d3 :: rest =>
    if m / 64 = 2 ∧ m % 8 ≠ 4 then
      (Op.lea (m / 8 % 8) (m % 8) (le32 d0 d1 d2 d3) :: ·) <$> dec (pc + 7) rest else none
  | pc, 0x48 :: 0x39 :: 0x84 :: 0x24 :: _ :: _ :: _ :: _ :: rest =>
    (Op.flags :: ·) <$> dec (pc + 8) rest
  | pc, 0x48 :: 0x39 :: m :: rest =>
    if m / 64 = 3 then (Op.flags :: ·) <$> dec (pc + 3) rest else none
  | pc, 0x0f :: 0x20 :: m :: rest =>
    if m / 64 = 3 ∧ m / 8 % 8 = 3 then (Op.movCr3 (m % 8) :: ·) <$> dec (pc + 3) rest else none
  | pc, 0x48 :: 0x3b :: m :: _ :: rest =>
    if m / 64 = 1 ∧ m % 8 ≠ 4 then (Op.flags :: ·) <$> dec (pc + 4) rest else none
  | pc, 0xe8 :: r0 :: r1 :: r2 :: r3 :: rest =>
    if r3 = 0 then (Op.call (pc + 5) (pc + 5 + le32 r0 r1 r2 r3) :: ·) <$> dec (pc + 5) rest
    else none
  | pc, 0xc3 :: rest => (Op.ret :: ·) <$> dec (pc + 1) rest
  | pc, b :: rest =>
    if 0x50 ≤ b ∧ b < 0x58 then (Op.push (b - 0x50) :: ·) <$> dec (pc + 1) rest else none

/-- Push order: RAX RBX RCX RDX RSI RDI RBP R8..R15. -/
def pushL : List Nat := [0, 3, 1, 2, 6, 7, 5, 8, 9, 10, 11, 12, 13, 14, 15]

def pre : List Op := [.cld, .flags, .flags]
def mid : List Op := [.ldAbs 3 0x101128, .lea 0 3 0x3f50, .flags, .flags, .movCr3 0,
  .flags, .flags, .flags]
def segA : List Op := pre ++ pushL.map .push ++ mid
def segB : List Op := [.call 0x100295 0x100506]
def segC : List Op := [.ldAbs 0 0x117000, .flags, .flags, .ret]

theorem segA_bytes : dec 0x100239 (bytesAt 0x1239 0x1288) = some segA := by
  unfold bytesAt; rw [pilotView.extract]; decide +kernel

/-- 0x100288: `jne 0x100290`, taken for vector 0x80 (skipping the PIC EOI). -/
theorem jne_bytes : bytesAt 0x1288 0x128a = [0x75, 0x06] ∧ 0x100288 + 2 + 0x06 = 0x100290 := by
  unfold bytesAt; rw [pilotView.extract]; exact ⟨by decide +kernel, rfl⟩

theorem segB_bytes : dec 0x100290 (bytesAt 0x1290 0x1295) = some segB := by
  unfold bytesAt; rw [pilotView.extract]; decide +kernel

theorem segC_bytes : dec 0x100506 (bytesAt 0x1506 0x151d) = some segC := by
  unfold bytesAt; rw [pilotView.extract]; decide +kernel

/-! ## Projected semantics -/

def ldAbs (d a : Nat) (t : XSt) : XSt := (exec1 (.ld d T) (t.set T a)).set T (t.r T)

def sem : Op → XSt → XSt
  | .cld, t => { t with df := false }
  | .flags, t => t
  | .push r, t => exec1 (.push r) t
  | .ldAbs d a, t => ldAbs d a t
  | .lea d b disp, t => t.set d (t.r b + disp)
  | .movCr3 d, t => t.set d t.m.cr3
  | .call r _, t => (exec1 (.push T) (t.set T r)).set T (t.r T)
  | .ret, t => exec1 .ret t

def runOps (ps : List Op) (t : XSt) : XSt := ps.foldl (fun t p => sem p t) t

theorem runOps_append (a b : List Op) (t : XSt) : runOps (a ++ b) t = runOps b (runOps a t) := by
  simp [runOps, List.foldl_append]

theorem runOps_pushes : ∀ (L : List Nat) (t : XSt),
    runOps (L.map .push) t = execL (L.map XInstr.push) t
  | [], _ => rfl
  | _ :: L, _ => runOps_pushes L _

/-- A write hit anywhere on the page of a write hit. -/
theorem Hit.pageW {m : X86.MSt} {a a' : Nat} (h : Hit m a true)
    (same : a' / 4096 = a / 4096) (lo : a' < X86.KBASE) : Hit m a' true := by
  obtain ⟨-, f, look, dirty, perm, addr⟩ := h
  exact ⟨lo, f, by rw [X86.vpn, same]; exact look, dirty, perm, by omega⟩

theorem ldAbs_eq (d a : Nat) (t : XSt) (h : Hit t.m a false) :
    ldAbs d a t = ((touch (t.set T a) a).set d (t.m.mem a)).set T (t.r T) := by
  unfold ldAbs; rw [show T = 14 from rfl, load t d _ h]

theorem ldAbs_stable {d a : Nat} {t : XSt} (h : Hit t.m a false) : Stable t (ldAbs d a t) := by
  rw [ldAbs_eq d a t h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The path -/

/-- Hypotheses on the state at 0x100239 (RSP at the vector word). -/
structure Pre (s : XSt) : Prop where
  ptr : s.m.mem 0x101128 = token false
  check : s.r RSP - 0x78 = s.m.mem 0x101128 + 0x3f50
  hits : Hits s.m
  vec : Hit s.m 0x117000 false

theorem tokenA : token false = 0x109000 := by decide
theorem stackA : stack false = 0x10cf48 := by decide

theorem Pre.rsp {s : XSt} (p : Pre s) : s.r RSP = 0x10cfc8 := by
  have c := p.check; rw [p.ptr, tokenA] at c; omega

def path : List Op := segA ++ segB ++ segC

theorem path_split (t : XSt) :
    runOps path t = runOps segC (runOps segB (runOps mid
      (execL (pushL.map XInstr.push) { t with df := false }))) := by
  simp only [path, segA, runOps_append, runOps_pushes]; rfl

theorem pushes_df : ∀ (L : List Nat) (t : XSt), (execL (L.map XInstr.push) t).df = t.df
  | [], _ => rfl
  | _ :: L, _ => (pushes_df L _).trans rfl

theorem stage_push {t : XSt} (sp : t.r RSP = 0x10cfc8) (h : Hit t.m 0x10cf48 true) :
    let u := execL (pushL.map XInstr.push) t
    (∀ q, u.r q = if q = RSP then 0x10cf50 else t.r q) ∧
    (∀ a, (a < 0x10cf50 ∨ 0x10cfc8 ≤ a) → u.m.mem a = t.m.mem a) ∧
    u.df = t.df ∧ Stable t u := by
  obtain ⟨r1, -, f1, st1⟩ := pushes pushL t (by decide) (by
    show 8 * 15 ≤ t.r RSP; omega) (by
    intro k hk
    have hk' : k < 15 := hk
    exact Hit.pageW h (by rw [sp]; omega) (by rw [sp]; unfold X86.KBASE; omega))
  refine ⟨fun q => ?_, fun a ha => f1 a (by
    show a < t.r RSP - 8 * 15 ∨ t.r RSP ≤ a; rw [sp]; omega), pushes_df _ _, st1⟩
  rw [r1]; show (if q = RSP then t.r RSP - 8 * 15 else t.r q) = _; rw [sp]

theorem stage_mid {t : XSt} (h : Hit t.m 0x101128 false) :
    let u := runOps mid t
    u.r 3 = t.m.mem 0x101128 ∧ (∀ q, q ≠ 0 → q ≠ 3 → u.r q = t.r q) ∧
    u.m.mem = t.m.mem ∧ u.df = t.df ∧ Stable t u := by
  have e : runOps mid t = (((ldAbs 3 0x101128 t).set 0 ((ldAbs 3 0x101128 t).r 3 + 0x3f50)).set 0
      (ldAbs 3 0x101128 t).m.cr3) := rfl
  intro u
  rw [show u = _ from e, ldAbs_eq 3 0x101128 t h]
  refine ⟨?_, fun q h0 h3 => ?_, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · simp [touch, T]
  · simp only [set_r, h0, h3, ite_false]
    by_cases hT : q = T
    · subst hT; simp
    · simp [touch, hT, XSt.r, XSt.set, X86.upd]

theorem stage_call {t : XSt} (sp : t.r RSP = 0x10cf50) (h : Hit t.m 0x10cf48 true) :
    let u := runOps segB t
    (∀ q, u.r q = if q = RSP then 0x10cf48 else t.r q) ∧
    u.m.mem = X86.upd t.m.mem 0x10cf48 0x100295 ∧ u.df = t.df ∧ Stable t u := by
  have hcall : Hit (t.set T 0x100295).m ((t.set T 0x100295).r RSP - 8) true := by
    have : (t.set T 0x100295).r RSP = 0x10cf50 := by
      rw [set_r, ite_eq_right (by decide)]; exact sp
    rw [this]; exact h
  have c := pushSlot (t := t.set T 0x100295) (r := T) (by decide) hcall
  have e : runOps segB t = (exec1 (.push T) (t.set T 0x100295)).set T (t.r T) := rfl
  intro u
  rw [show u = _ from e]
  refine ⟨fun q => ?_, ?_, rfl, ⟨c.2.2.2.tlb, c.2.2.2.cr3, c.2.2.2.cpl, c.2.2.2.smap,
    c.2.2.2.ac, c.2.2.2.pkru⟩⟩
  · simp only [set_r]
    by_cases hT : q = T
    · subst hT; simp [T, RSP]
    · by_cases hR : q = RSP
      · subst hR; simp only [hT, ite_false, ite_true]; rw [c.1, set_r, ite_eq_right (by decide), sp]
      · simp only [hT, hR, ite_false]; rw [c.2.1 q hR]; simp [hT]
  · simp only [set_mem, c.2.2.1]; rw [set_r, ite_eq_right (by decide), sp]; simp [T]

theorem stage_callee {t : XSt} (h : Hit t.m 0x117000 false) :
    let u := runOps segC t
    (∀ q, q ≠ 0 → u.r q = if q = RSP then t.r RSP + 8 else t.r q) ∧
    u.m.mem = t.m.mem ∧ u.df = t.df ∧ Stable t u := by
  have e : runOps segC t = exec1 .ret (ldAbs 0 0x117000 t) := rfl
  intro u
  rw [show u = _ from e, ldAbs_eq 0 0x117000 t h]
  refine ⟨fun q h0 => ?_, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  by_cases hT : q = T
  · subst hT; simp [exec1, T, RSP]
  · by_cases hR : q = RSP
    · subst hR; simp [exec1, touch, XSt.r, XSt.set, X86.upd, T, RSP]
    · simp [exec1, touch, XSt.r, XSt.set, X86.upd, hT, hR, h0]

/-- Register, flag and memory effect of the path. -/
theorem path_run {s : XSt} (p : Pre s) :
    let u := runOps path s
    u.r 3 = s.m.mem 0x101128 ∧ u.r RSP = s.r RSP - 0x78 ∧ u.df = false ∧
    (∀ a, (a < s.r RSP - 0x80 ∨ s.r RSP ≤ a) → u.m.mem a = s.m.mem a) ∧ Stable s u := by
  intro u
  rw [show u = _ from path_split s]
  have sp := p.rsp
  have pg : ∀ w, Hit s.m 0x10cf48 w := fun w => stackA ▸ p.hits.page w
  have dest : Hit s.m 0x101128 false := ServicePilotCallerReady.Hit.page (p.hits.dest false) (by decide) (by decide)
  have st0 : Stable s { s with df := false } := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨r1, f1, d1, st1⟩ := stage_push (t := { s with df := false }) sp (pg true)
  generalize execL (pushL.map XInstr.push) { s with df := false } = s1 at r1 f1 d1 st1
  have st1' := st0.trans st1
  obtain ⟨r2, q2, m2, d2, st2⟩ := stage_mid (st1'.hit dest)
  generalize runOps mid s1 = s2 at r2 q2 m2 d2 st2
  have sp2 : s2.r RSP = 0x10cf50 := by rw [q2 RSP (by decide) (by decide), r1]; rfl
  obtain ⟨r3, m3, d3, st3⟩ := stage_call sp2 ((st1'.trans st2).hit (pg true))
  generalize runOps segB s2 = s3 at r3 m3 d3 st3
  obtain ⟨r4, m4, d4, st4⟩ := stage_callee (((st1'.trans st2).trans st3).hit p.vec)
  generalize runOps segC s3 = s4 at r4 m4 d4 st4
  have f1' : ∀ a, (a < 0x10cf50 ∨ 0x10cfc8 ≤ a) → s1.m.mem a = s.m.mem a := f1
  refine ⟨?_, ?_, ?_, ?_, (((st1'.trans st2).trans st3).trans st4)⟩
  · rw [r4 3 (by decide), ite_eq_right (by decide), r3, ite_eq_right (by decide), r2, f1' _ (by decide)]
  · rw [r4 RSP (by decide), r3, sp]; rfl
  · rw [d4, d3, d2, d1]
  · intro a ha
    rw [sp] at ha
    rw [m4, m3, m2, X86.upd, ite_eq_right (by omega), f1' a (by omega)]

/-- The 16 written words lie in 0x10cf48..0x10cfc0 and avoid `[rbx+0x10]`,
both slots and `next`. -/
theorem path_frame {s : XSt} (p : Pre s) :
    let u := runOps path s
    (∀ a, (a < 0x10cf48 ∨ 0x10cfc8 ≤ a) → u.m.mem a = s.m.mem a) ∧
    u.m.mem (token false + 0x10) = s.m.mem (token false + 0x10) ∧
    u.m.mem (8*slot false) = s.m.mem (8*slot false) ∧
    u.m.mem (8*slot true) = s.m.mem (8*slot true) ∧
    u.m.mem (8*result) = s.m.mem (8*result) := by
  obtain ⟨-, -, -, f, -⟩ := path_run p
  have sp := p.rsp
  have g : ∀ a, (a < 0x10cf48 ∨ 0x10cfc8 ≤ a) → (runOps path s).m.mem a = s.m.mem a :=
    fun a h => f a (by rw [sp]; omega)
  exact ⟨g, g _ (by decide), g _ (by decide), g _ (by decide), g _ (by decide)⟩

/-- The state at 0x100295 satisfies `ServicePilotCallerReady.Entry`. -/
theorem path_entry {s : XSt} (p : Pre s) (peer : s.m.mem (token false + 0x10) = token true) :
    ServicePilotCallerReady.Entry (runOps path s) := by
  obtain ⟨rbx, sp, df, -, st⟩ := path_run p
  obtain ⟨-, pe, -⟩ := path_frame p
  have s0 := p.rsp
  refine ⟨by rw [rbx, p.ptr], ?_, df, ?_, p.hits.stable st⟩
  · rw [sp, rbx, p.check]
  · rw [rbx, p.ptr, pe, peer]

/-- The peer word as in the loaded image. -/
theorem peer_of_loaded {s : XSt} {ram : BootByteWalk.Bytes}
    (h : s.m.mem (token false + 0x10) = BootByteWalk.word (ServicePilotLoadedRun.load pilot ram)
      (token false + 0x10)) : s.m.mem (token false + 0x10) = token true :=
  h.trans (ServicePilotCallerReady.peer_loaded ram)

theorem ready_loaded {b : ByteArray} {x : XSt} {ram : BootByteWalk.Bytes} {keep : Bool}
    (h : BootCallSite.Ready x false keep) : BootCallSite.Ready (loadedSt b x ram) false keep := by
  unfold loadedSt
  generalize BootByteWalk.word _ = M
  have st : Stable x {x with m := {x.m with mem := M}} := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have r : ∀ q, XSt.r {x with m := {x.m with mem := M}} q = x.r q := fun _ => rfl
  have d : XSt.df {x with m := {x.m with mem := M}} = x.df := rfl
  constructor
  · rw [r]; exact h.current
  · rw [r]; exact h.peer
  · rw [r]; exact h.tokenArg
  · rw [r]; exact h.sp
  · rw [d]; exact h.df
  · exact fun w => st.hit (h.page w)
  · exact st.hit h.cur
  · exact st.hit h.other
  · exact fun w => st.hit (h.dest w)

/-- Yield path from 0x100239: early path, setup at 0x100295, flag-only compares,
0x1002fa..0x100300 with the JNE taken, then the site, dispatcher, publish and B
restore (`ServicePilotSiteRun.run`). -/
theorem run_keep_early {s z : XSt} {ram : BootByteWalk.Bytes} (p : Pre s)
    (peer : s.m.mem (token false + 0x10) = token true)
    (flags : FlagsOnly (runPre setup (runOps path s)) z)
    (x : XSt) (ram' : BootByteWalk.Bytes) (q : ServicePilotFrame.Request) (small : q.count ≤ 256)
    (res : ServicePilotSlot17.Resume q) :
    let x0 := runPre yieldTail z
    x0.zf = false ∧ (let s := BootCallSite.issue ServicePilotPublishB.pilotSite (loadedSt pilot x0 ram)
    let raw := (ServicePilotTenantB.buildB (loadedSt pilot x ram') q).m.mem
    let k := ServicePilotReadyDerive.supervisor pilot raw .b
    let w := fun i => raw (BootInterrupt.frame true + 8*i)
    BootCallSite.decode (pilot.extract 0x1310 0x1337) = some ServicePilotPublishB.pilotSite ∧
    pilot.extract 0x1670 0x16b9 = ⟨Dispatch.expected.toArray⟩ ∧
    s.r 1 = result ∧ WrappedEntry s ∧
    ∃ z, XSteps Dispatch.program 0 s 24 z (7 + Dispatch.ticks (s.m.mem (8*s.r 6)) + 6) ∧
      (exec1 .ret z).m.mem (8*result) = token true ∧
      (BootCallSite.reload ServicePilotPublishB.pilotSite (exec1 .ret z)).r 0 = token true ∧
      BootCallSite.nextPC ServicePilotPublishB.pilotSite (exec1 .ret z) = 0x100337 ∧
      ∃ st u, ServicePilotTenantB.pathT pilot
          ((BootCallSite.reload ServicePilotPublishB.pilotSite (exec1 .ret z)).r 0) raw k =
          some (st, u) ∧
        BootCacheWalk.Ready pilot .b st ∧ st.cr3 = Sys.KBootPages.jobCR3 pilot .b ∧ st.cpl = 3 ∧
        u = ⟨w 17, w 18, w 19, w 20, w 21⟩ ∧ u.1 = 0x200002 ∧ u.2 % 4 = 3) := by
  intro x0
  obtain ⟨r, zf, -⟩ := ServicePilotCallerReady.yield_run (path_entry p peer) flags
  exact ⟨zf, ServicePilotSiteRun.run (ready_loaded r) x ram' q small res⟩

end FormLang.Architecture.ServicePilotEarlyPath

