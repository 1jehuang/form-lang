import FormLang.Stage2.LinuxPortBytes

/-! Sequential Linux command 4. Entry is the host CALL's target with RDX
already set to 4. PCs are byte offsets in the immutable RX image, not
instruction indices. We stop *at* RET as in `X64.XSteps`. No source-to-CALL
proof, instruction-fetch translation, stack, signals or concurrency here.

MOVs execute `X64.exec1` including user translation and cache effects. A
permitted cached translation is required for the command page on entry and
a dirty writable one on return. Physical frames need not be identical.
As in X64's natural-number model, hardware interpretation requires register
and word contents to fit unsigned 64 bits. None of the address additions
on this path wraps. `resume` describes a returning Linux x86-64 syscall,
not kernel execution: memory, translation, flags, RAX, RCX and R11 can
change. The write frame is relative to this *post-kernel* memory. -/
namespace FormLang.Stage2.LinuxPort
open Backend.X64

/-- Linux x86-64 syscall order, notably R10 rather than RCX. -/
structure Call where
  number : Nat
  arg1 : Nat
  arg2 : Nat
  arg3 : Nat
  arg4 : Nat
  arg5 : Nat
  arg6 : Nat
  deriving DecidableEq, Repr

def args (x : XSt) : Call := ⟨x.r 0, x.r 7, x.r 6, x.r 2, x.r 10, x.r 8, x.r 9⟩

def addr (i : Nat) : Nat := 0x10000000 + 8*i

/-- Only for slots in the page containing RAM[9980]. -/
def slot (frame i : Nat) : Nat := frame + addr i % 4096

def word (frame : Nat) (x : XSt) (i : Nat) : Nat := x.m.mem (slot frame i)

def request (frame : Nat) (x : XSt) : Call :=
  let m := word frame x
  ⟨m 9980, m 9981, m 9982, m 9983, m 9984, m 9985, m 9986⟩

def Hit (frame : Nat) (write : Bool) (m : X86.MSt) : Prop :=
  m.cpl = 3 ∧ ∃ f, X86.look m.tlb (X86.pcid m) (X86.vpn (addr 9980)) = some f ∧
    (!write || X86.dBit f) = true ∧
    X86.allowed m write (X86.wBit f) (X86.uBit f) (X86.pkOf f) = true ∧ X86.fr f = frame

theorem Hit.read {frame m} (h : Hit frame true m) : Hit frame false m := by
  obtain ⟨user, f, look, _, ok, fr⟩ := h
  refine ⟨user, f, look, rfl, ?_, fr⟩
  simp [X86.allowed, user] at ok ⊢
  exact ⟨ok.1.2, ok.2.imp_right And.left⟩

theorem translate {m frame i w} (hit : Hit frame w m) (range : 9980 ≤ i ∧ i ≤ 9999) :
    X86.xlate m (addr i) w = (some (slot frame i), m.tlb, 0, m.mem) := by
  obtain ⟨_, f, look, dirty, ok, fr⟩ := hit
  have lo : addr i < X86.KBASE := by unfold addr X86.KBASE; omega
  have vpn : X86.vpn (addr i) = X86.vpn (addr 9980) := by unfold X86.vpn addr; omega
  simp only [X86.xlate, Nat.not_le.mpr lo, ite_false, X86.hitOk, vpn, look, dirty,
    ite_true, Option.getD_some, ok, fr, slot]

/-- Register 16 is a private effective-address temporary, never an
architectural GPR. Only the load destination may be changed. -/
def load (x : XSt) (d a : Nat) : XSt :=
  let u := exec1 (.ld d 16) (x.set 16 a)
  { u with m := { u.m with reg := X86.upd x.m.reg d (u.r d) } }

def store (x : XSt) (s a : Nat) : XSt :=
  let u := exec1 (.st 16 s) (x.set 16 a)
  { u with m := { u.m with reg := x.m.reg } }

/-- CF and ZF are the only flags used. Relative branches start at the
next byte, and a 32-bit MOV zero extends. Neither boundary opcode is an
ordinary step. -/
def tick (op : Op) (fall : Nat) (x : XSt) : Option (Nat × XSt) :=
  match op with
  | .cmp bits r imm =>
    let v := x.r r % 2^bits
    some (fall, { x with cf := decide (v < imm), zf := decide (v = imm) })
  | .jae d => some (if x.cf then fall else ((fall : Int) + d).toNat, x)
  | .je d => some (if x.zf then ((fall : Int) + d).toNat else fall, x)
  | .mov d n => some (fall, exec1 (.movI d n) x)
  | .load d b off => some (fall, load x d (x.r b + off))
  | .store b off s => some (fall, store x s (x.r b + off))
  | .syscall | .ret => none

def resume (x reply : XSt) : XSt :=
  { reply with m := { reply.m with reg := fun q =>
      if q = 0 ∨ q = 1 ∨ q = 11 then reply.r q else x.r q } }

def fetch (pc : Nat) : Option (Op × Nat) := image.bind (List.lookup pc)

/-- Each syscall event pairs the actual input registers with the OS's
reply. No requirement is placed on its success, count or memory effect. -/
inductive Steps : Nat → XSt → Nat → XSt → List (Call × XSt) → Nat → Prop where
  | refl {pc x} : Steps pc x pc x [] 0
  | step {pc x op len pc' y stop z events n} : fetch pc = some (op, len) →
      tick op (pc + len) x = some (pc', y) → Steps pc' y stop z events n →
      Steps pc x stop z events (n + 1)
  | syscall {pc x len reply stop z events n} : fetch pc = some (.syscall, len) →
      Steps (pc + len) (resume x reply) stop z events n →
      Steps pc x stop z ((args x, reply) :: events) (n + 1)

private theorem fetched {pc op len} (atPC : code.lookup pc = some (op, len)) :
    fetch pc = some (op, len) := by rw [fetch, image_decodes]; exact atPC

private def touch (x : XSt) (a p : Nat) : XSt :=
  { x with m := { x.m with psc := X86.fillPsc x.m a, dc := X86.dcAcc x.m a p } }

private def loaded (frame : Nat) (x : XSt) (d i : Nat) : XSt :=
  (touch x (addr i) (slot frame i)).set d (word frame x i)

private theorem load_hit {frame x i} (h : Hit frame false (XSt.m x)) (r : 9980 ≤ i ∧ i ≤ 9999)
    (d : Nat) : load x d (addr i) = loaded frame x d i := by
  have eq : (x.set 16 (addr i)).m.reg 16 = addr i := by change (x.set ..).r 16 = _; simp
  have tr := translate (m := (x.set 16 (addr i)).m) h r
  simp only [load, exec1, x86, X86.step, eq, tr]
  simp only [XSt.r, X86.upd, ite_true]
  rfl

private theorem store_hit {frame x i} (h : Hit frame true (XSt.m x)) (r : 9980 ≤ i ∧ i ≤ 9999) :
    (store x 0 (addr i)).m.mem = X86.upd x.m.mem (slot frame i) (x.r 0) ∧
    Hit frame true (store x 0 (addr i)).m := by
  have eq : (x.set 16 (addr i)).m.reg 16 = addr i := by change (x.set ..).r 16 = _; simp
  have tr := translate (m := (x.set 16 (addr i)).m) h r
  simp only [store, exec1, x86, X86.step, eq, tr]
  exact ⟨rfl, h⟩

/-- The syscall answers are the only external choices in this fragment. -/
theorem Steps.unique {pc x a y b z events n} (first : Steps pc x a y events n)
    (second : Steps pc x b z events n) : a = b ∧ y = z := by
  induction first generalizing b z with
  | refl => cases second; exact ⟨rfl, rfl⟩
  | step atPC hop _ ih =>
    cases second with
    | step atPC' hop' tail =>
      cases Option.some.inj (atPC.symm.trans atPC')
      cases Option.some.inj (hop.symm.trans hop')
      exact ih tail
    | syscall atPC' _ =>
      cases Option.some.inj (atPC.symm.trans atPC')
      contradiction
  | syscall atPC _ ih =>
    cases second with
    | step atPC' hop _ =>
      cases Option.some.inj (atPC.symm.trans atPC')
      contradiction
    | syscall atPC' tail =>
      cases Option.some.inj (atPC.symm.trans atPC')
      exact ih tail

theorem Steps.trans {a b c x y z e f k n} (first : Steps a x b y e k)
    (last : Steps b y c z f n) : Steps a x c z (e ++ f) (k + n) := by
  induction first with
  | refl => simpa using last
  | step atPC hop _ ih => rw [Nat.add_right_comm]; exact .step atPC hop (ih last)
  | syscall atPC _ ih => rw [Nat.add_right_comm]; exact .syscall atPC (ih last)

private def dispatched (x : XSt) := ({ x with cf := false, zf := true } : XSt).set 3 (addr 9980)

private theorem dispatch {x : XSt} (cmd : x.r 2 = 4) :
    Steps 0x180 x 0x2ce (dispatched x) [] 7 := by
  let a := { x with cf := true, zf := false }
  let b := { x with cf := false, zf := false }
  let c := { x with cf := false, zf := true }
  refine .step (op := .cmp 64 2 7) (len := 4) (pc' := 0x184) (y := a) (fetched rfl) ?_ ?_
  · rw [tick, cmd]; rfl
  refine .step (op := .jae 0x166) (len := 6) (pc' := 0x18a) (y := a) (fetched rfl) rfl ?_
  refine .step (op := .cmp 32 2 1) (len := 3) (pc' := 0x18d) (y := b) (fetched rfl) ?_ ?_
  · rw [tick, show a.r 2 = 4 from cmd]; rfl
  refine .step (op := .je 0x116) (len := 6) (pc' := 0x193) (y := b) (fetched rfl) rfl ?_
  refine .step (op := .cmp 32 2 4) (len := 3) (pc' := 0x196) (y := c) (fetched rfl) ?_ ?_
  · rw [tick, show b.r 2 = 4 from cmd]; rfl
  refine .step (op := .je 0x12d) (len := 6) (pc' := 0x2c9) (y := c) (fetched rfl) rfl ?_
  exact .step (op := .mov 3 0x100137e0) (len := 5) (fetched rfl) rfl .refl

private structure Inputs (f : Nat) (mem regs : Nat → Nat) (x : XSt) : Prop where
  hit : Hit f false x.m
  ptr : x.r 3 = addr 9980
  memory : x.m.mem = mem
  registers : x.m.reg = regs

private theorem Inputs.read {f mem regs x} (h : Inputs f mem regs x) (pc d off len i : Nat)
    (atPC : code.lookup pc = some (.load d 3 off, len))
    (r : 9980 ≤ i ∧ i ≤ 9999 ∧ d ≠ 3) (ea : addr 9980 + off = addr i) :
    ∃ y, Steps pc x (pc + len) y [] 1 ∧ Inputs f mem (X86.upd regs d (mem (slot f i))) y := by
  refine ⟨loaded f x d i, .step (fetched atPC) ?_ .refl, h.hit, ?_, h.memory, ?_⟩
  · rw [tick, h.ptr, ea, load_hit h.hit ⟨r.1, r.2.1⟩]
  · rw [loaded, set_r, ite_eq_right (Ne.symm r.2.2)]; exact h.ptr
  · rw [← h.registers, ← h.memory]; rfl

private theorem start_inputs {x : XSt} {f} (hit : Hit f false x.m) :
    Inputs f x.m.mem (X86.upd x.m.reg 3 (addr 9980)) (dispatched x) := by
  refine ⟨hit, ?_, rfl, rfl⟩
  rw [dispatched, set_r, ite_eq_left rfl]

/-- All seven slots arrive at SYSCALL, including the sixth argument in R9.
The register bank, stack pointer and host memory base/limit are intact. -/
theorem handoff {f x} (cmd : XSt.r x 2 = 4) (hit : Hit f false x.m) :
    ∃ u, Steps 0x180 x 0x2e9 u [] 14 ∧ fetch 0x2e9 = some (.syscall, 2) ∧
      args u = request f x ∧ u.r 3 = addr 9980 ∧ u.m.mem = x.m.mem ∧
      u.r RSP = x.r RSP ∧ u.r 5 = x.r 5 ∧ u.r 14 = x.r 14 ∧ u.r 15 = x.r 15 := by
  have h := start_inputs hit
  obtain ⟨_, s0, h⟩ := h.read 0x2ce 0 0 3 9980 rfl (by decide) rfl
  obtain ⟨_, s1, h⟩ := h.read 0x2d1 7 8 4 9981 rfl (by decide) rfl
  obtain ⟨_, s2, h⟩ := h.read 0x2d5 6 16 4 9982 rfl (by decide) rfl
  obtain ⟨_, s3, h⟩ := h.read 0x2d9 2 24 4 9983 rfl (by decide) rfl
  obtain ⟨_, s4, h⟩ := h.read 0x2dd 10 32 4 9984 rfl (by decide) rfl
  obtain ⟨_, s5, h⟩ := h.read 0x2e1 8 40 4 9985 rfl (by decide) rfl
  obtain ⟨u, s6, h⟩ := h.read 0x2e5 9 48 4 9986 rfl (by decide) rfl
  have run := s0.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6)))))
  refine ⟨u, (dispatch cmd).trans run, fetched rfl, ?_, h.ptr, h.memory, ?_, ?_, ?_, ?_⟩
  · unfold args XSt.r; rw [h.registers]; rfl
  all_goals unfold XSt.r; rw [h.registers]; rfl

/-- The write hit survives the return store. This lets the next command
reuse the post-syscall mapping rather than assume a fresh hit. -/
theorem return_store_ready {u reply : XSt} {g : Nat} (ptr : u.r 3 = addr 9980)
    (hit : Hit g true reply.m) :
    ∃ z, Steps 0x2e9 u 0x2ef z [(args u, reply)] 2 ∧ fetch 0x2ef = some (.ret, 1) ∧
      z.m.mem = X86.upd reply.m.mem (slot g 9987) (reply.r 0) ∧
      z.m.reg = (resume u reply).m.reg ∧ Hit g true z.m := by
  let y := resume u reply
  have base : y.r 3 = addr 9980 := ptr
  have post := store_hit (i := 9987) (x := y) hit (by decide)
  refine ⟨store y 0 (addr 9987), .syscall (len := 2) (fetched rfl) ?_, fetched rfl,
    post.1, rfl, post.2⟩
  refine .step (op := .store 3 56 0) (len := 4) (fetched rfl) ?_ .refl
  change tick _ _ y = _
  rw [tick, base]; rfl

/-- Effect of the real `48 89 43 38` after `0f 05`, up to `c3`. -/
theorem return_store {u reply : XSt} {g : Nat} (ptr : u.r 3 = addr 9980)
    (hit : Hit g true reply.m) :
    ∃ z, Steps 0x2e9 u 0x2ef z [(args u, reply)] 2 ∧ fetch 0x2ef = some (.ret, 1) ∧
      z.m.mem = X86.upd reply.m.mem (slot g 9987) (reply.r 0) ∧
      z.m.reg = (resume u reply).m.reg := by
  obtain ⟨z, post, ret, mem, regs, _⟩ := return_store_ready ptr hit
  exact ⟨z, post, ret, mem, regs⟩

/-- One returning command 4 takes 16 steps to RET and emits exactly one
syscall with the numbers in RAM[9980..9986]. Even on failure the Linux
return bits overwrite RAM[9987], and no other physical word is touched by
the glue. In particular no identity translation or stable physical frame
across the kernel call is required. -/
theorem execute {x reply : XSt} {f g : Nat} (cmd : x.r 2 = 4)
    (entry : Hit f false x.m) (back : Hit g true reply.m) :
    ∃ z, Steps 0x180 x 0x2ef z [(request f x, reply)] 16 ∧ fetch 0x2ef = some (.ret, 1) ∧
      word g z 9987 = reply.r 0 ∧ (∀ a, a ≠ slot g 9987 → z.m.mem a = reply.m.mem a) ∧
      z.r RSP = x.r RSP ∧ z.r 5 = x.r 5 ∧ z.r 14 = x.r 14 ∧ z.r 15 = x.r 15 := by
  obtain ⟨u, pre, _, req, ptr, _, rsp, rbp, lim, ram⟩ := handoff cmd entry
  obtain ⟨z, post, ret, mem, regs⟩ := return_store ptr back
  rw [req] at post
  refine ⟨z, pre.trans post, ret, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [word, mem, X86.upd, ite_eq_left rfl]
  · intro a ne; rw [mem, X86.upd, ite_eq_right ne]
  all_goals unfold XSt.r; rw [regs]; assumption

end FormLang.Stage2.LinuxPort
