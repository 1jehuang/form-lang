import FormLang.Sys.TsoIpi

/-!
# Bare-metal IPI Bucket CAS loops

`scripts/check-tso-bucket.py` compiles the kernel's public Bucket methods
and compares both complete ELF text sections with these block encodings.
This is a small, manually lifted x86 profile, not a verified decoder, linker,
or rustc. Block offsets in hex. Assume Sys.Tso aligned WB atomics, RDI a
stable bucket (offsets 0,8,16,24 = tokens,burst,period,last), RSI the clock,
fixed configuration, no other writers or buffered aliases. Only the unreachable
period-zero panic path has relocations. Registers not live across cuts are
eliminated, flags are represented by unsigned conditions. Each cut contains
at most one shared mutable access. Local work can be paused arbitrarily.

We replay **all** projected locked operations as one straight-line TSO thread
per dynamic CAS, with operands supplied by the running blocks. This is a
projection, not preservation of CPU identity: read-only snapshots are modeled
by reading shared memory between steps. No progress, caller/debt, or whole
kernel link claim. No Verus assumptions.
-/
namespace FormLang.Sys.Tso.Ipi.BucketCode
open Isa

abbrev Mem := Nat → Nat
abbrev W := 2^64

/-- One live-register cut per loop head or shared load. `now` in the credit
    phase is a ghost tracking the promised floor (RSI is clobbered). -/
inductive Job where
  | refill (now : Nat)
  | claim (now rcx : Nat)
  | loadCredit (now rdx : Nat)
  | credit (now rdx rax : Nat)
  | take
  | debit (rax : Nat)
  | done

structure Out where
  mem : Mem
  next : Job
  grants : Nat := 0

/-- Block-specific lifting table. Each encoding is used both by the object
    check and by the executable cut semantics below. -/
structure Block (α : Type) where
  hex : String
  run : α

def locked (m : Mem) (a ax v : Nat) : Mem :=
  if m a = ax then upd m a v else m

-- 00: mov r9, r8, rcx; test r9; jne 50. Positive period only.
def entry : Block (Mem → Nat → Out) :=
  ⟨"4c8b4f104c8b4708488b4f184d85c9753f", fun m now => ⟨m, .claim now (m 0), 0⟩⟩

-- 30: xor edx; div r9; mov rax,rdx
def wide : Block (Nat → Nat → Nat) := ⟨"31d249f7f14889c2", fun ax p => ax / p⟩

-- 38: mov rdx,r10; imul; add; mov rcx,rax; lock cmpxchg; mov rax,rcx;
-- je 72, failure falls through to 50 with the returned last, NOT the load.
def advance : Block (Mem → Nat → Nat → Nat → Nat → Out) :=
  ⟨"4989d24d0fafd14901ca4889c8f04c0fb157184889c17422", fun m now cx dx p =>
    let r10 := ((dx * p) % W + cx) % W
    ⟨locked m 0 cx r10, if m 0 = cx then .loadCredit now dx else .claim now (m 0), 0⟩⟩

-- 50: sub, jbe a1, cmp, ja a1. OR and shift test the high halves.
-- jne 30, else xor edx; div r9d; mov eax,edx; jmp 38.
def compute : Block (Mem → Nat → Nat → Nat → Out) :=
  ⟨"4889f04829c876494939c177444889c24c09ca48c1ea2075c731d241f7f189c2ebc6", fun m now cx p =>
    let ax := now - cx
    if now ≤ cx then ⟨m, .done, 0⟩ else
    if p > ax then ⟨m, .done, 0⟩ else
    let dx := if (ax ||| p) >>> 32 ≠ 0 then wide.run ax p
              else (ax % 2^32) / (p % 2^32)
    advance.run m now cx dx p⟩

-- 72: mov (%rdi),%rax; nop
def loadTokens : Block (Mem → Nat → Nat → Out) :=
  ⟨"488b0766662e0f1f840000000000", fun m now dx => ⟨m, .credit now dx (m 1), 0⟩⟩

-- 80: unsigned cmovb, sub, wrapping add, cmp, cmovae, lock cmpxchg, jne 80
def addTokens : Block (Mem → Nat → Nat → Nat → Nat → Out) :=
  ⟨"4c39c04c89c1480f42c84c89c64829ce4801d14839f2490f43c8f0480fb10f75df", fun m now dx ax r8 =>
    let cx := if ax < r8 then ax else r8
    let si := r8 - cx
    let cx := if dx ≥ si then r8 else (cx + dx) % W
    ⟨locked m 1 ax cx, if m 1 ≠ ax then .credit now dx (m 1) else .done, 0⟩⟩

def startTake : Block (Mem → Out) :=
  ⟨"488b07666666662e0f1f840000000000", fun m => ⟨m, .debit (m 1), 0⟩⟩

-- 10: save rcx; test; je 26; lea -1; mov; lock cmpxchg; jne 10
-- 26: test rcx; setne al; ret
def subtract : Block (Mem → Nat → Out) :=
  ⟨"4889c14885c0740e488d51ff4889c8f0480fb11775ea4885c90f95c0c3", fun m ax =>
    if ax = 0 then ⟨m, .done, 0⟩ else
    let m' := locked m 1 ax (ax - 1)
    if m 1 ≠ ax then ⟨m', .debit (m 1), 0⟩ else ⟨m', .done, 1⟩⟩

def refillHex := entry.hex ++ "4839ce0f868700000050488d3d00000000ff15000000000f1f840000000000" ++
  wide.hex ++ advance.hex ++ compute.hex ++ loadTokens.hex ++ addTokens.hex ++ "c3"
def takeHex := startTake.hex ++ subtract.hex

def tick (cap p : Nat) (m : Mem) : Job → Out
  | .refill now => entry.run m now
  | .claim now l => compute.run m now l p
  | .loadCredit now k => loadTokens.run m now k
  | .credit now k t => addTokens.run m now k t cap
  | .take => startTake.run m
  | .debit t => subtract.run m t
  | .done => ⟨m, .done, 0⟩

private theorem div_paths (d p : Nat) :
    (if (d ||| p) >>> 32 ≠ 0 then wide.run d p else (d % 2^32) / (p % 2^32)) = d / p := by
  split
  · rfl
  · rename_i h
    rw [Nat.shiftRight_eq_div_pow] at h
    have hl : d ||| p < 2^32 := by omega
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.left_le_or hl),
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.right_le_or hl)]

theorem claim_loop {m : Mem} {cap now l p : Nat} (hp : 0 < p) (hw : now < W) :
    tick cap p m (.claim now l) =
      if p ≤ now - l then
        let k := mint l now p
        ⟨locked m 0 l (l + k*p), if m 0 = l then .loadCredit now k else .claim now (m 0), 0⟩
      else ⟨m, .done, 0⟩ := by
  simp only [tick, compute, div_paths, advance, mint]
  have := Nat.div_mul_le_self (now-l) p
  by_cases h : p ≤ now - l
  · rw [ite_eq_right (show ¬ now ≤ l by omega), ite_eq_right (show ¬ p > now-l by omega), ite_eq_left h]
    rw [Nat.mod_eq_of_lt (show (now-l)/p*p < W by omega),
        Nat.mod_eq_of_lt (show (now-l)/p*p+l < W by omega), Nat.add_comm]
  · rw [ite_eq_right h]; split <;> simp [show p > now-l by omega]

theorem credit_loop {m : Mem} {cap p now k t : Nat} (hw : cap < W) :
    tick cap p m (.credit now k t) =
    ⟨locked m 1 t (min cap (t+k)), if m 1 ≠ t then .credit now k (m 1) else .done, 0⟩ := by
  simp only [tick, addTokens]
  congr 2
  split <;> split <;> try omega
  rw [Nat.mod_eq_of_lt (show t+k < W by omega)]; omega

/-- Quantification over the unexecuted suffix lets each next instruction
    extend a single history, rather than resetting memory after each CAS. -/
def Replay (s b cap p hi : Nat) (m : Mem) (g u : Nat) :=
  ∀ tail : List Th, ∃ front z n, History s b cap p hi ⟨front ++ tail, m⟩ g u z n

variable {s b cap p hi g u : Nat} {m : Mem}

private theorem append_cas (h : Replay s b cap p hi m g u) (a e v : Nat) (tail : List Th) :
    ∃ c front z n, History s b cap p hi c g u z n ∧ c.mem = m ∧
      Cas c ⟨front ++ tail, locked m a e v⟩ a e v (m a) := by
  let r := fun i : Nat => if i = 1 then a else if i = 2 then e else v
  let th : Th := ⟨[.cmpxchg 4 1 2 3], r, []⟩
  let t := upd r 4 (m a)
  obtain ⟨f, z, n, hh⟩ := h (th :: tail)
  refine ⟨_, f ++ [⟨[], t, []⟩], z, n, hh, rfl, f.length, by simp, [], r, [], t,
    ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simp [List.getElem_append_right, th]
  · simp [List.set_append_right]

/-- The outstanding units belong exactly to in-flight credit loops. -/
def units : Job → Nat
  | .loadCredit _ k | .credit _ k _ => k
  | _ => 0

def pending (js : List Job) := (js.map units).sum

def Ready (hi p : Nat) (m : Mem) : Job → Prop
  | .refill now => now ≤ hi
  | .claim now l => now ≤ hi ∧ l ≤ m 0
  | .loadCredit now _ | .credit now _ _ => now < m 0 + p
  | _ => True

/-- At a return from a refill the demanded periods have been claimed. -/
def Floor (p : Nat) (m : Mem) : Job → Prop
  | .refill now | .claim now _ | .loadCredit now _ | .credit now _ _ => now < m 0 + p
  | _ => True

structure Config (s b cap p hi : Nat) : Prop where
  start : s ≤ cap
  base : b ≤ hi
  positive : 0 < p
  period : p < W
  clock : hi < W
  burst : cap < W

private theorem one (cfg : Config s b cap p hi) (j : Job) (hj : Ready hi p m j)
    (h : Replay s b cap p hi m g (u + units j)) :
    let o := tick cap p m j
    Replay s b cap p hi o.mem (g + o.grants) (u + units o.next) ∧
    m 0 ≤ o.mem 0 ∧ Ready hi p o.mem o.next ∧ (o.next = .done → Floor p o.mem j) := by
  have hp := cfg.positive
  cases j with
  | done => exact ⟨h, Nat.le_refl _, trivial, fun _ => trivial⟩
  | refill now => exact ⟨h, Nat.le_refl _, ⟨hj, Nat.le_refl _⟩, by simp [tick,entry]⟩
  | take => exact ⟨h, Nat.le_refl _, trivial, fun _ => trivial⟩
  | loadCredit now k => exact ⟨h, Nat.le_refl _, hj, fun _ => hj⟩
  | claim now l =>
    obtain ⟨hn, hl⟩ := (show now ≤ hi ∧ l ≤ m 0 from hj)
    rw [claim_loop hp (Nat.lt_of_le_of_lt hn cfg.clock)]
    split
    · rename_i he
      let k := mint l now p
      have hk : 0 < k := Nat.div_pos he hp
      have hh : Replay s b cap p hi (locked m 0 l (l+k*p)) g (u + if m 0 = l then k else 0) := by
        intro tail
        obtain ⟨c, f, z, n, hist, _, cas⟩ := append_cas h 0 l (l+k*p) tail
        exact ⟨f, z, _, hist.claim hn rfl hk cas⟩
      have hf : now < l+k*p+p := refill_floor hp
      by_cases e : m 0 = l
      · simp [locked, e, units, Ready, upd, k] at hh ⊢
        exact ⟨hh, hf⟩
      · simp [locked, e, units, Ready] at hh ⊢
        exact ⟨hh, hn⟩
    · exact ⟨h, Nat.le_refl _, trivial, fun _ => by simp only [Floor]; omega⟩
  | credit now k t =>
    rw [credit_loop cfg.burst]
    have hh : Replay s b cap p hi (locked m 1 t (min cap (t+k))) g
        (u+k - if m 1 = t then k else 0) := by
      intro tail
      obtain ⟨c, f, z, n, hist, _, cas⟩ := append_cas h 1 t (min cap (t+k)) tail
      exact ⟨f, _, n, hist.credit (Nat.le_add_left k u) cas⟩
    by_cases e : m 1 = t <;> simp [locked, e, units, Ready, Floor, upd] at hh hj ⊢ <;>
      exact ⟨hh, hj⟩
  | debit t =>
    simp only [tick, subtract]
    split
    · exact ⟨h, Nat.le_refl _, trivial, fun _ => trivial⟩
    · have hh : Replay s b cap p hi (locked m 1 t (t-1))
          (g + if m 1 = t then 1 else 0) u := by
        intro tail
        obtain ⟨c, f, z, n, hist, _, cas⟩ := append_cas h 1 t (t-1) tail
        exact ⟨f, z, n, hist.take (by omega) cas⟩
      by_cases e : m 1 = t <;> simp [locked, e, units, Ready, Floor, upd] at hh ⊢ <;> exact hh

/-- Arbitrarily interleaved invocations. No CAS operands, ownership tokens,
    retry counts, success bits or history annotations required as input. -/
inductive Execution (stepFn : Nat → Nat → Mem → Job → Out) (s b cap p hi : Nat) : Mem → List Job → Nat → Prop
  | init {m : Mem} : m 0 = b → m 1 = s → Execution stepFn s b cap p hi m [] 0
  | refill {m js g now} : Execution stepFn s b cap p hi m js g → now ≤ hi →
      Execution stepFn s b cap p hi m (.refill now :: js) g
  | take {m js g} : Execution stepFn s b cap p hi m js g → Execution stepFn s b cap p hi m (.take :: js) g
  | step {m g j left right} : Execution stepFn s b cap p hi m (left ++ j :: right) g →
      Execution stepFn s b cap p hi (stepFn cap p m j).mem (left ++ (stepFn cap p m j).next :: right)
        (g + (stepFn cap p m j).grants)

abbrev Run := Execution tick

variable {js : List Job}

private theorem cut (left right : List Job) (j : Job) :
    pending (left ++ j :: right) = pending (left ++ right) + units j := by
  simp [pending, List.sum_append]; omega

private theorem invariant (cfg : Config s b cap p hi) (r : Run s b cap p hi m js g) :
    Replay s b cap p hi m g (pending js) ∧ ∀ j ∈ js, Ready hi p m j := by
  induction r with
  | init hl ht => exact ⟨fun _ => ⟨[], 0, 0, .init hl ht⟩, by simp⟩
  | refill _ hn ih => simpa [pending, units, Ready] using And.intro ih.1 (And.intro hn ih.2)
  | take _ ih => simpa [pending, units, Ready] using ih
  | @step m g j left right _ ih =>
    rw [cut] at ih ⊢
    obtain ⟨hr, hle, hj, _⟩ := one cfg j (ih.2 j (by simp)) ih.1
    refine ⟨hr, fun x hx => ?_⟩
    simp only [List.mem_append, List.mem_cons] at hx
    by_cases e : x = (tick cap p m j).next
    · exact e.symm ▸ hj
    have old := ih.2 x (by simp only [List.mem_append, List.mem_cons]; grind)
    cases x <;> simp [Ready] at old ⊢ <;> omega

/-- Every finite machine prefix, including arbitrarily many unsuccessful
    retries, replays in the existing TsoIpi history with exact pending sum. -/
theorem replay (cfg : Config s b cap p hi) (r : Run s b cap p hi m js g) :
    ∃ ths z n, History s b cap p hi ⟨ths, m⟩ g (pending js) z n := by
  obtain ⟨f, z, n, h⟩ := (invariant cfg r).1 []
  exact ⟨_, z, n, h⟩

theorem grants_bound (cfg : Config s b cap p hi) (r : Run s b cap p hi m js g) :
    g ≤ s + (hi-b)/p ∧ m 1 ≤ cap ∧ ∃ z n, g + m 1 + pending js + z = s+n ∧
      m 0 = b+n*p ∧ m 0 ≤ hi := by
  obtain ⟨_, z, n, hist⟩ := replay cfg r
  obtain ⟨hc, ht, hl, hh⟩ := quota_conservation hist cfg.start cfg.base
  exact ⟨quota_bound hist cfg.start cfg.base cfg.positive, ht, z, n, hc, hl, hh⟩

theorem exit_floor {j : Job} (cfg : Config s b cap p hi) (r : Run s b cap p hi m js g)
    (hj : j ∈ js) (ret : (tick cap p m j).next = .done) :
    Floor p (tick cap p m j).mem j := by
  obtain ⟨l, r', e⟩ := List.append_of_mem hj
  obtain ⟨h, hv⟩ := invariant cfg r
  rw [e, cut] at h
  exact (one cfg j (hv j hj) h).2.2.2 ret

/-- Same losing 25-cycle caller as `Ipi.refillRace`, with its actual retry
    target and new quotient. No intervening operations in this suffix. -/
theorem retry_25 :
    let a := tick 3 10 (fun _ => 10) (.claim 25 0)
    let b := tick 3 10 a.mem a.next
    a.next = .claim 25 10 ∧ b.mem 0 = 20 ∧ b.next = .loadCredit 25 1 := by
  -- Decidable equality on job constructors is not needed.
  exact ⟨rfl, rfl, rfl⟩

/-! ## Linked BIOS `ipi_quota::pay_debt` (release LTO)

Offsets relative to pay_debt. From the first period load (+cf) through
both take continuations (+b0 = wait, +1a8 = pay). Register renaming from
standalone refill: RSI→RDI, R8→RSI, R9→R8, R10→R9. The take uses RCX for
desired and tests RAX directly. The loops no longer have a RET between
them: project each as its own invocation, allowing arbitrary interference
between them. Fixed code, ordinary unexceptional x86 semantics and the
manually lifted nonbranch instructions are trusted. We check all RIP
operands against BUCKET and compute all CAS branch destinations from code.
-/
namespace Bios

abbrev Bytes := List Nat

private def rip (next dst : Nat) : Bytes :=
  let d := dst - next
  [d%256, d/256%256, d/65536%256, d/16777216%256]

-- Pinned non-relocated instructions, with positive RIP-relative disp32.
def image (base bucket : Nat) : Bytes :=
  [0x4c,0x8b,0x05] ++ rip (base+0xd6) (bucket+16) ++ -- cf mov    BUCKET+16
  [0x48,0x8b,0x35] ++ rip (base+0xdd) (bucket+8) ++ -- d6 mov    BUCKET+8
  [0x48,0x8b,0x0d] ++ rip (base+0xe4) (bucket+24) ++ -- dd mov    BUCKET+24
  [0x4d,0x85,0xc0] ++ -- e4 test   %r8,%r8
  [0x75,0x3a] ++ -- e7 jne    139963
  [0x48,0x39,0xcf] ++ -- e9 cmp    %rcx,%rdi
  [0x0f,0x86,0x93,0x00,0x00,0x00] ++ -- ec jbe    1399c5
  [0xe9,0xda,0x00,0x00,0x00] ++ -- f2 jmp    139a11
  [0x66,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00] ++ -- f7 nopw   0x0(%rax,%rax,1)
  [0x31,0xd2] ++ -- 100 xor    %edx,%edx
  [0x49,0xf7,0xf0] ++ -- 102 div    %r8
  [0x48,0x89,0xc2] ++ -- 105 mov    %rax,%rdx
  [0x49,0x89,0xd1] ++ -- 108 mov    %rdx,%r9
  [0x4d,0x0f,0xaf,0xc8] ++ -- 10b imul   %r8,%r9
  [0x49,0x01,0xc9] ++ -- 10f add    %rcx,%r9
  [0x48,0x89,0xc8] ++ -- 112 mov    %rcx,%rax
  [0xf0,0x4c,0x0f,0xb1,0x0d] ++ rip (base+0x11e) (bucket+24) ++ -- 115 lock cmpxchg %r9,BUCKET+24
  [0x48,0x89,0xc1] ++ -- 11e mov    %rax,%rcx
  [0x74,0x2d] ++ -- 121 je     139990
  [0x48,0x89,0xf8] ++ -- 123 mov    %rdi,%rax
  [0x48,0x29,0xc8] ++ -- 126 sub    %rcx,%rax
  [0x76,0x5a] ++ -- 129 jbe    1399c5
  [0x49,0x39,0xc0] ++ -- 12b cmp    %rax,%r8
  [0x77,0x55] ++ -- 12e ja     1399c5
  [0x48,0x89,0xc2] ++ -- 130 mov    %rax,%rdx
  [0x4c,0x09,0xc2] ++ -- 133 or     %r8,%rdx
  [0x48,0xc1,0xea,0x20] ++ -- 136 shr    $0x20,%rdx
  [0x75,0xc4] ++ -- 13a jne    139940
  [0x31,0xd2] ++ -- 13c xor    %edx,%edx
  [0x41,0xf7,0xf0] ++ -- 13e div    %r8d
  [0x89,0xc2] ++ -- 141 mov    %eax,%edx
  [0xeb,0xc3] ++ -- 143 jmp    139948
  [0x66,0x66,0x2e,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00] ++ -- 145 data16 cs nopw 0x0(%rax,%rax,1)
  [0x48,0x8b,0x05] ++ rip (base+0x157) (bucket+0) ++ -- 150 mov    BUCKET+0
  [0x66,0x0f,0x1f,0x84,0x00,0x00,0x00,0x00,0x00] ++ -- 157 nopw   0x0(%rax,%rax,1)
  [0x48,0x39,0xf0] ++ -- 160 cmp    %rsi,%rax
  [0x48,0x89,0xf1] ++ -- 163 mov    %rsi,%rcx
  [0x48,0x0f,0x42,0xc8] ++ -- 166 cmovb  %rax,%rcx
  [0x48,0x89,0xf7] ++ -- 16a mov    %rsi,%rdi
  [0x48,0x29,0xcf] ++ -- 16d sub    %rcx,%rdi
  [0x48,0x01,0xd1] ++ -- 170 add    %rdx,%rcx
  [0x48,0x39,0xfa] ++ -- 173 cmp    %rdi,%rdx
  [0x48,0x0f,0x43,0xce] ++ -- 176 cmovae %rsi,%rcx
  [0xf0,0x48,0x0f,0xb1,0x0d] ++ rip (base+0x183) (bucket+0) ++ -- 17a lock cmpxchg %rcx,BUCKET+0
  [0x75,0xdb] ++ -- 183 jne    1399a0
  [0x48,0x8b,0x05] ++ rip (base+0x18c) (bucket+0) ++ -- 185 mov    BUCKET+0
  [0x0f,0x1f,0x40,0x00] ++ -- 18c nopl   0x0(%rax)
  [0x48,0x85,0xc0] ++ -- 190 test   %rax,%rax
  [0x0f,0x84,0x17,0xff,0xff,0xff] ++ -- 193 je     1398f0
  [0x48,0x8d,0x48,0xff] ++ -- 199 lea    -0x1(%rax),%rcx
  [0xf0,0x48,0x0f,0xb1,0x0d] ++ rip (base+0x1a6) (bucket+0) ++ -- 19d lock cmpxchg %rcx,BUCKET+0
  [0x75,0xe8] -- 1a6 jne    1399d0

/-- PC after a taken rel8. -/
def dst (bytes : Bytes) (pc : Nat) :=
  let d := bytes[pc+1-0xcf]?.getD 0
  if d < 128 then pc+2+d else pc+2+d-256

def accept (base bucket : Nat) (bytes : Bytes) : Bool :=
  decide (base + 0x1a6 ≤ bucket ∧ bucket + 24 < base + 2^31 ∧ bucket + 32 ≤ W ∧
    bucket % 8 = 0 ∧ bytes = image base bucket ∧
    dst bytes 0x121 = 0x150 ∧ dst bytes 0x183 = 0x160 ∧ dst bytes 0x1a6 = 0x190)

/-- Use ZF and the actual encoded destinations to select each continuation.
    The remaining fixed straight-line and pre-CAS blocks share the lifts above. -/
def retire (bytes : Bytes) (cap p : Nat) (m : Mem) : Job → Out
  | .claim now l =>
    let ax := now - l
    if now ≤ l then ⟨m, .done, 0⟩ else
    if p > ax then ⟨m, .done, 0⟩ else
    let dx := if (ax ||| p) >>> 32 ≠ 0 then wide.run ax p else (ax % 2^32) / (p % 2^32)
    let pc := if m 0 = l then dst bytes 0x121 else 0x123
    ⟨locked m 0 l ((dx*p%W+l)%W), if pc = 0x150 then .loadCredit now dx else .claim now (m 0), 0⟩
  | .credit now k t =>
    let pc := if m 1 ≠ t then dst bytes 0x183 else 0x185
    ⟨(addTokens.run m now k t cap).mem, if pc = 0x160 then .credit now k (m 1) else .done, 0⟩
  | .debit t =>
    if t = 0 then ⟨m, .done, 0⟩ else
    let pc := if m 1 ≠ t then dst bytes 0x1a6 else 0x1a8
    let m' := locked m 1 t (t-1)
    if pc = 0x190 then ⟨m', .debit (m 1), 0⟩ else ⟨m', .done, 1⟩
  | j => tick cap p m j

theorem branches {base bucket bytes} (ok : accept base bucket bytes) : retire bytes = tick := by
  obtain ⟨_, _, _, _, _, h, c, d⟩ := of_decide_eq_true ok
  funext cap p m j
  cases j with
  | claim now l => by_cases e : m 0 = l <;> simp [retire, tick, compute, advance, h, e]
  | credit now k t => by_cases e : m 1 = t <;> simp [retire, tick, addTokens, c, e]
  | debit t => by_cases e : m 1 = t <;> simp [retire, tick, subtract, d, e]
  | _ => rfl

theorem certificate {base bucket bytes} (ok : accept base bucket bytes)
    (cfg : Config s b cap p hi) (r : Execution (retire bytes) s b cap p hi m js g) :
    (∃ ths z n, History s b cap p hi ⟨ths, m⟩ g (pending js) z n) ∧
    g ≤ s + (hi-b)/p ∧ ∀ j ∈ js, (retire bytes cap p m j).next = .done →
      Floor p (retire bytes cap p m j).mem j := by
  rw [branches ok] at r ⊢
  exact ⟨replay cfg r, (grants_bound cfg r).1, fun _ => exit_floor cfg r⟩

end Bios
end FormLang.Sys.Tso.Ipi.BucketCode
