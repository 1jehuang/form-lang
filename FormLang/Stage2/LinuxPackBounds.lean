import FormLang.Stage2.LinuxPackDispatch

/-! Unsigned bounds are on *word indices*, even for the narrow buffer.
The two unscaled LEAs really can wrap on rejected requests. Only the
separate RCX comparison permits interpreting all five tests over ℕ. -/
namespace FormLang.Stage2.LinuxPack
open Backend.X64
open LinuxSeed (hostWords hostBase)
open LinuxPort (addr)

def Request.Bounds (q : Request) : Prop :=
  q.dst < hostWords ∧ q.src < hostWords ∧
  q.dst + q.count ≤ hostWords ∧ q.src + q.count ≤ hostWords

theorem bounds_exact (q : Request) : q.Bounds ↔
    q.dst < hostWords ∧ q.src < hostWords ∧ (q.dst+q.count)%2^64 ≤ hostWords ∧
      (q.src+q.count)%2^64 ≤ hostWords ∧ q.count ≤ hostWords := by
  unfold Request.Bounds hostWords
  constructor
  · rintro ⟨a,b,c,d⟩
    rw [Nat.mod_eq_of_lt (show q.dst+q.count < 2^64 by omega),
      Nat.mod_eq_of_lt (show q.src+q.count < 2^64 by omega)]
    exact ⟨a,b,c,d,by omega⟩
  · rintro ⟨a,b,c,d,e⟩
    rw [Nat.mod_eq_of_lt (show q.dst+q.count < 2^64 by omega)] at c
    rw [Nat.mod_eq_of_lt (show q.src+q.count < 2^64 by omega)] at d
    exact ⟨a,b,c,d⟩

theorem Stable.cmd {x y} (d : Stable x y) : y.r 2 = x.r 2 :=
  d.regs 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem Stable.limit {x y} (d : Stable x y) : y.r 14 = x.r 14 :=
  d.regs 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem Stable.base {x y} (d : Stable x y) : y.r 15 = x.r 15 :=
  d.regs 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A segment with one fall-through and a shared `bad` target. No memory
write on either path. In particular a failed early check need not execute
any of the later checks. -/
structure Gate (a : Nat) (x : XSt) (b : Nat) (y : XSt) (P : Prop) : Prop where
  dry : Dry x y
  pass : P → Steps a x b y
  fail : ¬P → ∃ z, Steps a x 0x16d z ∧ Dry x z

theorem Gate.chain {a b c x y z P Q} (h : Gate a x b y P) (g : Gate b y c z Q) :
    Gate a x c z (P ∧ Q) := by
  refine ⟨h.dry.trans g.dry,fun ok => (h.pass ok.1).trans (g.pass ok.2),?_⟩
  intro bad
  by_cases ok : P
  · obtain ⟨u,s,d⟩ := g.fail (fun t => bad ⟨ok,t⟩)
    exact ⟨u,(h.pass ok).trans s,h.dry.trans d⟩
  · exact h.fail ok

theorem Gate.prepend {a b c x y z P} (g : Gate b y c z P) (s : Steps a x b y) (d : Dry x y) :
    Gate a x c z P := by
  refine ⟨d.trans g.dry,fun ok => s.trans (g.pass ok),?_⟩
  intro bad
  obtain ⟨_,t,u⟩ := g.fail bad
  exact ⟨_,s.trans t,d.trans u⟩

private theorem check (x : XSt) (pc r v : Nat) (cc : Cond) (rel : Int) (P : Prop)
    (f : code.lookup pc = some (.cmpR r 14,3)) (g : code.lookup (pc+3) = some (.jcc cc rel,2))
    (dest : target (pc+3+2) rel = 0x16d) (lhs : x.r r = v) (rhs : x.r 14 = hostWords)
    (test : taken (flags x v hostWords) cc = true ↔ ¬P) :
    Gate pc x (pc+5) (flags x v hostWords) P := by
  let y := flags x v hostWords
  have s : Steps pc x (pc+3) y := one f (by rw [tick,lhs,rhs])
  refine ⟨.flags .., fun ok => s.trans (one g ?_), fun bad => ⟨y, s.trans (one g ?_), .flags ..⟩⟩
  · rw [tick, ite_eq_right (show ¬taken y cc = true from fun h => test.mp h ok)]
  · rw [tick, ite_eq_left (test.mpr bad),dest]

private def sumState (x : XSt) (v n : Nat) := x.set 0 ((v+n)%2^64)

private theorem checkSum (x : XSt) (pc r v n : Nat) (rel : Int)
    (lea : code.lookup pc = some (.lea 0 r 1 1,4))
    (f : code.lookup (pc+4) = some (.cmpR 0 14,3))
    (g : code.lookup (pc+4+3) = some (.jcc .above rel,2))
    (dest : target (pc+4+3+2) rel = 0x16d) (lhs : x.r r = v) (rcx : x.r 1 = n)
    (rhs : x.r 14 = hostWords) :
    Gate pc x (pc+9) (flags (sumState x v n) ((v+n)%2^64) hostWords) ((v+n)%2^64 ≤ hostWords) := by
  have s : Steps pc x (pc+4) (sumState x v n) := one lea (by rw [tick,lhs,rcx,Nat.one_mul]; rfl)
  apply (check (sumState x v n) (pc+4) 0 ((v+n)%2^64) .above rel _ f g dest rfl rhs ?_).prepend s
  · exact .set _ _ _ (by decide)
  · simp [taken,flags]; omega

private theorem bounds {x q} (args : Args q x) (limit : x.r 14 = hostWords) :
    ∃ y, Gate 0x1c6 x 0x1e7 y q.Bounds ∧ Args q y := by
  let a := flags x q.dst hostWords
  let b := flags a q.src hostWords
  let c := flags (sumState b q.dst q.count) ((q.dst+q.count)%2^64) hostWords
  let d := flags (sumState c q.src q.count) ((q.src+q.count)%2^64) hostWords
  have s := check x 0x1c6 7 q.dst .aboveEq (-94) (q.dst < hostWords) rfl rfl rfl args.dst limit
    (by simp [taken,flags])
  have t := check a 0x1cb 6 q.src .aboveEq (-99) (q.src < hostWords) rfl rfl rfl args.src limit
    (by simp [taken,flags])
  have u := checkSum b 0x1d0 7 q.dst q.count (-108) rfl rfl rfl rfl args.dst args.count limit
  have v := checkSum c 0x1d9 6 q.src q.count (-117) rfl rfl rfl rfl args.src args.count limit
  have w := check d 0x1e2 1 q.count .above (-122) (q.count ≤ hostWords) rfl rfl rfl args.count limit
    (by simp [taken,flags]; omega)
  rw [bounds_exact]
  exact ⟨_,s.chain (t.chain (u.chain (v.chain w))),⟨args.base,args.src,args.count,args.dst⟩⟩

theorem dispatch_bounds {f q x} (h : Entry f q x) :
    ∃ y, Gate 0x180 x 0x1e7 y q.Bounds ∧ Args q y := by
  obtain ⟨_,s,d,args⟩ := dispatch h
  obtain ⟨y,g,regs⟩ := bounds args (d.limit.trans h.limit)
  exact ⟨y,g.prepend s d,regs⟩

structure Ready (q : Request) (y : XSt) : Prop where
  src : y.r 6 = addr q.src
  dst : y.r 7 = addr q.dst
  count : y.r 1 = q.count
  width : y.r 8 = q.width
  cmd : y.r 2 = q.dir.id
  df : y.df = false

private theorem scale (x : XSt) (pc r i : Nat) (f : code.lookup pc = some (.lea r 15 r 8,4))
    (reg : x.r r = i) (base : x.r 15 = hostBase) (small : i < hostWords) :
    Steps pc x (pc+4) (x.set r (addr i)) := by
  have room : hostBase + 8*i < 2^64 := by unfold hostBase hostWords at *; omega
  apply one f
  rw [tick,reg,base,Nat.mod_eq_of_lt room]; rfl

/-- Scale both indices only after passing the bounds. The width is loaded
before the zero-count shortcut, but need not be valid in that case. -/
theorem prepare {f q x} (h : Entry f q x) (ok : q.Bounds) :
    ∃ y, Steps 0x180 x 0x1f6 y ∧ Dry x y ∧ Ready q y := by
  obtain ⟨a,g,args⟩ := dispatch_bounds h
  have base := g.dry.base.trans h.base
  let b := a.set 7 (addr q.dst)
  let c := b.set 6 (addr q.src)
  have s := scale a 0x1e7 7 q.dst rfl args.dst base ok.1
  have t := scale b 0x1eb 6 q.src rfl args.src base ok.2.1
  have dc : Dry x c := (g.dry.trans (.set _ _ _ (by decide))).trans (.set _ _ _ (by decide))
  obtain ⟨y,u,dy,ry⟩ := load_arg (x := c) 0x1ef 7 8 144 9998 q.width rfl (dc.port h.page)
    args.base (by decide) rfl ((dc.word ..).trans h.width) h.cells.2.2.2 (by decide)
  have d := dc.trans dy
  refine ⟨y,(g.pass ok).trans (s.trans (t.trans u)),d,⟨?_,?_,?_,?_,d.cmd.trans h.cmd,d.df.trans h.df⟩⟩
  all_goals simp [ry,c,b,args.count]

end FormLang.Stage2.LinuxPack
