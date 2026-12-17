import FormLang.Stage2.HostedCompileRun
import FormLang.Stage2.HostedProofPort

/-!
# Input to slot 8 from `bootstrap/compile.form`

The source is ordinary host data. Reset, the nonempty copy loop and the
command store specify the whole mapped guest input. The reply is arbitrary:
this path does not grant the service permission to return a particular result.
-/
namespace FormLang.Stage2.HostedCompile.Assemble
open SelfHost SelfHost.Stage1 ProofDriver
open HostedProof (Guest Reset Dispatch reply reply_low guest_reply)

variable {s : St} {m g : RAM} {xs : List Nat} {i : Nat}

/-- The language-1 branch does not touch RAM, registers or the command port. -/
theorem raw (s : St) (serial : s.regs R.serial = 17825792) (lang : s.mem 17825792 = 1) :
    Run B.language s B.raw s [] := by
  have hit : s.mem (s.regs R.serial) = 1 := serial.symm ▸ lang
  have rd : s.regs R.serial < 33554432 := by omega
  exact Run.yes (l := .raw) (decide_eq_true hit) ⟨trivial,rd⟩ trivial Run.refl

structure Input (s : St) (xs : List Nat) : Prop where
  base : s.regs R.base = 17301504
  serial : s.regs R.serial = 17825792
  lang : s.mem 17825792 = 2
  source : At s.mem 3500000 xs
  len : s.regs R.n = xs.length
  pos : 0 < xs.length
  bound : xs.length ≤ 131072

/-- Both `assemble_input` and `compiler_input` have exactly this body. -/
def inputLoop (l : Label) (tail : Code) : Code :=
  .scalar (.store (.bin (.reg R.base) .add (.reg R.p)) (.load (.bin (.lit 3500000) .add (.reg R.p)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.n⟩ l.bytes :: tail

def counter (s : St) (m : RAM) (i : Nat) : St := setReg (serve s m) R.p i

theorem bump (s : St) (m : RAM) (i a x : Nat) :
    setReg (store (counter s m i) a x) R.p (i+1) = counter s (Isa.upd m a x) (i+1) := by
  refine NamedScalar.State.ext ?_ rfl
  funext r
  by_cases h : r = R.p <;> simp [counter,setReg,store,serve,HostPort.setReg,
    HostPort.store,HostPort.serve,h]

theorem back (l : Label) (tail : Code) (s : St) :
    Run (.branch ⟨.reg R.p,.lt,.reg R.n⟩ l.bytes :: tail) s
      (if s.regs R.p < s.regs R.n then l.cursor else tail) s [] := by
  split
  · rename_i more
    exact Run.yes (l := l) (decide_eq_true more) trivial trivial Run.refl
  · rename_i stop
    exact Run.no (decide_eq_false stop) trivial trivial Run.refl

private theorem inputStep (l : Label) (tail : Code) (shape : l.cursor = inputLoop l tail)
    (s : St) (m : RAM) (i : Nat) (base : s.regs R.base = 17301504) (small : i < 131072) :
    Run l.cursor (counter s m i) (if i+1 < s.regs R.n then l.cursor else tail)
      (counter s (Isa.upd m (s.regs R.base + i) (m (3500000 + i))) (i+1)) [] := by
  have off : s.regs R.base + i ≠ 9999 := by omega
  have dst : s.regs R.base + i < 2^64 := by omega
  have wr : s.regs R.base + i < 33554432 := by omega
  have src : 3500000 + i < 2^64 := by omega
  have rd : 3500000 + i < 33554432 := by omega
  have inc : i+1 < 2^64 := by omega
  rw [← bump]
  conv => arg 1; rw [shape]
  exact Run.store off ⟨trivial,trivial,dst⟩ ⟨⟨trivial,trivial,src⟩,rd⟩ wr
    (Run.assign ⟨trivial,trivial,inc⟩ (back l tail _))

private theorem inputSuffix (l : Label) (tail : Code) (shape : l.cursor = inputLoop l tail)
    (s : St) (base : s.regs R.base = 17301504) (data : At m (3500000 + i) xs)
    (len : i + xs.length = s.regs R.n) (bound : s.regs R.n ≤ 131072) :
    Run (if i < s.regs R.n then l.cursor else tail) (counter s m i) tail
      (counter s (write m (s.regs R.base + i) xs) (i + xs.length)) [] := by
  induction xs generalizing m i with
  | nil =>
    rw [ite_eq_right (show ¬ i < s.regs R.n from Nat.not_lt.mpr (Nat.le_of_eq len.symm))]
    exact Run.refl
  | cons x xs ih =>
    obtain ⟨head,rest⟩ := At_cons.mp data
    rw [List.length_cons] at len ⊢
    rw [ite_eq_left (show i < s.regs R.n by omega)]
    have step := inputStep l tail shape s m i base (by omega)
    rw [head] at step
    apply Run.silentThen step
    rw [write,Nat.add_assoc (s.regs R.base),show i + (xs.length+1) = i+1 + xs.length by omega]
    apply ih _ (by omega)
    rw [← Nat.add_assoc]
    exact At_upd_out rest (.inr (by omega))

/-- The trailing branch is tested after a store, so an empty input is not
admissible. The proof does not require a terminator in the host buffer. -/
theorem copyInput (l : Label) (tail : Code) (shape : l.cursor = inputLoop l tail) (s : St)
    (base : s.regs R.base = 17301504) (data : At m 3500000 xs) (len : s.regs R.n = xs.length)
    (pos : 0 < xs.length) (bound : xs.length ≤ 131072) :
    Run l.cursor (setReg (serve s m) R.p 0) tail (setReg (serve s (write m 17301504 xs)) R.p xs.length) [] := by
  simpa only [counter,len,ite_eq_left pos,Nat.zero_add,base] using
    inputSuffix l tail shape s base (i := 0) data ((Nat.zero_add _).trans len.symm) (len.symm ▸ bound)

/-- Zero padding is an effect of reset, not an assumption on old guest RAM. -/
theorem padded (xs : List Nat) : At (write (fun _ => 0) 524288 xs) 524288 (xs ++ [0]) := by
  rw [At_append,At_cons]
  exact ⟨write_at,write_out (.inr (Nat.le_refl _)),At_nil _ _⟩

def staged (m : RAM) (xs : List Nat) : RAM := write (reply m 1 (fun _ => 0)) 17301504 xs

def returned (s : St) (xs : List Nat) (g : RAM) : St :=
  counter s (reply (staged s.mem xs) 8 g) xs.length

theorem returned_low (s : St) (xs : List Nat) (g : RAM) (lo : i < 16777216) (off : i ≠ 9999) :
    (returned s xs g).mem i = s.mem i := by
  change reply (staged s.mem xs) 8 g i = _
  rw [reply_low _ _ _ lo off,staged,write_out (.inl (by omega)),reply_low _ _ _ lo off]

theorem returned_guest (s : St) (xs : List Nat) (g : RAM) : Guest (returned s xs g).mem g :=
  guest_reply _ _ _

/-- Two events, in order, with the input of the second computed from the
actual memory left by the first. No guest status or parsing hypothesis. -/
theorem invoke (pre : Input s xs) (g : RAM) :
    ∃ r d, Run B.language s B.after_309 (returned s xs g) [r,d] ∧ Reset r ∧
      Dispatch 8 (write (fun _ => 0) 524288 xs) g d := by
  let fresh := reply s.mem 1 (fun _ => 0)
  have data : At fresh 3500000 xs := by
    refine At_frame pre.source ?_
    intro k lo hi
    have := pre.bound
    exact reply_low _ _ _ (by omega) (by omega)
  have miss : s.mem (s.regs R.serial) ≠ 1 := by rw [pre.serial,pre.lang]; decide
  have rd : s.regs R.serial < 33554432 := by rw [pre.serial]; decide
  have first : Run B.language s B.assemble_input (counter s fresh 0)
      [⟨1,Isa.upd s.mem 9999 1,fresh⟩] :=
    Run.no (decide_eq_false miss) ⟨trivial,rd⟩ trivial
      (Run.call fresh (Run.assign trivial (Run.label Run.refl)))
  have copy := copyInput .assemble_input B.before_309 rfl s pre.base data pre.len pre.pos pre.bound
  have input : Guest (staged s.mem xs) (write (fun _ => 0) 524288 xs) :=
    (guest_reply s.mem 1 (fun _ => 0)).write 524288 xs
  refine ⟨_,_,Run.trans first (Run.silentThen copy ?_),HostedProof.reset s.mem,
    HostedProof.dispatch input 8 g⟩
  exact Run.call (reply (staged s.mem xs) 8 g) Run.refl

end FormLang.Stage2.HostedCompile.Assemble
