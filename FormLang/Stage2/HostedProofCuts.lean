import FormLang.Stage2.HostedProofPort

/-! Cut points of the slot 21 path. Jobs are anchored by their original
kind-cell address `a` and the number `n` of names accepted before this job.
None of these assertions prescribes future control flow or service results. -/
namespace FormLang.Stage2.HostedProof
open SelfHost SelfHost.Stage1 ProofDriver ProofJobs

/-- These three equalities and two bounds are recovered from the actual
preparation and module envelope. Header bounds alone do not give separation. -/
structure Layout (h : RAM) : Prop where
  bounded : header h = true
  jobs : h 12000 = 1000000
  image : h 12002 = 2100000
  count : h 12004 ≤ 131072

/-- Host words outside all mutable areas: command/argument ports, status,
report fragments, validated-frame scratch, the complete guest window,
and implementation evidence (one image word and 27 result words). The
header, gap words and original image remain protected. -/
def Protected (i : Nat) : Prop :=
  (i < 9996 ∨ 9999 < i) ∧ (i < 12005 ∨ 12011 < i) ∧ (i < 12100 ∨ 12118 < i) ∧
  (i < 4000000 ∨ 6000000 ≤ i) ∧ i < 16777216 ∧
  i ≠ 12016 ∧ (i < 12020 ∨ 12046 < i)

def Preserved (h m : RAM) : Prop := ∀ i, Protected i → m i = h i

/-- Outputs of the implementation-link pass. The parser may write the image
receipt and a checked affine job may classify one of the 27 registers. -/
def ResultCell (i : Nat) : Prop := i = 12016 ∨ 12020 ≤ i ∧ i ≤ 12046

def SameResults (m u : RAM) : Prop := ∀ i, ResultCell i → u i = m i

theorem SameResults.refl {m : RAM} : SameResults m m := fun _ _ => rfl

theorem SameResults.trans {m u v : RAM} (a : SameResults m u) (b : SameResults u v) :
    SameResults m v := fun i h => (b i h).trans (a i h)

def fragments : Cells := [99,104,101,99,107,101,100,32,32,98,121,32]

structure Keep (h m : RAM) : Prop where
  same : Preserved h m
  fixed : At m 12100 fragments

structure Clear (m : RAM) : Prop where
  verdict : m 12005 = 0
  code : m 12008 = 0
  index : m 12009 = 0
  start : m 12010 = 0
  size : m 12011 = 0

structure Regs (h : RAM) (n : Nat) (s : St) : Prop where
  checked : s.regs R.checked = n
  base : s.regs R.base = 17301504
  «end» : s.regs R.end = h 12001
  image : s.regs R.image = h 12002
  size : s.regs R.size = h 12003
  budget : s.regs R.budget = ProofJobs.budget (large (h 12012))

def textAt (a : Nat) (j : Job) := a + j.heading.length + 1
def stopAt (a : Nat) (j : Job) := textAt a j + j.text.length
def nextAt (a : Nat) (j : Job) := stopAt a j + 1

structure Context (h : RAM) (j : Job) (a n : Nat) : Prop where
  layout : Layout h
  valid : j.valid (large (h 12012)) = true
  lo : h 12000 ≤ a
  hi : nextAt a j ≤ h 12001
  last : j.kind = 3 → nextAt a j = h 12001
  count : n + j.names.length ≤ h 12004
  bytes : At h a (j.heading ++ 0 :: (j.text ++ [0]))

structure Next (h : RAM) (a n : Nat) (s : St) : Prop where
  keep : Keep h s.mem
  clear : Clear s.mem
  regs : Regs h n s
  job : s.regs R.job = a

structure Live (h : RAM) (j : Job) (a n : Nat) (s : St) : Prop where
  keep : Keep h s.mem
  clear : Clear s.mem
  regs : Regs h n s
  kind : s.regs R.kind = j.kind
  count : s.regs R.count = j.names.length
  names : s.regs R.names = a + 1
  tag : s.mem 12007 = j.kind

structure Payload (h : RAM) (j : Job) (a n : Nat) (s : St) : Prop where
  live : Live h j a n s
  p : s.regs R.p = textAt a j

structure Active (h : RAM) (j : Job) (a n : Nat) (s : St) : Prop where
  live : Live h j a n s
  job : s.regs R.job = nextAt a j
  text : s.regs R.text = textAt a j
  stop : s.regs R.stop = stopAt a j

structure Invoke (h : RAM) (j : Job) (a n : Nat) (s : St) : Prop extends Active h j a n s where
  staged : Guest s.mem (write (fun _ => 0) 524288 (packet (snapshot h) j))

structure ParseError (h : RAM) (io : Ports) (j : Job) (a n : Nat) (s : St) : Prop
    extends Active h j a n s where
  result : Guest s.mem (parsed h io j)

structure Stage (h : RAM) (io : Ports) (j : Job) (a n : Nat) (s : St) : Prop
    extends Active h j a n s where
  result : Guest s.mem (parsed h io j)
  parser : s.regs R.parser = ProofDriver.parser j.kind
  src : s.regs R.src = 16777216 + ProofDriver.src j
  words : s.regs R.words = (frame h io j).length
  error : s.mem 12006 = 3

structure CheckError (h : RAM) (io : Ports) (j : Job) (a n : Nat) (s : St) : Prop
    extends Active h j a n s where
  result : Guest s.mem (checked h io j)

/-- `halt` by a failed job. The name position is in the original host
job, not a guessed offset in the returned guest RAM. -/
structure Stopped (h : RAM) (j : Job) (a n : Nat) (f : Fault) (s : St) : Prop where
  same : Preserved h s.mem
  checked : s.regs R.checked = n
  status : let pos := locate (a+1) f.index j.names
           At s.mem 12005 [0,f.error,f.kind,f.code,f.index,pos.1,pos.2]

variable {h m : RAM} {j : Job} {a n : Nat} {s : St}

theorem parser_staged (pre : Invoke h j a n s) :
    Guest (Isa.upd (Isa.upd s.mem 17301500 (h 12012)) 17301503 0) (parserInput h j) :=
  pre.staged.parser _

theorem Active.stopped (pre : Active h j a n s) (err : s.mem 12006 = 3) :
    Stopped h j a n (badFrame j) s := by
  refine ⟨pre.live.keep.same,pre.live.regs.checked,?_⟩
  have clear := pre.live.clear
  simp only [badFrame,locate,At_cons,At_nil,and_true]
  exact ⟨clear.verdict,err,pre.live.tag,clear.code,clear.index,clear.start,clear.size⟩

theorem Keep.header (k : Keep h m) (i : Nat) (arg : 12000 ≤ i ∧ i ≤ 12004 ∨
    12012 ≤ i ∧ i ≤ 12014) : m i = h i := k.same i (by unfold Protected; omega)

theorem Layout.end_bound (l : Layout h) : h 12001 ≤ 2048576 := by
  have := of_decide_eq_true l.bounded
  have := l.jobs
  omega

theorem Layout.image_bound (l : Layout h) : h 12003 ≤ 524288 :=
  (of_decide_eq_true l.bounded).2.2.2.2.1

theorem Layout.source_bound (l : Layout h) : h 12013 ≤ 131072 :=
  (of_decide_eq_true l.bounded).2.2.2.2.2.2.1

theorem Layout.payload_bound (l : Layout h) : h 12014 ≤ 241664 :=
  (of_decide_eq_true l.bounded).2.2.2.2.2.2.2

theorem Context.at_mem (ctx : Context h j a n) (k : Keep h m) :
    At m a (j.heading ++ 0 :: (j.text ++ [0])) := by
  apply At_frame ctx.bytes
  intro i lo hi
  have := ctx.layout.jobs
  have := ctx.layout.end_bound
  have := ctx.lo
  have b := ctx.hi
  simp only [nextAt,stopAt,textAt] at b
  simp only [List.length_append,List.length_cons,List.length_nil] at hi
  exact k.same i (by unfold Protected; omega)

theorem Context.text (ctx : Context h j a n) (k : Keep h m) :
    At m (textAt a j) (j.text ++ [0]) :=
  (At_cons.mp (At_append.mp (ctx.at_mem k)).2).2

theorem Context.names (ctx : Context h j a n) (k : Keep h m) :
    At m (a + 1) ([10].intercalate j.names ++ [0]) := by
  obtain ⟨hd,tl⟩ := At_append.mp (ctx.at_mem k)
  rw [Job.heading,At_cons] at hd
  rw [At_append]
  refine ⟨hd.2,?_⟩
  have zero := (At_cons.mp tl).1
  rw [Job.heading,List.length_cons] at zero
  rw [At_cons]
  refine ⟨?_,At_nil _ _⟩
  rw [show a+1+([10].intercalate j.names).length =
    a+(([10].intercalate j.names).length+1) by omega]
  exact zero

end FormLang.Stage2.HostedProof
