import FormLang.Stage2.ProofPathABI
import FormLang.Stage2.ProofPublication

/-! The normal ELF branch of compile.form followed by driver.form's
publish stores. Model the caller effects on dirty physical memory. The
intervening proof job and reference check must preserve the saved output
pointer, size, width, path, and data span. This is not an instruction
trace of that caller. No input condition on the old ELF or header bytes. -/
namespace FormLang.Stage2.ProofGate.Egress
open Artifact (Bytes)
open Backend.X64 (XSt)
open LinuxPath
open LinuxPack (Layout ramWords)
open NativePublication (count words)
open HostPath (Parts)

variable {g : Buffer} {m : Nat → Nat} {n ptr : Nat} {bs : Bytes} {s : Parts}

def size (m : Nat → Nat) := (count m + count m) + (count m + count m)

def result (g : Buffer) (m : Nat → Nat) : XSt :=
  let l := g.layout
  let a := copy l g.ram 3700000 (words m)
  let b := copy l a 12014 [count m - 5120]
  let c := copy l b 72 [3700000]
  let d := copy l c 74 [4]
  copy l d 73 [size m]

def start (g : Buffer) (m : Nat → Nat) (ptr : Nat) : XSt :=
  let x := result g m
  let a := ram g.layout x
  let y := FileABI.set g.layout x 3 ptr (a 72) (a 73) (a 74)
  copy g.layout y 9999 [20]

abbrev input (g : Buffer) (m : Nat → Nat) (ptr : Nat) := ram g.layout (start g m ptr)

private theorem stored (l : Layout) (x : XSt) (a v : Nat) : ram l (copy l x a [v]) a = v :=
  copy_get (i := 0) [v] (by simp)

theorem outputs (g m) :
    let a := ram g.layout (result g m)
    a 72 = 3700000 ∧ a 73 = size m ∧ a 74 = 4 := by
  dsimp only [result]
  refine ⟨?_,stored ..,?_⟩
  · rw [copy_frame _ (.inl (by decide)),copy_frame _ (.inl (by decide)),stored]
  · rw [copy_frame _ (.inr (by simp)),stored]

theorem header (cand : HostFile.candidate m n = some bs) (g ptr) :
    let a := input g m ptr
    a 50000 = 3 ∧ a 50001 = ptr ∧ a 50002 = 3700000 ∧ a 50003 = bs.length ∧
      a 50004 = 4 ∧ a 9999 = 20 := by
  have len : size m = bs.length := by
    have h := (HostPacking.measure_exact.mp (candidate_span cand).1).2.2.2.2.2.1
    change bs.length = 4 * count m at h
    unfold size; omega
  obtain ⟨p,q,r⟩ := outputs g m
  dsimp only [input,start]
  rw [p,q,r,len]
  obtain ⟨a,b,c,d,e⟩ := FileABI.header g.layout (result g m) 3 ptr 3700000 bs.length 4
  refine ⟨?_,?_,?_,?_,?_,stored ..⟩ <;> rw [copy_frame _ (.inr (by decide))] <;> assumption

theorem kept {i : Nat} (lo : 100000 ≤ i) :
    input g m ptr i = ram g.layout (copy g.layout g.ram 3700000 (words m)) i := by
  dsimp only [input,start]
  rw [copy_frame _ (.inr (by simp; omega)),FileABI.kept lo]
  dsimp only [result]
  repeat rw [copy_frame _ (.inr (by simp; omega))]

theorem copied (g m ptr) :
    HostPath.cells (input g m ptr) 3700000 (count m) = words m := by
  rw [←words_cells]
  have len : (words m).length = count m := by simp [words]
  have data := copy_words (l := g.layout) (x := g.ram) (a := 3700000) (words m)
  rw [len] at data
  exact (words_eq fun _ _ => kept (by omega)).trans data

/-- Only the path's NUL-terminated span must be outside copy_elf. -/
theorem through {q : Bytes} (path : HostPath.Through (ram g.layout g.ram) ptr q)
    (lo : 100000 ≤ ptr) (off : ptr + q.length < 3700000 ∨ 3700000 + count m ≤ ptr) :
    HostPath.Through (input g m ptr) ptr q := by
  obtain ⟨clean,old⟩ := HostPath.through_exact.mp path
  refine HostPath.through_exact.mpr ⟨clean,?_⟩
  rw [←old,←words_cells,←words_cells]
  apply words_eq
  intro j lt
  change input g m ptr (ptr+j) = _
  rw [kept (by omega),copy_frame _ (by simp only [words,List.length_map,List.length_range]; omega)]

theorem payload (cand : HostFile.candidate m n = some bs) (g ptr) :
    HostPath.Header (input g m ptr) ∧ HostPath.Payload (input g m ptr) bs ∧
      HostPath.mode (input g m ptr) = .regular := by
  obtain ⟨a,_,c,d,e,_⟩ := header cand g ptr
  obtain ⟨measured,packed,_⟩ := candidate_span cand
  obtain ⟨cap,width,lo,hi,room,len,_⟩ := HostPacking.measure_exact.mp measured
  rw [HostPath.Header,HostPath.Payload,HostPath.mode,a,c,d,e,ite_eq_left rfl]
  refine ⟨⟨by decide,by decide,cap,width⟩,⟨count m,lo,hi,room,len,?_⟩,rfl⟩
  rw [copied]; exact (HostPacking.pack_exact.mp packed).2

/-- A raw path scan, not an assumed successful split, determines whether
we reach the directory call. No other payload can be substituted. -/
theorem prepare (cand : HostFile.candidate m n = some bs) (g ptr) :
    HostPath.prepare (input g m ptr) =
      (HostPath.pathname (input g m ptr) ptr 3).map (fun t => (t,bs)) := by
  obtain ⟨head,data,_⟩ := payload cand g ptr
  obtain ⟨op,path,_⟩ := header cand g ptr
  cases h : HostPath.pathname (input g m ptr) ptr 3 with
  | none => simp [HostPath.prepare,HostPath.request,op,path,h]
  | some t =>
    apply HostPath.prepare_exact.mpr
    exact ⟨head,by rw [op]; decide,by rw [op,path]; exact HostPath.pathname_exact.mp h,data⟩

theorem split (cand : HostFile.candidate m n = some bs)
    (path : HostPath.Through (ram g.layout g.ram) ptr s.raw) (sep : s.Separated)
    (lo : 100000 ≤ ptr) (off : ptr + s.raw.length < 3700000 ∨ 3700000 + count m ≤ ptr) :
    HostPath.prepare (input g m ptr) =
      if HostPath.Window ptr s.raw ∧ HostPath.Legal 3 s.name then some (s,bs) else none := by
  rw [prepare cand,HostPath.pathname_known 3 (through path lo off) sep]
  split <;> rfl

end FormLang.Stage2.ProofGate.Egress
