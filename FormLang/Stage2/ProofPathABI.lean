import FormLang.Stage2.LinuxPath
import FormLang.Stage2.ProofAcquired

/-! The five input words of files.form after the caller's consecutive
stores. A source path is passed as bytes, not a successful stat, a
prepacked string, or an assumed kernel pointer. The root pointer is a
caller parameter, while compile.form assembles siblings at word 200000.
The supplied path copy models those stores, not the caller instruction
stream. The return cursor handoff is exposed separately. -/
namespace FormLang.Stage2.ProofGate
open ProofInbox
open LinuxPath
open LinuxPack (Layout ramWords)
open Artifact (Bytes codes)
open Backend.X64 (XSt)
open HostPath (Parts)

namespace FileABI

variable {l : Layout} {x : XSt} {op ptr d m width : Nat} {s : Parts} {q : Path}

def set (l : Layout) (x : XSt) (op ptr d m width : Nat) :=
  LinuxPath.copy l x 50000 [op,ptr,d,m,width]

theorem header (l x op ptr d m width) :
    let a := ram l (set l x op ptr d m width)
    a 50000 = op ∧ a 50001 = ptr ∧ a 50002 = d ∧ a 50003 = m ∧ a 50004 = width := by
  have h := fun i (lt : i < 5) =>
    copy_get (l := l) (x := x) (a := 50000) (i := i) [op,ptr,d,m,width] lt
  exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)⟩

theorem kept {i : Nat} (lo : 100000 ≤ i) :
    ram l (set l x op ptr d m width) i = ram l x i :=
  copy_frame _ (.inr (by simp; omega))

theorem words {ptr' : Nat} (lo : 100000 ≤ ptr) (n : Nat) :
    ramWords l (set l x op ptr' d m width) ptr n = ramWords l x ptr n :=
  words_eq fun _ _ => kept (by omega)

def place (l : Layout) (x : XSt) (ptr : Nat) (q : Bytes) :=
  LinuxPath.copy l x ptr (codes (q ++ [0]))

theorem placed (clean : 0 ∉ q) : HostPath.Through (ram l (place l x ptr q)) ptr q := by
  refine HostPath.through_exact.mpr ⟨clean,?_⟩
  have eq := copy_words (l := l) (x := x) (a := ptr) (codes (q ++ [0]))
  have len : (codes (q ++ [0])).length = q.length + 1 := by simp [codes]
  rw [words_cells,len] at eq
  exact eq

theorem through (lo : 100000 ≤ ptr) (h : HostPath.Through (ram l x) ptr q) :
    HostPath.Through (ram l (set l x op ptr d m width)) ptr q := by
  rw [HostPath.through_exact,←words_cells,words lo,words_cells]
  exact HostPath.through_exact.mp h

theorem accepted (pos : 1 ≤ op) (hi : op ≤ 5) (size : m ≤ 8388608)
    (wide : HostPacking.Width width) (path : HostPath.Valid (ram l x) ptr op s) :
    HostPath.request (ram l (set l x op ptr d m width)) = some s := by
  obtain ⟨a,b,_,c,e⟩ := header l x op ptr d m width
  rw [HostPath.request_exact,HostPath.Header,a,b,c,e]
  exact ⟨⟨pos,hi,size,wide⟩,through path.window.1 path.words,path.window,path.separated,path.legal⟩

end FileABI

namespace Ingress

/-- Mode 1 follows the root. Every reached import uses mode 2. -/
def op (e : Metadata.Inputs) (d : Nat) := if d = 3500000 ∧ e.followRoot then 1 else 2

def ptr (root d : Nat) := if d = 3500000 then root else 200000

structure Page where
  l : Layout
  f : Nat
  x : XSt
  root : Nat

def Page.start (g : Page) (e : Metadata.Inputs) (q : Path) (d m : Nat) :=
  let a := ptr g.root d
  FileABI.set g.l (FileABI.place g.l g.x a q) (op e d) a d m 1

variable {e : Metadata.Inputs} {q : Path} {d m : Nat} {g : Page}

theorem mode (e d) : 1 ≤ op e d ∧ op e d ≤ 2 := by unfold op; split <;> decide

theorem request (call : ReadCall (observations e.env) e.path q d m) :
    readRequest (ram g.l (g.start e q d m)) = e.request q d m := by
  have follow : (op e d == 1) = e.follow q := by
    have f : e.follow q = _ := Metadata.Inputs.request_follow call
    rw [f]; by_cases root : d = 3500000 <;> cases h : e.followRoot <;> simp [op,h,root]
  unfold Page.start
  dsimp only
  obtain ⟨a,_,c,b,v⟩ := FileABI.header g.l (FileABI.place g.l g.x (ptr g.root d) q) (op e d)
    (ptr g.root d) d m 1
  rw [readRequest,a,c,b,v,follow]; rfl

private theorem rooted {obs path r files} (h : ReadRounds obs path r files) : Root.Valid path r := by
  induction h with
  | first first => exact first.valid
  | retry _ _ ih => exact ih

theorem parts (call : ReadCall (observations e.env) e.path q d m)
    (root : d = 3500000 → 100000 ≤ g.root ∧ g.root + e.path.length < 10000000) :
    ∃ s : Parts, s.raw = q ∧
      HostPath.Valid (ram g.l (FileABI.place g.l g.x (ptr g.root d) q)) (ptr g.root d) (op e d) s := by
  cases call with
  | @root r good =>
    obtain ⟨lo,hi⟩ := root rfl
    exact ⟨⟨r.dir,r.stem ++ suffix⟩,good.raw.symm,HostPath.pathname_exact.mp
      (good.abi (mode _ _).2 (FileABI.placed good.clean) lo hi)⟩
  | @next r fs before name after c rounds _ _ _ guard =>
    obtain ⟨req,_,_,cap⟩ := guards_iff.mp guard
    have valid := rooted rounds
    have ne : data c name ≠ 3500000 := by omega
    simp only [ptr,op,ne,ite_false,false_and]
    exact ⟨⟨r.dir,name.map Nat.toUInt8 ++ suffix⟩,rfl,
      HostPath.pathname_exact.mp (req.abi valid (FileABI.placed (req.clean valid)))⟩

end Ingress
end FormLang.Stage2.ProofGate
