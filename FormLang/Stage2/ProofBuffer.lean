import FormLang.Stage2.ProofFile
import FormLang.Stage2.LinuxPack

/-! From stopped compiler RAM to command 5. The counted copy, tail clears,
command setup and register dispatch are the caller algorithms, not a host
instruction trace. Dispatch to RET *is* the verified Linux command on
the resulting physical words. The caller must be able to write the private
spans. The initial RAM need not contain an ELF or a cleared tail. -/
namespace FormLang.Stage2.ProofGate
open NativePublication LinuxPack
open LinuxPort (slot word addr)
open LinuxFile (Window Outside)
open Backend.X64 (XSt)
open Artifact (Bytes)

structure Buffer where
  frame : Nat
  ram : XSt
  layout : Layout
  scratch : Window frame 10000000

namespace Buffer
variable {g : Buffer} {m : Nat → Nat} {n : Nat} {bs seed : Bytes}

/-- Caller-side translation of aligned qwords. -/
def atWord (g : Buffer) (i : Nat) := g.layout.phys (addr i)

theorem distinct {a b : Nat} (ne : a ≠ b) : g.atWord a ≠ g.atWord b := by
  intro eq
  have e : g.layout.phys (Backend.X64.cell (addr a)) = g.layout.phys (Backend.X64.cell (addr b)) := by
    simp only [Backend.X64.cell,addr_aligned,Nat.sub_zero]
    exact eq
  have equal := g.layout.distinct e
  simp only [Backend.X64.cell,addr] at equal
  omega

/-- copy_elf, with the input snapshotted before any of the private writes.
The guard on the entire source is derived in run, below. -/
def copy (g : Buffer) (mem : Nat → Nat) (a : Nat) : List Nat → Nat → Nat
  | [] => mem
  | v :: vs => g.copy (X86.upd mem (g.atWord a) v) (a+1) vs

theorem copy_frame {a j : Nat} (ws : List Nat) (mem : Nat → Nat)
    (apart : j < a ∨ a + ws.length ≤ j) :
    g.copy mem a ws (g.atWord j) = mem (g.atWord j) := by
  induction ws generalizing mem a with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons] at apart
    rw [copy,ih _ (by omega),X86.upd,ite_eq_right (distinct (by omega))]

theorem copy_at {a i : Nat} (ws : List Nat) (mem : Nat → Nat) (hi : i < ws.length) :
    g.copy mem a ws (g.atWord (a+i)) = ws[i] := by
  induction ws generalizing mem a i with
  | nil => contradiction
  | cons v vs ih =>
    rw [copy]
    cases i with
    | zero => rw [Nat.add_zero,copy_frame _ _ (.inl (by omega)),X86.upd,Nat.add_zero,ite_eq_left rfl]; rfl
    | succ k =>
      rw [List.getElem_cons_succ,show a+(k+1) = a+1+k by omega]
      exact ih _ (Nat.lt_of_succ_lt_succ hi)

def data (g : Buffer) (m : Nat → Nat) := g.copy g.ram.m.mem 3700000 (words m)

def clear (g : Buffer) (m : Nat → Nat) (last : Nat) :=
  X86.upd (X86.upd (g.data m) (g.atWord (10000000+last)) 0) (g.atWord (12000000+last)) 0

def prepare (g : Buffer) (m : Nat → Nat) (last : Nat) : XSt :=
  let slots := [(9995,10000000),(9996,3700000),(9997,count m),(9998,4),(9999,5)]
  let mem := slots.foldl (fun mem (i,v) => X86.upd mem (slot g.frame i) v) (g.clear m last)
  let x := {g.ram with m := {g.ram.m with mem}}
  x.set 2 (word g.frame x 9999)

structure Access (g : Buffer) (m : Nat → Nat) (size : Nat) : Prop where
  page : LinuxPort.Hit g.frame true g.ram.m
  df : g.ram.df = false
  limit : g.ram.r 14 = LinuxSeed.hostWords
  base : g.ram.r 15 = LinuxSeed.hostBase
  src : Mapped g.layout g.ram (addr 3700000) (8 * count m) false
  dst : Mapped g.layout g.ram (addr 10000000) size true
  apart : ∀ i < count m, Outside g.frame (g.atWord (3700000+i))
  same : ∀ i ≤ size / 8, g.scratch.phys (addr (10000000+i)) = g.atWord (10000000+i)
  fits : ∀ i < size / 8, g.ram.m.mem (g.atWord (10000000+i)) < 2^64

theorem prepare_frame {a : Nat} (out : Outside g.frame a) (m last) :
    (g.prepare m last).m.mem a = g.clear m last a := by
  unfold Outside at out
  simp [prepare,XSt.set,X86.upd,out]

private theorem room (cand : HostFile.candidate m n = some bs) : 0 < count m ∧ count m ≤ 246784 := by
  have elf : 5248000 < m 5242879 ∧ m 5242879 ≤ 5489664 := (HostFile.candidate_exact.mp cand).2.1
  change 0 < m 5242879 - 5242880 ∧ m 5242879 - 5242880 ≤ 246784
  omega

private theorem Access.read (h : g.Access m bs.length) (cand : HostFile.candidate m n = some bs)
    (i : Nat) (lt : i < count m) :
    (g.prepare m (bs.length / 8)).m.mem (g.atWord (3700000+i)) = m (NativeElf.base+i) := by
  have bound := room cand
  have hi : i < (words m).length := by rw [words,List.length_map,List.length_range]; exact lt
  rw [prepare_frame (h.apart i lt),clear,X86.upd,ite_eq_right (distinct (by omega)),
    X86.upd,ite_eq_right (distinct (by omega)),data,copy_at _ _ hi]
  simp only [words,List.getElem_map,List.getElem_range]

theorem Access.copied (h : g.Access m bs.length) (cand : HostFile.candidate m n = some bs) :
    ramWords g.layout (g.prepare m (bs.length / 8)) 3700000 (count m) = words m := by
  rw [ramWords,words]
  apply List.map_congr_left
  intro i hi
  have read := h.read cand i (List.mem_range.mp hi)
  unfold atWord at read
  exact read

private theorem Access.scratch {i : Nat} (h : g.Access m bs.length)
    (cand : HostFile.candidate m n = some bs) (hi : i ≤ bs.length / 8) :
    g.scratch.cell (g.prepare m (bs.length / 8)) i =
      if i = bs.length / 8 then 0 else g.ram.m.mem (g.atWord (10000000+i)) := by
  have span := (candidate_span cand).2.2.2.2
  have bound := room cand
  rw [Window.cell,prepare_frame (g.scratch.apart i (by omega)),h.same i hi,clear,
      X86.upd,ite_eq_right (distinct (by omega)),X86.upd]
  by_cases eq : i = bs.length / 8
  · rw [eq,ite_eq_left rfl,ite_eq_left rfl]
  · rw [ite_eq_right (distinct (by omega)),ite_eq_right eq,data,copy_frame]
    right
    rw [words,List.length_map,List.length_range]; omega

theorem Access.site (h : g.Access m bs.length) (cand : HostFile.candidate m n = some bs) :
    PackSite g.layout g.scratch (g.prepare m (bs.length / 8)) 3700000 bs.length 4
      ⟨count m,bs.length / 8⟩ := by
  refine ⟨?_,fun i hi => h.src i hi,fun i hi => h.dst i hi,h.same,?_,?_⟩
  · refine ⟨h.page.read,h.df,?_,h.limit,h.base,?_,?_,?_,?_,?_⟩
    · simp [prepare,packRequest,Direction.id,word,X86.upd]
    all_goals have bound := room cand; simp [prepare,packRequest,word,X86.upd,slot,addr] <;> omega
  · intro i hi
    rw [h.scratch cand hi]
    split
    · decide
    · exact h.fits i (by dsimp at hi; omega)
  · rw [h.scratch cand (Nat.le_refl _),ite_eq_left rfl]

structure Packed (g : Buffer) (seed : Bytes) (m : Nat → Nat) (bs : Bytes) (z : XSt) : Prop where
  narrow : ∀ i, NativeElf.base ≤ i → i < m (NativeElf.base-1) → m i < 2^32
  copy : ramWords g.layout (g.prepare m (bs.length/8)) 3700000 (count m) = words m
  run : Returns (image seed) (g.prepare m (bs.length/8)) z
  stable : Stable (g.prepare m (bs.length/8)) z
  padded : g.scratch.Padded z (bs.length/8) bs
  patch : Patch g.layout (g.prepare m (bs.length/8)) z (addr 10000000) bs

theorem run (verified : LinuxSeed.verify seed = true) (cand : HostFile.candidate m n = some bs)
    (h : g.Access m bs.length) : ∃ z, g.Packed seed m bs z := by
  obtain ⟨span,packed,_⟩ := candidate_span cand
  have copied := h.copied cand
  rw [←copied] at packed
  have site := h.site cand
  obtain ⟨z,run,stable,_,patch⟩ := pack verified site.entry rfl (measured_bounds span).1
    (site.buffers span) packed
  have pad := patch.padded rfl site.layout site.fits site.zero
  have narrow := (narrowOK_iff m).mp (HostFile.candidate_exact.mp cand).2.2.1
  exact ⟨z,narrow,copied,run,stable,pad,patch⟩

/-- The other inclusive last word is cleared before packing. It is outside
both the command slots and all destination cells written by the command. -/
theorem Packed.zero {z} (done : g.Packed seed m bs z) (short : bs.length ≤ 8388608)
    (apart : Outside g.frame (g.atWord (12000000+bs.length/8))) :
    z.m.mem (g.atWord (12000000+bs.length/8)) = 0 := by
  rw [done.patch.frame,prepare_frame apart,clear,X86.upd,ite_eq_left rfl]
  intro b lo hi eq
  have clash := g.layout.distinct (a := addr (12000000+bs.length/8)) (b := b)
    (by rw [addr_cell]; exact eq)
  unfold addr Backend.X64.cell at *
  omega

end Buffer
end FormLang.Stage2.ProofGate
