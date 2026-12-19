import FormLang.Machine.Relocate
import FormLang.Machine.Progress
import FormLang.Machine.SlotFit
import FormLang.Machine.Primitives
import FormLang.Machine.LoadedText
import FormLang.Machine.EntryBytes
import FormLang.Machine.PackedTrap
import FormLang.Machine.TrapReloc
import FormLang.Machine.RawEntropy
import FormLang.Machine.RawConsole

/-! One admission decision over the supplied Form sources and *one* linked
image. In particular the targets used at boot and on trap entry are not
provided by the caller and do not come from a symbol table. -/
namespace FormLang.Machine.Kernel
open Proc

structure Image where
  program : Program
  sites : List Site
  start : Nat
  trap : Nat

abbrev Image.raw (k : Image) := k.program.raw

def entry (s : Site) (name : String) (pc : Nat) : Bool :=
  s.owner == name && s.pc == pc && match s.stmt with
    | .enter 1 _ => true
    | _ => false

def prepare (i : Inputs) (f : File) : Except String Image := do
  let p ← prepareLink i f
  let ss ← blocks p.layout p.rows
  let a ← p.layout.function "kernelStart" 1
  let b ← p.layout.function "kernelTrap" 1
  return ⟨p,ss,a,b⟩

/-- Fetched kernel code, including primitive bodies that never enter the
ordinary procedure translator. -/
def fixed (f : File) (k : Image) : Bool :=
  BootElf.accept f && EntryBytes.accept f && BootEntryCode.accept f &&
  BootLong.accept f k.start k.trap && TrapStart.accept f &&
  TrapReloc.accept f k.trap k.raw.halt && RawMemory.check f k.raw.compact &&
  RawControl.accept f k.raw.idle k.raw.flush && RawConsole.accept f k.raw.emit &&
  RawEntropy.accept f k.raw.entropy

def code (f : File) (k : Image) : Bool :=
  k.sites.any (entry · "kernelStart" k.start) && k.sites.any (entry · "kernelTrap" k.trap) &&
  chain (text f) k.raw.base k.sites && Edges.accept k.sites k.raw.ports && SlotFit.accept k.sites

def check (i : Inputs) (f : File) : Except String Image := do
  let k ← prepare i f
  if !fixed f k then throw "invalid boot, trap or primitive bytes"
  if !code f k then throw "invalid procedure, frame or transfer target"
  return k

structure Certified (i : Inputs) (f : File) (k : Image) : Prop where
  sources : prepareLink i f = .ok k.program
  relocate : blocks k.program.layout k.program.rows = .ok k.sites
  startPC : k.program.layout.function "kernelStart" 1 = .ok k.start
  trapPC : k.program.layout.function "kernelTrap" 1 = .ok k.trap
  elf : BootElf.accept f = true
  headers : EntryBytes.accept f = true
  init : BootEntryCode.accept f = true
  long : BootLong.accept f k.start k.trap = true
  save : TrapStart.accept f = true
  restore : TrapReloc.accept f k.trap k.raw.halt = true
  memory : RawMemory.check f k.raw.compact = true
  control : RawControl.accept f k.raw.idle k.raw.flush = true
  console : RawConsole.accept f k.raw.emit = true
  entropy : RawEntropy.accept f k.raw.entropy = true
  start : k.sites.any (entry · "kernelStart" k.start) = true
  trap : k.sites.any (entry · "kernelTrap" k.trap) = true
  translated : chain (text f) k.raw.base k.sites = true
  edges : Edges.accept k.sites k.raw.ports = true
  slots : SlotFit.accept k.sites = true

variable {i : Inputs} {f : File} {k : Image}

private theorem prepared (h : prepare i f = .ok k) :
    prepareLink i f = .ok k.program ∧ blocks k.program.layout k.program.rows = .ok k.sites ∧
    k.program.layout.function "kernelStart" 1 = .ok k.start ∧
    k.program.layout.function "kernelTrap" 1 = .ok k.trap := by
  unfold prepare at h
  cases a : prepareLink i f with
  | error => rw [a] at h; cases h
  | ok p =>
    rw [a] at h
    cases b : blocks p.layout p.rows <;> simp only [bind, Except.bind,b] at h
    · cases h
    cases x : p.layout.function "kernelStart" 1 <;> simp only [x] at h
    · cases h
    cases y : p.layout.function "kernelTrap" 1 <;> simp only [y] at h
    · cases h
    cases h
    exact ⟨rfl,b,x,y⟩

theorem certified (h : check i f = .ok k) : Certified i f k := by
  unfold check at h
  cases a : prepare i f with
  | error => rw [a] at h; cases h
  | ok k' =>
    rw [a] at h
    cases b : fixed f k' <;> simp only [bind,Except.bind,b,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_true,ite_false] at h
    · cases h
    cases c : code f k' <;> simp only [c,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at h
    · cases h
    cases h
    obtain ⟨p,r,x,y⟩ := prepared a
    simp only [fixed,code,Bool.and_eq_true] at b c
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨e,d⟩,j⟩,l⟩,t⟩,z⟩,m⟩,u⟩,v⟩,w⟩ := b
    exact ⟨p,r,x,y,e,d,j,l,t,z,m,u,v,w,c.1.1.1.1,c.1.1.1.2,c.1.1.2,c.1.2,c.2⟩

end FormLang.Machine.Kernel
