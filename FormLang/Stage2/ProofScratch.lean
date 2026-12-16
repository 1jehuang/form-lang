import FormLang.Stage2.ProofBuffer
import FormLang.Stage2.LinuxMetadataFrame

/-! The two private windows of files.form. Follow the measured source from
command 5 to write and the pread comparison. The zero tail of the other
window comes from the caller clear, not from an OS padding convention.
Only words needed across syscall boundaries are pinned. All other memory,
including bytes after a short read, can start dirty. -/
namespace FormLang.Stage2.ProofGate.Buffer
open LinuxMetadata (Cursor Plan Opened Opening OpenFrame StageTrace PreFrame Reached Quiet)
open LinuxFile (Outside Window StageOS PreadOS returned readback metadata)
open LinuxPort (addr Steps)
open Backend.X64 (XSt)
open Artifact (Bytes)

variable {p : Plan} {a : Opened p} {x y : Cursor} {g : Buffer} {z : XSt} {seed bs : Bytes}
  {m : Nat → Nat} {n size : Nat} {o : HostFile.Write} {we pe : Option (Fin 4095)} {ok : Bool}

/-- Only the pack-to-directory caller gap is left here. From directory to
write, each syscall must leave the pinned qword alone, as must the caller's
private-name packing. Result slots and stat-mode stores are handled by proof. -/
def Through (g : Buffer) (z : XSt) (x : Cursor) {p : Plan} (a : Opened p) (i : Nat) :=
  x.x.m.mem (g.atWord i) = z.m.mem (g.atWord i) ∧ OpenFrame (g.atWord i) x a

theorem Through.keeps {i} (h : Through g z x a i) (ran : Opening x p .regular (some a)) :
    a.start.x.m.mem (g.atWord i) = z.m.mem (g.atWord i) := (ran.keeps h.2).trans h.1

def ToWrite (g : Buffer) (z : XSt) (x : Cursor) {p : Plan} (a : Opened p) (size : Nat) : Prop :=
  ∀ i ≤ size / 8, p.packed.phys (addr (10000000+i)) = g.atWord (10000000+i) ∧
    Through g z x a (10000000+i)

theorem ToWrite.from_cursor (h : g.ToWrite z x a bs.length)
    (same : ∀ i ≤ bs.length/8, g.scratch.phys (addr (10000000+i)) = g.atWord (10000000+i))
    (packed : g.scratch.Padded z (bs.length/8) bs) (ran : Opening x p .regular (some a)) :
    p.packed.Padded a.start.x (bs.length/8) bs := by
  have eq : p.packed.words a.start.x (bs.length/8) = g.scratch.words z (bs.length/8) := by
    apply List.map_congr_left
    intro i hi
    have le := Nat.le_of_lt_succ (List.mem_range.mp hi)
    obtain ⟨link,frame⟩ := h i le
    rw [Window.cell, Window.cell, link, same i le, frame.keeps ran]
  rw [Window.Padded,eq]
  exact packed

theorem ToWrite.padded (h : g.ToWrite z x a bs.length) (ready : g.Access m bs.length)
    (packed : g.Packed seed m bs z) (ran : Opening x p .regular (some a)) :
    p.packed.Padded a.start.x (bs.length/8) bs := by
  exact h.from_cursor ready.same packed.padded ran

private theorem suffix (u v : Bytes) {k : Nat} (h : u.length ≤ k) :
    (u ++ v).drop k = v.drop (k-u.length) := by
  have e := congrArg (List.drop (k-u.length)) (List.drop_left (l₁ := u) (l₂ := v))
  rwa [List.drop_drop, Nat.add_sub_of_le h] at e

/-- The padding contains eight bytes, not zero, on a qword boundary. -/
theorem zero_tail {f b : Nat} (w : Window f b) (u : XSt) (k : Nat)
    (zero : w.cell u (k/8) = 0) :
    (w.octets u (k/8)).drop k = List.replicate (8-k%8) 0 := by
  let pre := LinuxPack.wire 8 ((List.range (k/8)).map (w.cell u))
  have len : pre.length = 8*(k/8) := by simp [pre]
  have bytes : w.octets u (k/8) = pre ++ List.replicate 8 0 := by
    rw [Window.octets,Window.words,List.range_succ,List.map_append,List.map_singleton,zero,
      List.flatMap_append]
    rfl
  rw [bytes,suffix pre _ (by omega),List.drop_replicate,len,show k - 8*(k/8) = k%8 by omega]

/-- Reached pread. Local noninterference for the original words and the
last readback word, independent of their values. The offset-zero syscall
writes a prefix, not necessarily all the intended bytes or even the same
bytes. The raw replies are not presumed successful. -/
structure ReadOS (g : Buffer) {p : Plan} (a : Opened p) (y : Cursor)
    (size : Nat) (o : HostFile.Write) (pe : Option (Fin 4095)) (early : Prop) : Prop where
  keep : ∀ i ≤ size/8, p.left.phys (addr (10000000+i)) = g.atWord (10000000+i) ∧
    PreFrame (g.atWord (10000000+i)) a y .regular size ∧
    Quiet (g.atWord (10000000+i)) y.frame (LinuxFile.prepare y.frame y.x .pread a.fd size) p.r
  tail : let i := 12000000 + size/8
         p.right.phys (addr i) = g.atWord i ∧ Outside g.frame (g.atWord i) ∧
           early ∧ PreFrame (g.atWord i) a y .regular size ∧ Outside y.frame (g.atWord i)
  count : p.r.x.r 0 = returned pe (readback o size).length
  copy : pe = none → ∀ u, Steps 0x180 (LinuxFile.prepare y.frame y.x .pread a.fd size) 0x2e9 u [] 14 →
    p.right.octets p.r.x (size/8) = readback o size ++ (p.right.octets u (size/8)).drop (readback o size).length
  fits : pe = none → ∀ v ∈ p.right.words p.r.x (size/8), v < 2^64
  close : (p.c.x.r 0 == 0) = o.closed

abbrev Readback (g : Buffer) (z : XSt) (x : Cursor) {p : Plan} (a : Opened p) (y : Cursor)
    (size : Nat) (o : HostFile.Write) (pe : Option (Fin 4095)) :=
  g.ReadOS a y size o pe (g.Through z x a (12000000+size/8))

theorem ReadOS.map {u v : Prop} (h : g.ReadOS a y size o pe u) (f : u → v) :
    g.ReadOS a y size o pe v := by
  obtain ⟨same,sep,early,frame,late⟩ := h.tail
  exact ⟨h.keep,⟨same,sep,f early,frame,late⟩,h.count,h.copy,h.fits,h.close⟩

theorem Readback.source (h : g.Readback z x a y size o pe) (pack : g.ToWrite z x a size)
    (reach : Reached a y .regular size) (room : size/8 < 2000000) :
    p.left.words p.r.x (size/8) = p.packed.words
      (LinuxFile.prepare a.start.frame a.start.x .write a.fd size) (size/8) := by
  obtain ⟨u,steps,_,_,_,kept⟩ := LinuxFile.enter y.hit .pread a.fd size
  apply List.map_congr_left
  intro i hi
  have le := Nat.le_of_lt_succ (List.mem_range.mp hi)
  obtain ⟨same,frame,q⟩ := h.keep i le
  have sep := p.packed.apart i (by omega)
  rw [Window.cell,Window.cell,LinuxFile.prepare_frame (f := a.start.frame) sep,same,(pack i le).1,q.kernel u steps,
    kept _ q.before,reach.keeps frame]

theorem Readback.pread_zero (h : g.Readback z x a y bs.length o pe) (reach : Reached a y .regular bs.length)
    (openRun : Opening x p .regular (some a))
    (zero : z.m.mem (g.atWord (12000000+bs.length/8)) = 0) : PreadOS o bs.length (bs.length/8) pe p.r p.c p.right := by
  obtain ⟨u,steps,_,_,_,kept⟩ := LinuxFile.enter y.hit .pread a.fd bs.length
  refine ⟨h.count,?_,?_,h.fits,h.close⟩
  · intro good
    rw [h.copy good u steps,List.take_left]
  intro good
  obtain ⟨same,_,early,frame,late⟩ := h.tail
  have zero : p.right.cell u (bs.length/8) = 0 := by
    rw [Window.cell,same,kept _ late,reach.keeps frame,early.keeps openRun,zero]
  have len : (readback o bs.length).length ≤ bs.length := by
    rw [readback,List.length_take]; omega
  rw [h.copy good u steps,suffix _ _ len,List.drop_drop,Nat.add_sub_of_le len,zero_tail _ _ _ zero]

theorem Readback.pread (h : g.Readback z x a y bs.length o pe) (reach : Reached a y .regular bs.length)
    (openRun : Opening x p .regular (some a)) (packed : g.Packed seed m bs z)
    (cap : bs.length ≤ 8388608) : PreadOS o bs.length (bs.length/8) pe p.r p.c p.right := by
  exact h.pread_zero reach openRun (packed.zero cap h.tail.2.1)

/-- This contract mentions only external replies and the pinned footprints
of reached calls. The post-write branches need no assumptions about pread
on a write or descriptor error. -/
structure Service (g : Buffer) (z : XSt) (x : Cursor) {p : Plan} (a : Opened p) (y : Cursor)
    (size : Nat) (o : HostFile.Write) (we pe : Option (Fin 4095)) : Prop where
  stat : LinuxMetadata.regular (p.after.reply.x.r 0) p.after.raw → o.stage.contents.length = p.after.raw.size
  pack : g.ToWrite z x a size
  count : p.w.x.r 0 = returned we o.stage.written
  read : Reached a y .regular size → ∀ success,
    LinuxMetadata.Finish a y .regular size (size/8) success → g.Readback z x a y size o pe

theorem Service.stage_zero (os : g.Service z x a y bs.length o we pe) (cand : HostFile.candidate m n = some bs)
    (zero : Outside g.frame (g.atWord (12000000+bs.length/8)) →
      z.m.mem (g.atWord (12000000+bs.length/8)) = 0) (openRun : Opening x p .regular (some a))
    (run : StageTrace a y .regular bs.length (bs.length/8) ok) :
    StageOS (a.ports y) (a.observe o) .regular bs.length (bs.length/8) we pe := by
  refine ⟨os.count,?_⟩
  intro success count valid
  have full : p.w.x.r 0 = bs.length := by
    rw [os.count,success,returned]; exact count
  obtain ⟨reach,last⟩ := run.reached (a.observed o os.stat) full valid
  have read := os.read reach ok last
  have room := (candidate_span cand).2.2.2.2
  have back := read.pread_zero reach openRun (zero read.tail.2.1)
  exact ⟨⟨back.count,back.copied,back.tail,back.fits,back.closed⟩,read.source os.pack reach room⟩

theorem Service.stage (os : g.Service z x a y bs.length o we pe) (cand : HostFile.candidate m n = some bs)
    (packed : g.Packed seed m bs z) (openRun : Opening x p .regular (some a))
    (run : StageTrace a y .regular bs.length (bs.length/8) ok) :
    StageOS (a.ports y) (a.observe o) .regular bs.length (bs.length/8) we pe := by
  have cap := (HostPacking.measure_exact.mp (candidate_span cand).1).1
  exact os.stage_zero cand (packed.zero cap) openRun run

end FormLang.Stage2.ProofGate.Buffer
