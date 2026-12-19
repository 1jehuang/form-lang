import FormLang.Machine.Supervisor

namespace FormLang.Machine.SessionTrap
open Proc GateOrigins Spine Supervisor
variable {i : Inputs} {f : File} {k : Kernel.Image}

def initial (k : Kernel.Image) (m : RAM) (xs : TrapStart.Words) (bp : Word) : Out :=
  ⟨k.trap,⟨writeLE (PackedTrap.writeFrame m 0x16cf50 xs) 0x16cf48 0x1004bd 8,bp,0x16cf48⟩,
    [(.di,0x16cf50)]⟩

theorem words (k : Kernel.Image) (m : RAM) (xs : TrapStart.Words) (bp : Word)
    (len : xs.length = 22) (j : Nat) (hj : j < 22) :
    PackedTrap.view (initial k m xs bp).frame.mem 0x16cf50 (8*j) = TrapStart.view xs (8*j) := by
  have a := StackBytes.read_write_cell (PackedTrap.writeFrame m 0x16cf50 xs)
    (0x16cf48 + UInt64.ofNat (8*22)) 0x1004bd
    (n := 22) (i := 0) (j := j+1) (by decide) (by decide) hj (by omega)
  unfold StackBytes.cell at a
  rw [UInt64.add_sub_cancel, show UInt64.ofNat (8*0) = 0 by rfl, UInt64.add_zero,
    Nat.mul_succ 8 j, Nat.add_comm (8*j), UInt64.ofNat_add, ← UInt64.add_assoc] at a
  exact (congrArg UInt64.toBitVec a).trans
    (PackedTrap.serialized m 0x16cf50 xs (by omega) j (by omega))

theorem start (h : Kernel.Admitted i f k) (sz : Sizes) (t : CPU) (xs : TrapStart.Words)
    (len : xs.length = 22) (code : PhysicalFetch.intact f t.f.mem) :
    ∃ post, BootLong.trap f (PackedTrap.prepare t 0x16cf50 xs) = some (↑k.trap,post) ∧
      Match f k sz 0x16cf50 (initial k t.f.mem xs t.f.bp) (k.trap,post) ∧
      TrapReturn.snapshot (PackedTrap.view post.f.mem 0x16cf50) =
        TrapReturn.snapshot (TrapStart.view xs) := by
  obtain ⟨post,run,di,_,_,view⟩ := PackedTrap.handoff h.long t 0x16cf50 xs len
  rw [di] at view
  have frame : post.f = (initial k t.f.mem xs t.f.bp).frame := by
    rw [(BootLong.handoff h.long 0 _).2] at run
    have eq := (Prod.mk.inj (Option.some.inj run)).2
    refine (congrArg CPU.f eq.symm).trans ?_
    simp only [PackedTrap.prepare,Frame.push,Frame.store,initial,Width.bytes,
      show (0x16cf50 : Word) - 8 = 0x16cf48 by decide]
  obtain ⟨s,ms,_,pc,n,ent⟩ := h.toCertified.roots.2
  refine ⟨post,run,⟨⟨rfl,frame,?_⟩,⟨.site s,ms,pc.symm,?_,?_⟩,
    PrefixSites.fresh h.toCertified ms ent pc.symm,TrapFrame.entry h.elf code xs len⟩,?_⟩
  · intro r v mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact di
  · change Observable.Visible s _
    intro r hr
    rw [ent] at hr
    change r ∈ [Reg.di] at hr
    rw [List.mem_singleton.mp hr]
    exact ⟨0x16cf50,rfl⟩
  · simp only [FrameAt,ent,Incoming,initial,read_write_q,pc]
    exact ⟨by decide,by decide,.trap _ rfl⟩
  · unfold TrapReturn.snapshot
    erw [view 14 (by decide),view 15 (by decide),view 17 (by decide),
      view 20 (by decide),view 19 (by decide)]

end FormLang.Machine.SessionTrap
