import FormLang.Machine.Ordinary

namespace FormLang.Machine.Supervisor
open Proc GateOrigins Spine
variable {i : Inputs} {f : File} {k : Kernel.Image} {sz : Sizes} {top : Nat}
    {o : Primitives.Op} {x : Out} {p : Native} {a : Ports.Effect}

theorem ret_agrees (e : Sample) (g : Frame) (v : Option Word) :
    Agrees (ret e g v) (pop g v) := by
  cases v <;> refine ⟨rfl,rfl,?_⟩ <;> intro r w m
  · contradiction
  · simp only [pop,results,List.mem_singleton,Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl⟩; rfl

/-- Dynamic memory exclusions are on actual arguments and physical
addresses; readback of the continuation is a conclusion. -/
theorem updated (h : Kernel.Admitted i f k) (sm : Ceiling top)
    (link : Match f k sz top x p) (loc : At k sz top x (.port o))
    (ok : AllowedPort f top x o) (e : Sample) (b : Ports.Bank) :
    let m := (Ports.eval b e.device (Ports.canonical x) o).mem
    Incoming k sz top {x.frame with mem := m} (o.pc k.raw) ∧ PhysicalFetch.intact f m := by
  intro m
  have entry : Incoming k sz top x.frame (o.pc k.raw) := loc.frame
  obtain ⟨lo,hi,back⟩ := entry
  have keep : Same x.frame.sp.toNat top x.frame.mem m :=
    fun a l u => PortEffects.frame _ _ _ _ _ (ok.1 a (.inl ⟨l,u⟩))
  refine ⟨⟨lo,hi,?_⟩,?_⟩
  · change Back k sz top m x.frame.bp _ (readLE m x.frame.sp 8).toNat _
    rw [keep.read sm (Nat.le_refl _) hi]
    apply back.keep sm
    intro addr l u
    have t := sm.small
    simp only [UInt64.toNat_add,UInt64.toNat_ofNat] at l
    exact keep addr (by omega) u
  · intro j l u
    have hi' := (BootElf.checked h.elf).2.2.2.1
    have lim : j < 0x100000 + BootElf.textSize f := u
    have r : (UInt64.ofNat j).toNat = j := by rw [UInt64.toNat_ofNat']; omega
    have sep := ok.1 (UInt64.ofNat j) (.inr (by rw [r]; exact ⟨l,u⟩))
    exact (congrArg UInt8.toNat (PortEffects.frame b e.device _ _ _ sep)).trans (link.text j l u)

theorem returning (h : Kernel.Admitted i f k) (sm : Ceiling top)
    (link : Match f k sz top x p) (loc : At k sz top x (.port o))
    (ok : AllowedPort f top x o) (e : Sample) (b : Ports.Bank) (v : Option Word)
    (eff : Ports.eval b e.device (Ports.canonical x) o = a) (returns : a.action = .ret v) :
    Match f k sz top (pop {x.frame with mem := a.mem} v) (ret e {x.frame with mem := a.mem} v) := by
  have r := updated h sm link loc ok e b
  rw [eff] at r
  have letter := ReturnIface.ret_spec (eff ▸ returns : (Ports.eval b e.device (Ports.canonical x) o).action = .ret v)
  let g := {x.frame with mem := a.mem}
  have eq := ret_agrees e g v
  have outputs : (∃ z, (pop g v).outputs = [(.ax,z)]) ∨
      (∃ d : Primitives.Op, d.present k.raw ∧ d.pc k.raw = o.pc k.raw ∧ Ports.returns d = false) := by
    cases v with
    | none => exact .inr ⟨o,loc.valid,rfl,letter.symm⟩
    | some w => exact .inl ⟨w,rfl⟩
  obtain ⟨ready,live⟩ := SpineResume.resume h (p := ret e g v) (y := pop g v) (q := o.pc k.raw)
    r.1.2.2 eq.1 outputs
  exact ⟨eq,ready,live,r.2⟩

end FormLang.Machine.Supervisor
