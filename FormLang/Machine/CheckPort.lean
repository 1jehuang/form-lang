import FormLang.Machine.Window

namespace FormLang.Machine.CheckPort
open Proc Spine Supervisor

def check (f : File) (top : Nat) (x : Out) (o : Primitives.Op) : Bool :=
  let t := Ports.canonical x
  let clear := Window.clear f x.frame.sp.toNat top
  match o with
  | .memory .kCopy | .memory .kFill => clear (t.r .di) (t.r .dx).toNat
  | .memory .kZero => clear (t.r .di) (t.r .si).toNat
  | .memory .kSetWords => clear (t.r .di) (8 * (t.r .dx).toNat)
  | .control .save => clear (t.r .di) 512
  | .control .idle => decide (0x12d0c0 ≤ x.frame.sp.toNat ∧ x.frame.sp.toNat ≤ 0x16cff8)
  | .entropy => clear (t.r .di) (t.r .si).toNat &&
      (if t.r .si = 0 then true else clear (t.f.sp - 8) 8)
  | .enter => Window.clear f 0 0 (Observable.regs x .di) 176
  | _ => true

private theorem save (a p : Word) : 512 ≤ (a-p).toNat ↔ PhysicalFetch.away p 512 a := by
  constructor
  · intro h j hj e
    subst a
    rw [UInt64.add_comm p, UInt64.add_sub_cancel, UInt64.toNat_ofNat'] at h
    omega
  · intro h
    refine Nat.le_of_not_lt fun lt => h (a-p).toNat lt ?_
    rw [UInt64.ofNat_toNat, UInt64.add_comm p, UInt64.sub_add_cancel]

private theorem entry {f : File} (elf : BootElf.accept f = true) (p : Word) :
    Window.clear f 0 0 p 176 = true ↔ Separate f p ∧
      ∀ a, Guard.desc a → PhysicalFetch.away p 176 a := by
  rw [Window.clear_iff]
  constructor
  · intro h
    refine ⟨fun j l u => h _ (.inl (.inr ?_)), fun a d => h a (.inr d)⟩
    have bound := (BootElf.checked elf).2.2.2.1
    change j < 0x100000 + BootElf.textSize f at u
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : j < 2^64)]
    exact ⟨l,u⟩
  · rintro ⟨s,d⟩ a ((⟨_,b⟩|⟨l,u⟩)|g)
    · omega
    · simpa using s a.toNat l u
    · exact d a g

private theorem combined {f : File} {top : Nat} {x : Out} {o : Primitives.Op} :
    AllowedPort f top x o ∧ Guard.Protect x (.port o) ↔
    (∀ a, Window.area f x.frame.sp.toNat top a → PortEffects.Away (Ports.canonical x) a o) ∧
    (o = .control .idle → TimerWake.normal x.frame.sp) ∧
    (o = .enter → Separate f (Observable.regs x .di) ∧
      ∀ a, Guard.desc a → PhysicalFetch.away (Observable.regs x .di) 176 a) := by
  constructor
  · rintro ⟨⟨h,i,e⟩,d,g⟩
    exact ⟨fun a b => b.elim (h a) (d a), i, fun z => ⟨e z,g z⟩⟩
  · rintro ⟨h,i,e⟩
    exact ⟨⟨fun a b => h a (.inl b),i,fun z => (e z).1⟩,
      fun a b => h a (.inr b),fun z => (e z).2⟩

theorem exact_check {f : File} {top : Nat} {x : Out} {o : Primitives.Op}
    (elf : BootElf.accept f = true) : check f top x o = true ↔
    Supervisor.AllowedPort f top x o ∧ Guard.Protect x (.port o) := by
  rw [combined]
  cases o with
  | enter => simp [check,PortEffects.Away,entry elf]
  | memory h => cases h <;> simp [check,PortEffects.Away,RepCall.Away,Window.rep,Window.clear_iff]
  | control c => cases c <;> simp [check,PortEffects.Away,TimerWake.normal,save,Window.clear_iff]
  | entropy =>
    by_cases z : (Ports.canonical x).r .si = 0 <;>
      simp [check,PortEffects.Away,z,Window.clear_iff,PhysicalFetch.away,forall_and,ne_comm]
  | _ => simp [check,PortEffects.Away]

end FormLang.Machine.CheckPort
