import FormLang.Machine.Session

namespace FormLang.Machine.ColdStart
open Proc Spine Supervisor Session

private def install (b : Ports.Bank) (arg : Word) (root : Nat) (ws : BootLong.Writes) : Ports.Bank :=
  { b with cr3 := root.toUInt64, cached := fun _ => false, bx := arg.toUInt32.toUInt64
           msr := ws.foldl (fun m w a => if a = w.1.toUInt64 then w.2.toUInt64 else m a) b.msr }

private def state {α : Type} (x : α) (b : Ports.Bank) (ps : BootLong.Writes) : State α :=
  ⟨⟨.inside x,b,ps.map (fun w => .out [.byte w.1.toUInt8 w.2.toUInt8])⟩,
    0x16d000, TrapReturn.snapshot (fun _ => 0)⟩

def source (f : File) (k : Kernel.Image) (before : BootPages.RAM) (arg : Word)
    (t : CPU) (b : Ports.Bank) : State Out :=
  state (SessionReset.initial f k before arg t.f.bp)
    (install b arg 0x124000 [(0xc0000080,(b.msr 0xc0000080).toNat ||| 0x901),
      (0xc0000081,0x13000800000000),(0xc0000082,0x100430),(0xc0000084,0xffffffff)]) BootLong.ports

def target (f : File) (before : BootPages.RAM) (arg : Word) (t : CPU) (b : Ports.Bank)
    (cr0 : Nat) : Option (State Native) := do
  let (_pages,r) ← BootEntryCode.interpret f before cr0 (b.msr 0xc0000080).toNat
  let ws ← BootLong.msrs f
  let ps ← BootLong.outs f 0x1001cf 13
  let (pc,post) ← BootLong.start f arg (SessionReset.cpu f before t)
  return state (pc.toNat,post) (install b arg r.cr3 (r.wrmsr :: ws)) ps

theorem linked {i : Inputs} {f : File} {k : Kernel.Image} (h : Kernel.Admitted i f k)
    (sz : Sizes) (before : BootPages.RAM) (arg : Word) (t : CPU) (b : Ports.Bank) (cr0 : Nat) :
    ∃ u, target f before arg t b cr0 = some u ∧ Link f k sz before (source f k before arg t b) u := by
  obtain ⟨_,_,_,ms,ps⟩ := BootLong.setup h.long
  obtain ⟨post,run,rel⟩ := SessionReset.start h sz before arg t
  simp only [target, BootEntryCode.checked h.init, ms, ps, Option.bind_eq_bind,
    Option.bind_some, run, Int.toNat_natCast]
  exact ⟨_,rfl,.inl rfl,rfl,rfl,⟨.inside rel,rfl,rfl⟩,fun _ _ => rfl⟩

end FormLang.Machine.ColdStart
