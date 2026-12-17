import FormLang.Architecture.ServiceResidentTransferGuest
import FormLang.Architecture.ServiceResidentTransferExact

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)
/-- A cut after the debit, including the boundary itself and guest entry.
The caller can inspect a live pre-store word or resume from exactly this RAM. -/
structure Cut (i : Nat) (q : Request) (w c : XSt) (k : Nat) (v : S) : Prop where
  paid : Paid i q w
  before : Path i q 0x11e6cb w v.pc v.cpu k
  after : Path i q v.pc v.cpu 0x10040f c (ServiceResidentStage.cost q.code.length - k)
  code : Code v.cpu.m.mem
  reached : run k (entry w) = some v
  resume : run (ServiceResidentStage.cost q.code.length - k) v = some ⟨0x10040f,c⟩
  memory : ∀ a, ¬ Write q a → v.cpu.m.mem a = w.m.mem a
  access : k < ServiceResidentStage.cost q.code.length → Allowed i q v

variable {ram dev e q w c b j k v}

theorem Entered.cut (h : Entered ram dev e q w c b j)
    (p : drive k (entry w) = some v) : Cut e.frame.owner q w c k v := by
  unfold entry at p
  have stop : exit 0x10040f := Or.inl rfl
  have le := (first (h.path.replay h.text).2 stop k).1.mp (by rw [p]; exact nofun)
  obtain ⟨pc,x,a,d⟩ := h.path.cut k le
  have before := a.replay h.text
  have eq := Option.some.inj (p.symm.trans before.2)
  subst v
  have live := a.code h.text
  exact ⟨h.paid,a,d,live,before.1,(d.replay live).1,a.keep,
    fun lt => d.allowed live (Nat.sub_pos_of_lt lt)⟩

/-- No extra tick, scratch reset or reconstructed argument at the debit. -/
theorem issued {x y z} (a : Issue.Execution x e y w) (g : Gate.Accepted z x e.frame.owner)
    (ok : Issue.choice x e = .run q) (k : Nat) :
    drive (Issue.elapsed x e + k) (Gate.entry z) = drive k (entry w) := by
  rw [drive_add,prior a g _ (Nat.le_refl _),a.run g,ok]
  rfl

#print axioms Entered.cut
#print axioms issued

end FormLang.Architecture.ServiceResidentWitnessElf.Transfer
