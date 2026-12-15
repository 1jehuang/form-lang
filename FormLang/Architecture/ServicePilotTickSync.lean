import FormLang.Architecture.ServicePilotTickEffect
import FormLang.Architecture.ServicePilotTickTag
import FormLang.Architecture.ServicePilotTickCold

/-! Match a charged machine to the same reference instruction. A timer
return does not preserve all memory, or the old TLB, PSC or data cache.
Only compare the cells needed for private execution and later retirement.
The post-return machine itself supplies every subsequent translation. -/
namespace FormLang.Architecture.ServicePilotTickSync
open Backend.X64 Sys.KBootPages
open BootPair (token)
open ServicePilotWitnessElf (pilot)
open ServicePilotDeliveredAD (OffTables)
open ServicePilotTickEffect (Effect)
open ServicePilotTickPages (Valid)

structure Sync (budget : Nat) (y x : XSt) : Prop where
  agrees : ServicePilotTickUser.Agrees y x
  ready : BootCacheWalk.Ready pilot .a x.m
  valid : Valid x.m.tlb
  key : x.m.pkru = 0
  job : x.m.cr3 = jobCR3 pilot .a
  inactive : ∀ tag, tag ≠ X86.pcid x.m → x.m.tlb tag = fun _ => none
  record : x.m.mem (token false + 8) = y.m.mem (token false + 8)
  peer : x.m.mem (token false + 16) = y.m.mem (token false + 16)
  controller : ∀ a, 0x117000 ≤ a → x.m.mem a = y.m.mem a
  ticks : x.m.mem (token false + 40) = budget
  idle : x.m.mem 0x113000 = 0
  privateEq : ∀ t a, privateByte t a → x.m.mem a = y.m.mem a

variable {x y z w : XSt} {i : XInstr} {budget : Nat}

theorem start {ram pc} (cold : ServicePilotTickCold.Cold ram y pc x) : Sync 2 y x :=
  ⟨cold.agrees, cold.ready, by rw [cold.empty]; exact ServicePilotTickPages.cold,
    cold.key, cold.job, fun tag _ => congrFun cold.empty tag, cold.record, cold.peer,
    cold.controller, cold.budget, cold.idle, cold.privateEq⟩

private theorem retained (e : Effect y x z w) {a : Nat} (hi : 0x109000 ≤ a)
    (off : OffTables a) : w.m.mem a = x.m.mem a ∧ z.m.mem a = y.m.mem a := by
  apply (e.memory a off).resolve_right
  intro bad
  have top := bad.1.2
  simp only [root] at top
  omega

private theorem same (e : Effect y x z w) {a : Nat} (hi : 0x109000 ≤ a)
    (off : OffTables a) (eq : x.m.mem a = y.m.mem a) : w.m.mem a = z.m.mem a := by
  obtain ⟨l,r⟩ := retained e hi off
  exact l.trans (eq.trans r.symm)

theorem Sync.advance (s : Sync budget y x) (e : Effect y x (exec1 i y) (exec1 i x)) :
    Sync budget (exec1 i y) (exec1 i x) := by
  obtain ⟨rootEq, tags⟩ := ServicePilotTickTag.control s.ready i
  refine ⟨e.agrees, e.ready, e.valid, e.key.trans s.key, rootEq.trans s.job, ?_,
    same e (by decide) (ServicePilotDeliveredAD.root_off false) s.record,
    same e (by decide) (ServicePilotDeliveredAD.peer_off false) s.peer,
    ?_, ?_, ?_, ?_⟩
  · intro tag ne
    rw [X86.pcid, rootEq] at ne
    exact (tags tag ne).trans (s.inactive tag ne)
  · intro a hi
    apply same e (by omega) _ (s.controller a hi)
    intro t; cases t <;> simp only [ServicePilotDenied.TableByte, root] <;> omega
  · exact (retained e (by decide) (a := token false + 40) (by
      intro t; cases t <;> unfold ServicePilotDenied.TableByte <;> decide)).1.trans s.ticks
  · exact (retained e (by decide) (a := 0x113000) (by
      intro t; cases t <;> unfold ServicePilotDenied.TableByte <;> decide)).1.trans s.idle
  · intro t a ha
    rcases e.memory a (ServicePilotTickEffect.off ha) with ⟨l,r⟩ | ⟨_,eq⟩
    · exact l.trans ((s.privateEq t a ha).trans r.symm)
    · exact eq

theorem Sync.text {mem : BootByteWalk.Bytes} (s : Sync budget y x)
    (ref : ServicePilotLiveDecode.Text mem y) : ServicePilotLiveDecode.Text mem x :=
  fun a lo hi => (s.controller a (by omega)).trans (ref a lo hi)

#print axioms start
#print axioms Sync.advance
end FormLang.Architecture.ServicePilotTickSync
