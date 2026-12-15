import FormLang.Architecture.ServicePilotReentry
import FormLang.Architecture.ServicePilotLiveDecode
import FormLang.Architecture.ServicePilotTextFetch

/-! Every call uses the guest text bytes of one ELF load. At each live
decoder prefix, a query of the shared translation machinery returns those
very bytes. Queries are observations of that prefix: their poststates are
not interleaved with the data path. This is not an instruction-cache model.
The projected setup performs no implicit code or table refresh. -/
namespace FormLang.Architecture.ServicePilotOneLoad
open Backend.X64 Sys.KService
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (Text)
open ServicePilotFetchResidue (xfetch fetchStep)
open ServicePilotLoadedRun (load)
open ServicePilotHistory (Schedule Setup History Round)
open ServicePilotRecurring (Live Cleared Layout input stage)
open ServicePilotReentry (Local Resumed)
open ServicePilotLoadedRequest (initial placed)
open ServicePilotNormal (guest Execution Started)
open ServicePilotCallWarm (prime)
open ServicePilotCallWarm renaming post → afterCall
open ServicePilotGuestDecode (leave)
open ServicePilotRestoreRaw (raw)
open ServicePilotWitnessElf (pilot)
open Guest.Low.Wrapper (response)

variable {ram : Bytes} {x y z out : XSt} {q : Request} {n i : Nat}
  {l : Layout} {s : Setup} {u scratch : St} {f : Schedule} {qs : List Request} {rs : List Response}

/-- At a byte address inside the segment, read the aligned cell by the
modeled fetch and select the byte lane used by the live decoder. -/
def read (x : XSt) (a : Nat) : Option UInt8 :=
  (fetchStep x.m (cell a)).1.map fun w => UInt8.ofNat (Isa.getB w (a%8) 1)

def Fetch (m : Bytes) (x : XSt) : Prop :=
  ∀ a, 0x200000 ≤ a → a < 0x2001a2 → (xfetch x.m a).1 = some a ∧
    read x a = some (ServicePilotLiveDecode.bytes x a) ∧
    read x a = some (m a) ∧ pilot[ServicePilotLoadedText.fileOff a]? = read x a

theorem fetch (h : Text (load pilot ram) x) (t : ServicePilotTextFetch.Text x) :
    Fetch (load pilot ram) x := by
  intro a lo hi
  have same : read x a = some (ServicePilotLiveDecode.bytes x a) := by
    rw [read,(t (va := cell a) (by unfold cell; omega) (by unfold cell; omega)).2]; rfl
  have loaded := same.trans (congrArg some (h.byte lo hi))
  exact ⟨(t lo hi).1,same,loaded,(ServicePilotLoadedText.byte ram a lo hi).trans loaded.symm⟩

/-- A live prefix contains the translated next instruction, even when it
ends immediately before RET. No earlier choice of lifted PC is required. -/
structure Decoded (m : Bytes) (q : Request) (x z : XSt) (n : Nat) : Prop where
  run : ServicePilotLiveDecode.Run m x z n
  call : Fetch m (prime x)
  ret : Fetch m z
  int : Fetch m (leave z)
  every_prefix : ∀ {pc y k}, ServicePilotLiveDecode.Trace 0x200030 (afterCall x) pc y k →
    Fetch m y ∧ BootCacheWalk.Ready pilot .a y.m ∧ k+3 ≤ 95*q.code.length+78 ∧ k+3 ≤ 24398

theorem decode {gf : Nat → Nat} (text : Text (load pilot ram) (guest pilot x u))
    (e : Execution pilot q x scratch (load pilot ram) gf u z out n) :
    Decoded (load pilot ram) q (guest pilot x u) z n := by
  have a := e.start.entry
  have r := e.run
  have d := ServicePilotLiveDecode.live r text
  refine ⟨d,fetch d.primed (ServicePilotTextFetch.call a),
    fetch (text.at_ret r) (ServicePilotTextFetch.ret a r),
    fetch d.returned (ServicePilotTextFetch.interrupt a r),?_⟩
  intro pc y k seg
  have loaded := d.trace_iff.mp seg
  obtain ⟨rd,le,cost,_⟩ := ServicePilotGuestDecode.every_prefix ServicePilotRetirement.pilot_checks.code
    r ((ServicePilotLoadedText.trace_iff ram).1 loaded)
  exact ⟨fetch (d.every_prefix seg).text (ServicePilotTextFetch.loaded_prefix ram a r loaded),
    rd,cost,Nat.le_trans (Nat.add_le_add_right le _) e.cost.2⟩

theorem loaded (ram : Bytes) (x : XSt) : Text (load pilot ram) (initial ram x) := by
  intro a lo hi
  exact ite_eq_right (by omega)

private theorem above (l : Layout) (q : Request) (small : q.code.length ≤ 256)
    (a : Nat) (lo : 0x200000 ≤ a) : l.dt + 608 + 8*q.code.length ≤ a := by
  have := l.dev.upper; omega

theorem entry (t : Text (load pilot ram) x) (e : Started pilot q (input x q l) scratch u) :
    Text (load pilot ram) (guest pilot (input x q l) u) := by
  have p := placed x q _ _ l.ret l.dev e.entry.small l.hi
  intro a lo hi
  have := l.hi
  exact (e.prepared.controller a (by omega)).trans ((e.saved.controller a (by omega)).trans
    ((p.outside a (by omega) (.inr (above l q e.entry.small a lo))).trans (t a lo hi)))

theorem retained (t : Text (load pilot ram) x) (h : Round ram s x q y n) : Text (load pilot ram) y := by
  have r := h.returned
  obtain ⟨_,_,_,_,e,_⟩ := h
  intro a lo hi
  exact (r.outside a (by omega) (.inr (above s.layout q e.start.entry.small a lo))).trans (t a lo hi)

theorem history (t : Text (load pilot ram) x) (h : History ram f i x qs rs y n) :
    Text (load pilot ram) y := by
  induction h with
  | nil => exact t
  | cons step _ ih => exact ih (retained t step)

/-- The machine before a call came either from startup or from the previous
return. We can prove warm restore at the latter, without weakening the
ordinary execution supplied by the history. -/
structure Call (ram : Bytes) (s : Setup) (x : XSt) (q : Request) (y : XSt) (n : Nat)
    (u : St) (z out : XSt) (k : Nat) : Prop where
  execution : Execution pilot q (input x q s.layout) s.scratch (load pilot ram) s.gf u z out k
  decoded : Decoded (load pilot ram) q (guest pilot (input x q s.layout) u) z k
  rawState : y = raw out (input x q s.layout).m.mem
  cost : n = k+3
  tables : ∀ t j v, j < 4 → v < 512 →
    (guest pilot (input x q s.layout) u).m.mem ((Sys.KBootPages.root t+j)*4096+v) =
      x.m.mem ((Sys.KBootPages.root t+j)*4096+8*v)
  tail : ServicePilotReentry.Zero x → ∀ a, 0x107000+8*q.code.length ≤ a → a < 0x109000 →
    Scrub.Low.byte (guest pilot (input x q s.layout) u) a = 0
  warm : Local x → Resumed x (input x q s.layout) u

theorem witnessed (t : Text (load pilot ram) x) (l : Live x) (r : Round ram s x q y n) :
    ∃ u z out k, Call ram s x q y n u z out k := by
  obtain ⟨u,z,out,k,e,rawState,cost⟩ := r
  have h := (stage l s.layout e.start.entry.small).1
  exact ⟨u,z,out,k,e,decode (entry t e.start) e,rawState,cost,
    ServicePilotReentry.slots h e.start,fun a => ServicePilotReentry.suffix a h e.start,
    fun a => ServicePilotReentry.resume a h e.start⟩

/-- Select *any* call from one execution. The prefix and suffix share the
exact two boundary machines and counts. Only the first call needs the
startup arena invariant. Every later call can use the actual warm path. -/
theorem at_call {as bs : List Request} (h : History ram f i x (as ++ q::bs) rs y n)
    (t : Text (load pilot ram) x) (l : Live x) (clean : ServicePilotReentry.Zero x) :
    let s := f (i+as.length)
    ∃ prev next us vs a b c u z out k,
      History ram f i x as us prev a ∧ Call ram s prev q next b u z out k ∧
      History ram f (i+as.length+1) next bs vs y c ∧ rs = us ++ response next :: vs ∧ n = a+(b+c) ∧
      (as ≠ [] → Resumed prev (input prev q s.layout) u) ∧
      (∀ p, 0x107000+8*q.code.length ≤ p → p < 0x109000 →
        Scrub.Low.byte (guest pilot (input prev q s.layout) u) p = 0) ∧ Cleared next := by
  intro s
  obtain ⟨prev,us,vs,a,d,left,right,rfl,rfl⟩ := h.split
  have state : Live prev ∧ ServicePilotReentry.Zero prev := by
    by_cases first : as = []
    · subst as; cases left; exact ⟨l,clean⟩
    · obtain ⟨live,_,c⟩ := ServicePilotReentry.prior left first; exact ⟨live,c.arena⟩
  cases right with
  | cons step rest =>
    obtain ⟨u,z,out,k,r⟩ := witnessed (history t left) state.1 step
    exact ⟨_,_,_,_,_,_,_,u,z,out,k,left,r,rest,rfl,rfl,
      fun more => r.warm (ServicePilotReentry.prior left more).2.1,r.tail state.2,step.returned.clean⟩

#print axioms fetch
#print axioms decode
#print axioms history
#print axioms witnessed
#print axioms at_call

end FormLang.Architecture.ServicePilotOneLoad
