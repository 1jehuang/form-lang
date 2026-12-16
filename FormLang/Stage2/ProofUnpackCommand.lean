import FormLang.Stage2.ProofRead
import FormLang.Stage2.LinuxPack

/-! Width-one `input_fd` handoff in `bootstrap/files.form`. `LinuxFile.site_source`
checks the spelling of the two guards, zero-count bypass and five stores.
We model those stores and entry with RDX at source level, not the caller,
CALL or RET. The caller can change frames and mappings after close. Only
the measured prefix must survive to just before those stores. In particular
we need no rule for the probe byte or unused bytes of the last word. -/
namespace FormLang.Stage2.ProofInbox
open Backend.X64 (XSt)
open LinuxFile (Window Outside passes)
open LinuxPort (addr slot word)
open LinuxSeed (hostWords hostBase)

namespace ReadPort

/-- Snapshot at the caller cut *before* it sets up command 6. -/
structure Handoff where
  frame : Nat
  x : XSt
  scratch : Window frame 10000000
  layout : LinuxPack.Layout

/-- The OS supplies a writable command page, a non-aliasing layout for
translated accesses and physical scratch names, not the command arguments
or an accepted execution. R14, R15 and DF remain caller obligations. The
prefix comparison is with the raw close reply, not with a supplied file. -/
structure Handoff.Access (g : Handoff) (p : ReadPort) (d : Nat) : Prop where
  page : LinuxPort.Hit g.frame true g.x.m
  df : g.x.df = false
  limit : g.x.r 14 = hostWords
  base : g.x.r 15 = hostBase
  src : LinuxPack.Mapped g.layout g.x (addr 10000000) p.size false
  dst : LinuxPack.Mapped g.layout g.x (addr d) (8*p.size) true
  layout : ∀ i ≤ p.size / 8,
    g.scratch.phys (addr (10000000+i)) = g.layout.phys (addr (10000000+i))
  target : ∀ i < p.size, Outside g.frame (g.layout.phys (addr (d+i))) ∧
    g.x.m.mem (g.layout.phys (addr (d+i))) < 2^64
  kept : (g.scratch.octets g.x (p.size / 8)).take p.size = p.payload p.c.x

/-- Store the measured count (not the caller limit or read probe). -/
def Handoff.prepare (g : Handoff) (d n : Nat) : XSt :=
  let slots := [(9995,d),(9996,10000000),(9997,n),(9998,1),(9999,6)]
  let mem := slots.foldl (fun m (i,v) => X86.upd m (slot g.frame i) v) g.x.m.mem
  let y := { g.x with m := { g.x.m with mem } }
  y.set 2 (word g.frame y 9999)

def Guards (p : ReadPort) (u y : XSt) : Prop :=
  passes p.r.frame u .input p.fd p.size = true ∧ passes p.c.frame y .close p.fd p.size = true

variable {g : Handoff} {p : ReadPort} {d m : Nat} {u y : XSt}

/-- Derive the two fall-through decisions from the saved command results. -/
theorem Execution.guards (ran : p.Execution d m u y) :
    p.Guards u y ↔ p.r.x.r 0 = p.size ∧ p.c.x.r 0 = 0 := by
  obtain ⟨rd,cl⟩ := ran.steps.outcomes ran.os.hit
  rw [Guards,rd.passes_iff,cl.passes_iff]; rfl

theorem Execution.accepts (ran : p.Execution d m u y) : p.Guards u y ↔ p.success := by
  rw [← ran.exact]
  unfold Guards result LinuxFile.inputResult
  simp only [Bool.and_eq_true]
  split
  · exact iff_of_true (by assumption) rfl
  · exact iff_of_false (by assumption) (by decide)

/-- `files.form` returns zero cells without even setting up command 6.
A failed close or errno at size zero is still rejected. -/
theorem Execution.empty (ran : p.Execution d m u y) (zero : p.size = 0) :
    p.result u y = if p.r.x.r 0 = p.size ∧ p.c.x.r 0 = 0 then some [] else none := by
  split
  · rename_i ok
    obtain ⟨rd,cl⟩ := ran.guards.mpr ok
    exact (LinuxPack.unpack_input_empty (after := p.after) ran.span zero rd cl).2
  · rename_i bad
    apply Option.eq_none_iff_forall_ne_some.mpr
    intro cells got
    exact bad (ran.guards.mp (ran.accepts.mpr (ran.exact.mp (by rw [got]; rfl))))

theorem Handoff.prepare_frame {a : Nat} (other : Outside g.frame a) (d n : Nat) :
    (g.prepare d n).m.mem a = g.x.m.mem a := by
  unfold Outside at other
  simp [prepare,XSt.set,X86.upd,other]

private theorem Handoff.Access.entry (h : g.Access p d) (ran : p.Execution d m u y) :
    LinuxPack.Entry g.frame (LinuxPack.unpackRequest d 1 ⟨p.size,p.size / 8⟩)
      (g.prepare d p.size) := by
  obtain ⟨small,_,_,hi,_⟩ := HostPacking.measure_exact.mp ran.span
  refine ⟨h.page.read,h.df,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [prepare,LinuxPack.unpackRequest,LinuxPack.Direction.id,word,X86.upd]
  · exact h.limit
  · exact h.base
  all_goals simp [prepare,LinuxPack.unpackRequest,word,X86.upd,slot,addr] <;> omega

/-- Discharge every entry slot and cell bound from the measured read, the
frame and the source writes. The command need not find clean destination RAM. -/
theorem Handoff.Access.site (h : g.Access p d) (ran : p.Execution d m u y) :
    LinuxPack.UnpackSite g.layout g.scratch (g.prepare d p.size) d p.size 1
      ⟨p.size,p.size / 8⟩ := by
  refine ⟨h.entry ran,fun i lt => h.src i lt,fun i lt => h.dst i lt,h.layout,?_⟩
  intro i lt
  obtain ⟨outside,fit⟩ := h.target i lt
  rw [Handoff.prepare_frame outside]; exact fit

/-- Recover the prefix at the actual post-store state of close. Both the
9987 write and the stores for command 6 preserve the private words. -/
theorem Handoff.Access.gap (h : g.Access p d) (ran : p.Execution d m u y) :
    (g.scratch.octets (g.prepare d p.size) (p.size / 8)).take p.size = p.payload y := by
  have room : p.size / 8 < 2000000 := (HostPacking.measure_room ran.span).2
  have same := g.scratch.words_frame (x := g.x) (y := g.prepare d p.size) room
    fun _ off => Handoff.prepare_frame off d p.size
  rw [Window.octets,same,← Window.octets,h.kept,payload,payload,Window.octets,Window.octets,
    p.after.words_return room (ran.steps.outcomes ran.os.hit).2]

end ReadPort

namespace ReadEnv

/-- The input payload command is reached only after an authorized read,
lookup, size check, exact count, successful close and nonzero count. No
valid syntax, non-NUL test or successful resolution is required here. -/
structure UnpackCall (env : ReadEnv) (path q : Path) (d m : Nat) (p : ReadPort) : Prop where
  call : ReadCall (observations env) path q d m
  opened : env q = some p
  within : p.size ≤ m
  count : p.r.x.r 0 = p.size
  closed : p.c.x.r 0 = 0
  nonempty : p.size ≠ 0

/-- No payload mapping or preserved prefix is required for a lookup
failure, a rejected read/close or the source zero-count bypass. -/
def Mappings (env : ReadEnv) (path : Path) : Prop :=
  ∀ ⦃q d m p⦄, UnpackCall env path q d m p → ∃ g : ReadPort.Handoff, g.Access p d

theorem unpackCall_iff {env : ReadEnv} {path q : Path} {d m : Nat} {p : ReadPort} {u y}
    (call : ReadCall (observations env) path q d m) (opened : env q = some p)
    (ran : p.Execution d m u y) : UnpackCall env path q d m p ↔ p.Guards u y ∧ p.size ≠ 0 :=
  ⟨fun h => ⟨ran.guards.mpr ⟨h.count,h.closed⟩,h.nonempty⟩,
   fun ⟨ok,nz⟩ => ⟨call,opened,ran.within,(ran.guards.mp ok).1,(ran.guards.mp ok).2,nz⟩⟩

end ReadEnv
end FormLang.Stage2.ProofInbox
