import FormLang.Machine.PrefixClosed
import FormLang.Machine.TickCoverage
import FormLang.Machine.PagedUser
import FormLang.Machine.IOTrace
import FormLang.Machine.TerminalReflection

/-!
A single contract for the bytes accepted by the Form supervisor gate.
The CPU consumes only the file and the external world, never a source map.
The initial page walks describe boot, not arbitrary future CR3 values.
The fixed prefix uses instruction templates and device semantics, not the
ordinary instruction decoder. In particular, coverage is not a claim of
full x86, DMA, or device implementation correctness.
-/
namespace FormLang.Machine.FullImage
open Proc EndToEnd SourceClock

variable {i : Inputs} {f : File} {k : Kernel.Image}

/-- Each executable address has the loader's byte and boot permissions.
    Arbitrary changes confined to the fixed prefix cannot be admitted with
    the same inputs. Every other address belongs to one translated site. -/
structure Byte (i : Inputs) (f : File) (k : Kernel.Image) (p : Nat) : Prop where
  loaded : ∀ before, let m := TableBytes.bytes (TableBytes.setup f before)
    m p = (text f).byte p ∧ LoadedText.AtByte f before (BootEntryCode.dwords m) p
  owner : (p < k.raw.base ∧ ∀ g : File, PrefixClosed.Suffix f g k.raw.base →
      f[p - 0xff000]? ≠ g[p - 0xff000]? → ∃ e, Kernel.admit i g = .error e) ∨
    (k.raw.base ≤ p ∧ Kernel.Covers f k p)

theorem address (ok : Kernel.admit i f = .ok k) {p : Nat} (lo : 0x100000 ≤ p)
    (hi : p < 0x100000 + BootElf.textSize f) : Byte i f k p := by
  have a := Kernel.admitted ok
  constructor
  · intro before
    have lt : p - 0x100000 < BootElf.textSize f := by omega
    have data := TableBytes.fetched a.elf before lt
    have walk := LoadedText.fetchedText a.elf (TableBytes.tables a.elf before) lt
    rw [Nat.add_sub_of_le lo] at data walk
    exact ⟨data,walk⟩
  · rcases Nat.lt_or_ge p k.raw.base with lt|ge
    · exact .inl ⟨lt,fun _ h => PrefixClosed.refused ok h lo lt⟩
    · exact .inr ⟨ge,a.toCertified.covered ge hi⟩

/-- Parsing, declarations, resolved statements, globals, and the starting
    addresses of both top-level calls are linked to this very file. -/
structure Source (i : Inputs) (f : File) (k : Kernel.Image) : Prop where
  order : ∃ ms, i.sources.mapM (fun x => readModule x.2 (x.1 == "Entry")) = .ok ms ∧
    RowSite.Ordered (ms.flatMap Module.functions) k.program.layout k.program.rows k.sites ∧
    i.ordinary = (ms.flatMap Module.functions).map (fun d => (d.name,d.arity)) ∧
    pack f ms = .ok k.program.layout.globals ∧ i.uniqueNames = true ∧
    i.trusted = k.raw.entries.map (fun (n,a,_) => (n,a))
  roots : Kernel.Entry k "kernelStart" k.start ∧ Kernel.Entry k "kernelTrap" k.trap
  unshadowed : ∀ n a b, (n,a) ∈ i.trusted → (n,b) ∉ i.ordinary

theorem linked (ok : Kernel.admit i f = .ok k) : Source i f k := by
  have a := Kernel.admitted ok
  obtain ⟨ms,r,rows,o,g,u,t,_⟩ := KernelOrder.sound a.toCertified a.order
  exact ⟨⟨ms,r,RowSite.ordered rows a.relocate,o,g,u,t⟩,a.toCertified.roots,
    fun _ _ _ h => a.toCertified.noShadow h⟩

/-- This bound is on source transitions. The clock counts real decoded
    instructions *inside* each generated site and one transition for a
    fixed block or an interaction. It is not a bound on hardware cycles. -/
structure Through (f : File) (k : Kernel.Image) (w : World) (n : Nat) : Prop where
  cuts : ∀ r ≤ n, Running.Cut f k w r
  ticks : ∀ j ≤ time f k w n, Running.Tick f k w j
  fetch : ∀ j < time f k w n,
    ∃ t, BareCPU.execute f w j = some t ∧ TickCoverage.At f t
  stream : ∀ j ≤ time f k w n, ∀ r, time f k w r ≤ j → j < time f k w (r+1) →
    IOTrace.cpu f w j = some (IOTrace.source f k w r)
  terminal : ∀ r ≤ n, ∀ j ≤ time f k w r, ∀ t exit m, BareCPU.execute f w j = some t →
    t.out.next = .outside exit m → TerminalReflection.Terminal exit →
    let s := spec f k (sampled f k w) r
    (∃ src, s.out.next = .outside src m ∧ TerminalReflection.Terminal src ∧
      TerminalReflection.Matches f k m src exit) ∧ s.out.bank = t.out.bank ∧
    ∀ d, BareCPU.execute f w (j + (d+1)) = some (Session.quiet t)

theorem through {w n} (cuts : ∀ r ≤ n, Running.Cut f k w r)
    (ticks : ∀ j ≤ time f k w n, Running.Tick f k w j) : Through f k w n := by
  refine ⟨cuts,ticks,fun j h => TickCoverage.at_tick (ticks j (Nat.le_of_lt h))
    (ticks (j+1) h),?_,fun r hr _ hj _ _ _ => TerminalReflection.reflect (cuts r hr) hj⟩
  intro j le r lo hi
  have short : r ≤ n := Nat.le_of_not_lt fun gt =>
    Nat.not_le_of_lt (strict f k w gt) (Nat.le_trans lo le)
  rw [IOTrace.quiet lo hi (fun p hp => ticks p (Nat.le_trans hp le))]
  exact IOTrace.agreement (fun p hp => cuts p (Nat.le_trans hp short))
    (fun p hp => ticks p (Nat.le_trans (Nat.le_trans hp lo) le))

/-- Stack depth and indirect write windows are conditions on the source,
    not on an already successful machine execution. User stores are the
    direct-map results of live writable user translations. -/
structure Safe (f : File) (k : Kernel.Image) (w : World) : Prop where
  depth : ∀ j, Access.Limited k (spec f k (sampled f k w) j)
  internal : ∀ j, PagedUser.Internal f k (spec f k (sampled f k w) j)
  users : ∀ j, PagedUser.Users (spec f k (sampled f k w) j) ((sampled f k w).input j)

/-- Every accepted file gets an unconditional finite result up to and
    including the frontier. A failure of a sufficient safety condition is
    reported, not interpreted as a fault in the actual CPU. -/
structure Verified (i : Inputs) (f : File) (k : Kernel.Image) : Prop where
  elf : BootElf.accept f = true
  entry : BootElf.entry f = 0x10000c
  declarations : Source i f k
  text : ∀ p, 0x100000 ≤ p → p < 0x100000 + BootElf.textSize f → Byte i f k p
  bounded : ∀ w n, let u := sampled f k w; let z := Preflight.first f k u n
    Preflight.Interval f k u 0 n z ∧ (z.index < n → Ranked.Reason f k z.state (u.input z.index)) ∧
    Through f k w z.index
  running : ∀ w, Safe f k w → ∀ n, Through f k w n

theorem verified (ok : Kernel.admit i f = .ok k) : Verified i f k := by
  have elf := (Kernel.admitted ok).elf
  refine ⟨elf,BootElf.entry_eq elf,linked ok,fun _ => address ok,?_,?_⟩
  · intro w n u z
    obtain ⟨bad,cuts,ticks⟩ := Running.checked ok w n
    exact ⟨(Preflight.frontier ok u n).1,bad,through cuts ticks⟩
  · intro w safe n
    have r := PagedUser.execution ok safe.depth safe.internal safe.users
    exact through (fun j _ => r.cuts j) (fun j _ => r.every j)

end FormLang.Machine.FullImage
