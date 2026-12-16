import FormLang.Stage2.LinuxPackFault
import FormLang.Stage2.LinuxPackInput

/-! Exact terminal decision for both Linux transfer commands, for any file
admitted by the source verifier. This is the launcher entry-to-boundary
contract, not a claim about running the caller, instruction fetch, RET,
Linux exit, or arbitrary faults or concurrent changes to memory. The
payload requirements apply only after the guard and zero-count bypass.
See `pack`, `pack_none`, `unpack` for cursor and frame details, and
`pack_window`, `unpack_window` for the measured scratch-window effects. -/
namespace FormLang.Stage2.LinuxPack
open Backend.X64 (XSt)
open LinuxPort (addr)
open LinuxFile (Window)
open HostPacking (Span Width)
open Artifact (Bytes)

variable {q : Request} {p : Layout} {x : XSt} {file : Bytes} {f : Nat}

/-- This condition concerns only mappings, disjointness and representation.
In particular it allows cells which fail narrowing, and does not require
*any* payload mapping for an invalid guard or an empty transfer. -/
def Request.Accessible (q : Request) (p : Layout) (x : XSt) : Prop :=
  q.Valid → q.count ≠ 0 →
    match q.dir with
    | .pack => Buffers p x (addr q.src) (addr q.dst) (8*q.count) (q.width*q.count) ∧
        ∀ a ∈ ramWords p x q.src q.count, a < 2^64
    | .unpack => Buffers p x (addr q.src) (addr q.dst) (q.width*q.count) (8*q.count)

/-- The host's own width test is stricter at count zero. The raw command
accepts that case regardless of width, but never bypasses `Bounds`. -/
def Request.Accepts (q : Request) (p : Layout) (x : XSt) : Prop :=
  q.Valid ∧ (q.dir = .pack → q.count ≠ 0 →
    ∃ bs, HostPacking.pack q.width (ramWords p x q.src q.count) = some bs)

private theorem exclusive {P : Option Code} {ok : Prop}
    (result : (ok ∧ ∃ y, Returns P x y) ∨ (¬ok ∧ ∃ z, Rejects P x z)) :
    ((∃ y, Returns P x y) ↔ ok) ∧ ((∃ z, Rejects P x z) ↔ ¬ok) := by
  rcases result with ⟨yes,ret⟩ | ⟨no,z,exit⟩
  · exact ⟨iff_of_true ret yes,iff_of_false (fun ⟨_,bad⟩ => bad.no_return ret) (not_not_intro yes)⟩
  · exact ⟨iff_of_false exit.no_return no,iff_of_true ⟨z,exit⟩ no⟩

/-- The verified fragment always reaches exactly the predicted boundary.
`Returns.unique` identifies its state with any other execution reaching RET.
For unpacking we observe a physical prefix, not caller-supplied bytes. -/
theorem command_exact (seed : LinuxSeed.verify file = true) (entry : Entry f q x)
    (access : q.Accessible p x) :
    ((∃ y, Returns (image file) x y) ↔ q.Accepts p x) ∧
    ((∃ z, Rejects (image file) x z) ↔ ¬q.Accepts p x) := by
  apply exclusive
  by_cases good : q.Valid
  · by_cases zero : q.count = 0
    · obtain ⟨y,ret,_⟩ := empty seed entry good.1 zero
      exact .inl ⟨⟨good,fun _ nz => (nz zero).elim⟩,y,ret⟩
    have hw := good.2.resolve_left zero
    have payload := access good zero
    cases cmd : q.dir with
    | pack =>
      rw [cmd] at payload
      cases packed : HostPacking.pack q.width (ramWords p x q.src q.count) with
      | some bs =>
        obtain ⟨y,ret,_⟩ := pack seed entry cmd good.1 payload.1 packed
        exact .inl ⟨⟨good,fun _ _ => ⟨bs,packed⟩⟩,y,ret⟩
      | none =>
        obtain ⟨z,exit,_⟩ := pack_none seed entry cmd good.1 hw payload.1 payload.2 packed
        refine .inr ⟨fun h => ?_,z,exit⟩
        obtain ⟨_,ok⟩ := h.2 cmd zero
        cases packed.symm.trans ok
    | unpack =>
      rw [cmd] at payload
      let bs := (wire 8 (ramWords p x q.src q.count)).take (q.width*q.count)
      have len : bs.length = q.width*q.count := by
        apply List.length_take_of_le
        rw [wire_length,ramWords_length]
        exact Nat.mul_le_mul_right _ (by unfold Width at hw; omega)
      have buffers : Buffers p x (addr q.src) (addr q.dst) bs.length (8*q.count) := by
        rw [len]; exact payload
      obtain ⟨y,ret,_⟩ := unpack seed entry cmd good.1 hw len buffers
        ((holds_ramWords p x q.src q.count).take _)
      refine .inl ⟨⟨good,?_⟩,y,ret⟩
      intro eq; cases cmd.symm.trans eq
  · obtain ⟨z,exit,_⟩ := invalid seed entry good
    exact .inr ⟨fun h => good h.1,z,exit⟩

/-- Neither a successful pack nor a successful machine trace is assumed.
The exact measured size is essential: a zero-padded window alone cannot
distinguish a trailing NUL. Rejection here describes the *raw* command if
issued despite a failed source narrowing check. -/
theorem pack_window_exact {data size width : Nat} {s : Span} {w : Window f 10000000}
    (seed : LinuxSeed.verify file = true) (span : HostPacking.measure data size width = some s)
    (site : PackSite p w x data size width s)
    (cells : ∀ a ∈ ramWords p x data s.count, a < 2^64) :
    (∀ bs, HostPacking.pack width (ramWords p x data s.count) = some bs ↔
      bs.length = size ∧ ∃ z, Returns (image file) x z ∧ w.Padded z s.last bs) ∧
    (HostPacking.pack width (ramWords p x data s.count) = none ↔
      ∃ z, Rejects (image file) x z ∧ Stable x z ∧
        FirstFault (image file) p (packRequest data width s) x z) := by
  obtain ⟨_,hw,_,_,_,len,_⟩ := HostPacking.measure_exact.mp span
  have bound := (measured_bounds span).1
  have buffers := site.buffers span
  have success (bs : Bytes) (ok : HostPacking.pack width (ramWords p x data s.count) = some bs) :
      bs.length = size ∧ ∃ z, Returns (image file) x z ∧ w.Padded z s.last bs := by
    have eq : bs.length = size := by rw [HostPacking.pack_length ok,ramWords_length,len]
    rw [← eq] at span site
    obtain ⟨z,ret,_,padded⟩ := pack_window seed span site ok
    exact ⟨eq,z,ret,padded⟩
  refine ⟨fun bs => ⟨success bs,?_⟩,⟨pack_none seed site.entry rfl bound hw buffers cells,?_⟩⟩
  · rintro ⟨eq,z,ret,padded⟩
    apply (pack_exact seed site.entry rfl bound hw buffers cells bs).mpr
    refine ⟨eq.trans len,z,ret,?_⟩
    rw [Window.Padded,window_words site.layout] at padded
    have h := holds_ramWords p z 10000000 (s.last+1)
    rw [wire,← (HostPacking.pack_exact.mp padded).2.2] at h
    exact (Holds.append.mp h).1
  · rintro ⟨_,exit,_⟩
    cases packed : HostPacking.pack width (ramWords p x data s.count) with
    | none => rfl
    | some bs =>
      obtain ⟨_,z,ret,_⟩ := success bs packed
      exact (exit.no_return ⟨z,ret⟩).elim

end FormLang.Stage2.LinuxPack
