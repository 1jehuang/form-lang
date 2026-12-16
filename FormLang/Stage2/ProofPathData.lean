import FormLang.Stage2.ProofPathOutput

/-! Reuse the actual command 5 between pack_path and directory. In
particular neither a second, path-free packing run nor equality to its
machine state is required. Both private windows may start dirty. -/
namespace FormLang.Stage2.ProofGate.Egress
open Artifact (Bytes)
open Backend.X64 (XSt)
open LinuxPack (Layout packRequest)
open LinuxPath
open LinuxMetadata (Cursor)
open LinuxPort (addr)
open LinuxFile (Window)
open HostPath (Parts)
open NativePublication (count)

variable {g : Buffer} {m : Nat → Nat} {n ptr i : Nat} {bs seed : Bytes} {s : Parts}
  {v : Cursor} {l : Layout} {z : XSt} {span : HostPacking.Span} {a : HostPath.Memory}

structure Scratch (g : Buffer) (size : Nat) : Prop where
  same : ∀ i ≤ size/8, g.scratch.phys (addr (10000000+i)) = g.atWord (10000000+i)
  fits : ∀ i < size/8, ram g.layout g.ram (10000000+i) < 2^64

private theorem cleared (l z a span) :
    ram l (clear l z a span) (10000000+span.last) = 0 ∧
    ram l (clear l z a span) (12000000+span.last) = 0 := by
  unfold clear
  constructor
  · rw [copy_frame _ (.inl (by omega))]; exact copy_get (i := 0) [0] (by decide)
  · exact copy_get (i := 0) [0] (by decide)

private theorem before (head : HostPath.Header a) (hi : span.last < 2000000) (lt : i < span.last) :
    ram l (clear l z a span) (10000000+i) = ram l z (10000000+i) := by
  have bound := HostPacking.powers_bound head.2.2.1 head.2.2.2
  rw [clear,copy_frame _ (.inl (by omega)),copy_frame _ (.inl (by omega)),
    copy_frame _ (.inr (by omega)),copy_frame _ (.inr (by simp; omega))]

abbrev AtDirectory (seed : Bytes) (g : Buffer) (m : Nat → Nat) (ptr : Nat) (s : Parts)
    (bs : Bytes) (v : Cursor) := Prepared seed g.layout g.frame (start g m ptr) s bs v

/-- Source identity, actual RET, and the two clear sites. The path
commands, including the fallback parent, are the prefix of this run. -/
theorem data (cand : HostFile.candidate m n = some bs)
    (done : AtDirectory seed g m ptr s bs v) :
    let span : HostPacking.Span := ⟨count m,bs.length/8⟩
    ∃ y z w, WritePack seed g.layout g.frame (start g m ptr) s y z ∧
      LinuxPack.ramWords g.layout (clear g.layout z (input g m ptr) span) 3700000 (count m) =
        NativePublication.words m ∧
      Sent seed g.layout g.frame (clear g.layout z (input g m ptr) span)
        (packRequest 3700000 4 span) w bs ∧ v.x = copy g.layout w 50007 [6] := by
  obtain ⟨y,z,pack,t,w,meas,_,_,last,run⟩ := done
  obtain ⟨_,_,d,len,width,_⟩ := header cand g ptr
  have measured := meas
  change HostPacking.measure (input g m ptr 50002) (input g m ptr 50003)
    (input g m ptr 50004) = some t at meas
  rw [d,len,width] at meas
  have et := Option.some.inj (meas.symm.trans (candidate_span cand).1)
  rw [et] at measured run
  have pos : count m ≠ 0 := by
    obtain ⟨measured,_,size,_⟩ := candidate_span cand
    have h : bs.length = 4 * count m := (HostPacking.measure_exact.mp measured).2.2.2.2.2.1
    omega
  rw [ite_eq_right pos] at run
  refine ⟨y,z,w,pack,?_,?_,last⟩
  · have src := pack.source measured
    unfold input at d
    rw [d] at src
    exact src.trans (copied g m ptr)
  · unfold input at d width
    rw [d,width] at run
    exact run

private theorem old (cand : HostFile.candidate m n = some bs) (ptr i) :
    input g m ptr (10000000+i) = ram g.layout g.ram (10000000+i) := by
  have room : 3700000 + count m ≤ 10000000 :=
    (HostPacking.measure_exact.mp (candidate_span cand).1).2.2.2.2.1
  rw [kept (by omega),copy_frame _ (.inr (by simp [NativePublication.words]; omega))]

theorem scratch (cand : HostFile.candidate m n = some bs)
    (access : Scratch g bs.length) (done : AtDirectory seed g m ptr s bs v) :
    g.scratch.Padded v.x (bs.length/8) bs ∧ ram g.layout v.x (12000000+bs.length/8) = 0 := by
  obtain ⟨_,z,w,pack,_,cmd,last⟩ := data cand done
  let t : HostPacking.Span := ⟨count m,bs.length/8⟩
  let u := clear g.layout z (input g m ptr) t
  let q := packRequest 3700000 4 t
  have room : t.last < 2000000 := (candidate_span cand).2.2.2.2
  have cap := (HostPacking.measure_exact.mp (candidate_span cand).1).1
  have entry : ∀ i ≤ t.last, g.scratch.cell (issue g.frame u q) i = ram g.layout u (10000000+i) := by
    intro i le
    rw [Window.cell,access.same _ le]
    exact issue_frame cmd.start.bank (.inr (by omega))
  have zero : g.scratch.cell (issue g.frame u q) t.last = 0 :=
    (entry _ (Nat.le_refl _)).trans (cleared ..).1
  have fits : ∀ i ≤ t.last, g.scratch.cell (issue g.frame u q) i < 2^64 := by
    intro i le
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · rw [zero]; decide
    rw [entry _ le,before (payload cand g ptr).1 room lt,pack.keeps (by omega)]
    change input g m ptr (10000000+i) < _
    rw [old cand]; exact access.fits i lt
  have pad : g.scratch.Padded w (bs.length/8) bs := cmd.patch.padded rfl access.same fits zero
  rw [last]
  constructor
  · have eq : g.scratch.words (copy g.layout w 50007 [6]) (bs.length/8) =
        g.scratch.words w (bs.length/8) := by
      apply List.map_congr_left
      intro i hi
      rw [Window.cell,Window.cell,access.same i (Nat.le_of_lt_succ (List.mem_range.mp hi))]
      exact copy_frame _ (.inr (by simp; omega))
    rw [Window.Padded,eq]; exact pad
  · rw [copy_frame _ (.inr (by simp; omega)),cmd.frame (.inr (by omega))
      (.inr (by simp only [addr,packRequest]; omega))]
    exact (cleared ..).2

end FormLang.Stage2.ProofGate.Egress
