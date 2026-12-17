import FormLang.Stage2.HostedFileInput
import FormLang.Stage2.HostedFileDataNarrow

/-! Reach the directory open only after the whole caller payload has passed
measurement and narrowing. The model `HostPath.prepare` uses the *original*
RAM. The guest may already have overwritten all pathname and stack scratch.
-/
namespace FormLang.Stage2.HostedFile.Write
open HostPort
open Artifact (Bytes)
open HostPath (Parts)
open HostPacking (Span)

structure Entry (m : Mem) (a : Parts) (bs : Bytes) (s : St) : Prop where
  prep : HostPath.prepare m = some (a,bs)
  mode : s.regs R.mode = m 50000
  size : s.regs R.size = bs.length
  span : Measured s
  cwd : s.regs R.parent = LinuxMetadata.atCwd
  lo : 100000 ≤ s.regs R.name
  hi : s.regs R.name < 10000000
  dot : s.mem (s.regs R.name) = 46 ↔ a.name.head? = some 46
  status : report s.mem = .fail 3
  parent : bytes s.mem 51000 (a.parent.length+1) = a.parent ++ [0]
  base : bytes s.mem 52000 (a.name.length+1) = a.name ++ [0]
  payload : bytes s.mem 10000000 bs.length = bs
  padded : ∀ i ≤ bs.length/8, s.mem (10000000+i) = HostPacking.paddedWord bs i
  cleared : s.mem (12000000 + bs.length/8) = 0

inductive Preparation (s : St) (a : Parts) : Prop where
  | bad {t : St} {es : List Event} (reject : HostPath.prepare s.mem = none)
      (run : Run B.entry s B.halt t es) (records : Records es (Header.packs s.mem a))
      (status : report t.mem = .fail 3) (keeps : ∀ i, Caller i → Keeps s t es i)
  | ok {t : St} {es : List Event} {bs : Bytes} (ready : Entry s.mem a bs t)
      (run : Run B.entry s B.directory t es)
      (records : Records es (Header.packs s.mem a ++ narrowActions s.mem bs))
      (keeps : ∀ i, Caller i → Keeps s t es i)

variable {s u v t : St} {pre es : List Event} {a : Parts} {bs : Bytes} {k : Span}

private theorem payload (h : Header.Entry s a u pre) (write : 2 < s.mem 50000) :
    HostPath.prepare s.mem = (Measure.span u).bind fun span =>
      (HostPacking.pack (s.mem 50004) (HostPath.cells s.mem (s.mem 50002) span.count)).bind
        fun file => some (a,file) := by
  rw [HostPath.prepare,Option.bind_eq_bind,h.request,Option.bind_some,
    ite_eq_right (Nat.not_le.mpr write),Measure.span,h.data,h.width,h.size]
  change ((HostPacking.measure (s.mem 50002) (s.mem 50003) (s.mem 50004)).bind fun span =>
    HostPacking.pack (s.mem 50004) (HostPath.cells s.mem (s.mem 50002) span.count)).bind _ = _
  rw [Option.bind_assoc]

private theorem measured_status (h : Header.Entry s a u pre) (div : Measure.Post u v) :
    report v.mem = .fail 3 := by
  rw [report,div.frame 50005 (by decide) (by decide),div.frame 50006 (by decide) (by decide),
    div.error,div.frame 50008 (by decide) (by decide)]
  exact congrArg (fun r : Report => {r with error := 3}) h.status

private theorem measured_keeps (h : Header.Entry s a u pre) (div : Measure.Post u v)
    (i : Nat) (off : Caller i) : Keeps s v pre i := by
  have := off.status
  exact ⟨(div.frame i (by omega) off.stack).trans (h.keeps i off).frame,(h.keeps i off).before⟩

private theorem data_eq (h : Header.Entry s a u pre) (div : Measure.Post u v)
    (ok : Measure.span u = some k) : Data.packed v =
      HostPacking.pack (s.mem 50004) (HostPath.cells s.mem (s.mem 50002) k.count) := by
  obtain ⟨_,_,low,_,hi,_⟩ := HostPacking.measure_exact.mp ok
  rw [h.data] at low hi
  rw [Data.packed,div.regs R.width (.inl (by decide)),div.regs R.data (.inl (by decide)),
    h.width,h.data,(div.accepted k ok).1]
  apply congrArg (HostPacking.pack _)
  apply cells_eq
  intro j lt
  exact (measured_keeps h div _ (caller (by omega) (by omega))).frame

private theorem narrow_status (p : Data.NarrowPost v t es) : report t.mem = report v.mem := by
  rw [report,p.frame (i := 50005) (by decide) (by decide),p.frame (i := 50006) (by decide) (by decide),
    p.frame (i := 50007) (by decide) (by decide),p.frame (i := 50008) (by decide) (by decide)]; rfl

private theorem narrow_record (h : Header.Entry s a u pre) (div : Measure.Post u v)
    (measured : Measured v) (hit : Data.packed v = some bs) :
    Data.narrowActions v = narrowActions s.mem bs := by
  obtain ⟨_,width,_,_,_,len,_⟩ := HostPacking.measure_exact.mp measured
  have count : s.mem 50003 / s.mem 50004 = v.regs R.count := by
    rw [← h.size,← h.width,←div.regs R.width (.inl (by decide)),← div.regs R.size (.inl (by decide)),
      len,Nat.mul_div_cancel_left _ width.pos]
  simp only [Data.narrowActions,hit,narrowActions,count,div.regs R.width (.inl (by decide)),
    div.regs R.data (.inl (by decide)),h.width,h.data]

private theorem entry (h : Header.Entry s a u pre) (div : Measure.Post u v)
    (measured : Measured v) (hit : Data.packed v = some bs) (n : Data.NarrowPost v t es)
    (prep : HostPath.prepare s.mem = some (a,bs)) : Entry s.mem a bs t := by
  have write := (prepared prep).2.1
  have reg (i) (fixed : Measure.Fixed i) : t.regs i = u.regs i := by
    have p : i ≠ R.p := by unfold Measure.Fixed at fixed; intro eq; subst i; revert fixed; decide
    have q : i ≠ R.q := by unfold Measure.Fixed at fixed; intro eq; subst i; revert fixed; decide
    exact (n.regs i p q).trans (div.regs i fixed)
  have high := h.packed.high
  have low := h.packed.low
  have kept (i) (lo : 51000 ≤ i) (hi : i < 10000000) : t.mem i = u.mem i :=
    (n.frame (by omega) (.inl hi)).trans (div.frame i (by omega) (by omega))
  have size := Data.packed_size measured hit
  have ready := HostPath.prepare_exact.mp prep
  have len := ready.path.window.2.1
  have name := ready.path.legal.2.1
  have last := (HostPacking.measure_exact.mp measured).2.2.2.2.2.2
  refine ⟨prep,(reg _ (.inl (by decide))).trans h.mode,?_,?_,(reg _ (.inr (by decide))).trans h.cwd,
    ?_,?_,?_,(narrow_status n).trans (measured_status h div),?_,?_,?_,?_,?_⟩
  · exact (n.regs _ (by decide) (by decide)).trans size.symm
  · rw [Measured,n.regs R.data (by decide) (by decide),n.regs R.size (by decide) (by decide),
      n.regs R.width (by decide) (by decide),n.regs R.count (by decide) (by decide),
      n.regs R.last (by decide) (by decide)]
    exact measured
  · rw [reg _ (.inl (by decide))]; exact low
  · rw [reg _ (.inl (by decide))]; exact high
  · rw [reg _ (.inl (by decide)),kept _ (by omega) high]; exact h.packed.dot
  · refine (bytes_eq ?_).trans (h.packed.parent write)
    intro i hi
    simp only [HostPath.Parts.raw,List.length_append] at len
    unfold HostPath.Parts.parent at hi
    split at hi
    · simp only [List.length_cons,List.length_nil] at hi; exact kept _ (by omega) (by omega)
    · exact kept _ (by omega) (by omega)
  · refine (bytes_eq ?_).trans (h.packed.base write)
    intro i hi; exact kept _ (by omega) (by omega)
  · rw [size]; exact n.content _ hit
  · rw [size,←last]; exact n.padded _ hit
  · rw [size,←last]; exact n.zero

/-- A rejection in the data phase has exactly the earlier pathname
commands, no kernel requests, and no data transfer. -/
theorem prepare (s : St) (fits : Fits s) (req : HostPath.request s.mem = some a)
    (write : 2 < s.mem 50000) : Preparation s a := by
  obtain ⟨u,pre,head,packs,h⟩ := Header.accept s a req
  rw [Header.dispatch,ite_eq_right (Nat.not_le.mpr write)] at head
  have header := (HostPath.request_exact.mp req).1
  obtain ⟨v,mid,div⟩ := Measure.run u (h.size.symm ▸ header.2.2.1) (h.width.symm ▸ header.2.2.2)
  have status := measured_status h div
  have kept := measured_keeps h div
  have eq := payload h write
  cases span : Measure.span u with
  | none =>
    rw [Measure.target,span] at mid
    rw [span] at eq
    exact .bad eq (head.thenSilent mid) packs status kept
  | some k =>
    simp only [Measure.target,span,Option.isSome_some,ite_true,h.mode,ite_eq_left write] at mid
    have start := head.thenSilent mid
    have measured := div.measured span
    have bounded := (SafePath.fits start fits packs.returned.replies).mem
    obtain ⟨t,es,steps,record,n⟩ := Data.narrow v bounded measured
    rw [span,Option.bind_some,← data_eq h div span] at eq
    have frame (i) (off : Caller i) : Keeps s t (pre ++ es) i := by
      have := off.slots
      exact (kept i off).trans (n.keeps (by omega) off.buffers)
    cases hit : Data.packed v with
    | none =>
      rw [Data.narrowTarget,hit] at steps
      rw [hit] at eq
      rw [Data.narrowActions,hit] at record
      have empty : es = [] := List.eq_nil_of_length_eq_zero record.length
      subst es
      rw [List.append_nil] at frame
      exact .bad eq (start.thenSilent steps) packs ((narrow_status n).trans status) frame
    | some bs =>
      rw [hit,Option.bind_some] at eq
      rw [Data.narrowTarget,hit] at steps
      rw [narrow_record h div measured hit] at record
      exact .ok (entry h div measured hit n eq) (start.trans steps) (packs.append record) frame

end FormLang.Stage2.HostedFile.Write
