import FormLang.Stage2.HostedProofFrame
import FormLang.Stage2.HostedProofPacketCopy

/-!
# Term packet suffix for `bootstrap/proofs.form`

The first length is stored one cell beyond the copied NUL. The subsequent
headers use the image size and the actual final source index, respectively.
No assumption about the contents or nonemptiness of any span is needed.
-/
namespace FormLang.Stage2.HostedProof.Packet
open ProofDriver ProofJobs SelfHost SelfHost.Stage1

variable {h g : RAM} {j : Job} {a n k : Nat} {s : St}

private theorem activeDst (pre : Active h j a n s) (v : Nat) :
    Active h j a n (setReg s R.dst v) := by
  refine pre.transport (fun _ _ _ _ _ => rfl) ?_
  intro r hr
  have ne : r ≠ R.dst := by rintro rfl; revert hr; decide
  exact ite_eq_right ne

namespace Span

private def words : Span → RAM → Cells
  | .image, h => (snapshot h).image
  | .source, h => (snapshot h).source
  | .payload, h => (snapshot h).payload

private def start (b : Span) (s : St) (k : Nat) :=
  counter s (Isa.upd s.mem (16777216 + k) (b.len s s.mem)) 0

private theorem input (b : Span) (l : Layout h) (pre : Active h j a n s) :
    At s.mem (b.src s) (b.words h) ∧ (b.words h).length = b.len s s.mem ∧
      b.src s + (b.words h).length ≤ 16777216 := by
  have keep := pre.live.keep
  cases b <;> simp only [words,src,len,pre.live.regs.image,pre.live.regs.size]
  · refine ⟨keep.image l, read_length, ?_⟩
    rw [snapshot,read_length]
    exact (of_decide_eq_true l.bounded).2.2.2.2.2.1
  · refine ⟨keep.source l, read_length.trans (keep.header 12013 (by decide)).symm, ?_⟩
    have := l.source_bound
    simp only [snapshot,read_length]; omega
  · refine ⟨keep.payload l, read_length.trans (keep.header 12014 (by decide)).symm, ?_⟩
    have := l.payload_bound
    simp only [snapshot,read_length]; omega

/-- The header store does not change the length or the bytes reread in
this loop. The length used for `p` on exit is the actual copied count. -/
private theorem afterHeader (b : Span) (l : Layout h) (pre : Active h j a n s)
    (mem : Guest s.mem g) (lo : 16777216 ≤ s.regs R.dst)
    (dst : s.regs R.dst + b.offset = 16777216 + k + 1)
    (room : k + (counted (b.words h)).length ≤ 16777216) :
    ∃ t, Run b.loop (b.start s k) b.done t [] ∧ Active h j a n t ∧
      t.regs R.dst = s.regs R.dst ∧ t.regs R.p = (b.words h).length ∧
      Guest t.mem (write g k (counted (b.words h))) ∧ SameResults s.mem t.mem := by
  obtain ⟨data,len,rd⟩ := b.input l pre
  let m := Isa.upd s.mem (16777216 + k) (b.len s s.mem)
  have data' : At m (b.src s) (b.words h) := At_upd_out data (.inr (by omega))
  have len' : (b.words h).length = b.len s m := by
    rw [len]
    cases b
    · rfl
    · exact (ite_eq_right (show 12013 ≠ 16777216 + k by omega)).symm
    · exact (ite_eq_right (show 12014 ≠ 16777216 + k by omega)).symm
  simp only [counted,List.length_cons] at room
  have run := b.copy s data' len' rd lo (by omega)
  rw [dst] at run
  have low (i : Nat) (hi : i < 16777216) :
      write m (16777216 + k + 1) (b.words h) i = s.mem i := by
    rw [write_out (.inl (by omega))]
    exact ite_eq_right (show i ≠ 16777216 + k by omega)
  refine ⟨_,run,?_,rfl,rfl,?_,fun i hi => low i (by unfold ResultCell at hi; omega)⟩
  · apply pre.transport
    · exact fun i hi _ _ _ => low i hi
    · intro r hr
      have ne : r ≠ R.p := by rintro rfl; revert hr; decide
      exact ite_eq_right ne
  · change Guest (write m (16777216 + k + 1) (b.words h)) _
    unfold m
    rw [← len]
    exact mem.write k (counted (b.words h))

private theorem imageHeader (last : s.regs R.job = s.regs R.end)
    (addr : s.regs R.dst + 1 = 16777216 + k) (room : k < 16777216) :
    Run B.term_input s B.term_image (start .image s k) [] := by
  have word : s.regs R.dst + 1 < 2^64 := by omega
  have hi : s.regs R.dst + 1 < 33554432 := by omega
  have off : s.regs R.dst + 1 ≠ 9999 := by omega
  unfold start
  rw [← addr]
  exact Run.no (decide_eq_false (not_not_intro last)) trivial trivial
    (Run.store off ⟨trivial,trivial,word⟩ trivial hi (Run.assign trivial (Run.label Run.refl)))

private theorem sourceHeader (addr : s.regs R.dst + 2 + s.regs R.size = 16777216 + k)
    (room : k < 16777216) :
    Run B.source_header s B.term_source (start .source (setReg s R.dst (16777216 + k)) k) [] := by
  have base : s.regs R.dst + 2 < 2^64 := by omega
  have word : s.regs R.dst + 2 + s.regs R.size < 2^64 := by omega
  have hi : s.regs R.dst + 2 + s.regs R.size < 33554432 := by omega
  have off : s.regs R.dst + 2 + s.regs R.size ≠ 9999 := by omega
  unfold start
  rw [← addr]
  exact Run.assign ⟨⟨trivial,trivial,base⟩,trivial,word⟩ (Run.store off trivial
    ⟨trivial,show 12013 < 33554432 by decide⟩ hi (Run.assign trivial (Run.label Run.refl)))

private theorem payloadHeader (addr : s.regs R.dst + 1 + s.regs R.p = 16777216 + k)
    (room : k < 16777216) :
    Run B.payload_header s B.term_payload (start .payload (setReg s R.dst (16777216 + k)) k) [] := by
  have base : s.regs R.dst + 1 < 2^64 := by omega
  have word : s.regs R.dst + 1 + s.regs R.p < 2^64 := by omega
  have hi : s.regs R.dst + 1 + s.regs R.p < 33554432 := by omega
  have off : s.regs R.dst + 1 + s.regs R.p ≠ 9999 := by omega
  unfold start
  rw [← addr]
  exact Run.assign ⟨⟨trivial,trivial,base⟩,trivial,word⟩ (Run.store off trivial
    ⟨trivial,show 12014 < 33554432 by decide⟩ hi (Run.assign trivial (Run.label Run.refl)))

end Span

/-- Execute the final-job test and append all three counted spans to the
fresh text. The bounds come from `packet_room`, not from branch outcomes. -/
theorem term (ctx : Context h j a n) (pre : Active h j a n s) (kind : j.kind = 3)
    (dst : s.regs R.dst = 17301504 + j.text.length)
    (mem : Guest s.mem (write (fun _ => 0) 524288 (j.text ++ [0]))) :
    ∃ t, Run B.term_input s B.invoke t [] ∧ Invoke h j a n t ∧ SameResults s.mem t.mem := by
  let x := 524288 + (j.text ++ [0]).length
  let y := x + (counted (snapshot h).image).length
  let z := y + (counted (snapshot h).source).length
  have fit : z + (counted (snapshot h).payload).length < 16777216 := by
    have room := packet_room ctx.layout.bounded ctx.valid
    rw [packet,ite_eq_left kind] at room
    apply Nat.lt_trans _ (show 2300000 < 16777216 by decide)
    simpa only [z,y,x,List.length_append,Nat.add_assoc] using room
  have hz : z < 16777216 := Nat.lt_of_le_of_lt (Nat.le_add_right ..) fit
  have hy : y < 16777216 := Nat.lt_of_le_of_lt (Nat.le_add_right ..) hz
  have hx : x < 16777216 := Nat.lt_of_le_of_lt (Nat.le_add_right ..) hy
  have last : s.regs R.job = s.regs R.end := by rw [pre.job,pre.live.regs.end,ctx.last kind]
  have d : s.regs R.dst + 1 = 16777216 + x := by
    simp only [x,List.length_append,List.length_cons,List.length_nil]; omega
  have first := Span.imageHeader last d hx
  have lo : 16777216 ≤ s.regs R.dst := by
    rw [dst]; exact Nat.le_trans (show 16777216 ≤ 17301504 by decide) (Nat.le_add_right ..)
  obtain ⟨u,isa,cu,du,_,image,f₁⟩ := Span.afterHeader .image ctx.layout pre mem (k := x)
    lo (congrArg (· + 1) d) (Nat.le_of_lt hy)
  have d' : u.regs R.dst + 2 + u.regs R.size = 16777216 + y := by
    simp only [cu.live.regs.size,y,counted,List.length_cons,snapshot,read_length]; omega
  have second := Span.sourceHeader d' hy
  obtain ⟨v,src,cv,dv,pv,source,f₂⟩ := Span.afterHeader .source ctx.layout
    (activeDst cu (16777216 + y)) image (k := y) (Nat.le_add_right ..) rfl (Nat.le_of_lt hz)
  have d'' : v.regs R.dst + 1 + v.regs R.p = 16777216 + z := by
    change v.regs R.dst = 16777216 + y at dv
    change v.regs R.p = (snapshot h).source.length at pv
    simp only [z,counted,List.length_cons]; omega
  have third := Span.payloadHeader d'' hz
  obtain ⟨t,body,ct,_,_,payload,f₃⟩ := Span.afterHeader .payload ctx.layout
    (activeDst cv (16777216 + z)) source (k := z) (Nat.le_add_right ..) rfl (Nat.le_of_lt fit)
  refine ⟨t,Run.silentThen first (Run.silentThen isa (Run.silentThen second
    (Run.silentThen src (Run.silentThen third body)))),⟨ct,?_⟩,f₁.trans (f₂.trans f₃)⟩
  rw [packet,ite_eq_left kind,writeAppend,writeAppend,writeAppend]
  exact payload

end FormLang.Stage2.HostedProof.Packet
