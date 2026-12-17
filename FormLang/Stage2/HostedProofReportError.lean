import FormLang.Stage2.HostedProofReportScan

/-! A failed job never issues a print request. The guest supplies a word,
not a pointer. Scan the original host names using that one-based index.
Zero and oversized indices leave the two position words at zero. -/
namespace FormLang.Stage2.HostedProof.Report
open SelfHost SelfHost.Stage1 ProofDriver ProofJobs

variable {h : RAM} {io : Ports} {j : Job} {a n : Nat} {s : St} {f : Fault}
  {ns : List Cells} {pos : Nat × Nat}

private structure Words (h : RAM) (n : Nat) (f : Fault) (pos : Nat × Nat) (s : St) : Prop where
  same : Preserved h s.mem
  checked : s.regs R.checked = n
  verdict : s.mem 12005 = 0
  error : s.mem 12006 = f.error
  kind : s.mem 12007 = f.kind
  code : s.mem 12008 = f.code
  index : s.mem 12009 = f.index
  start : s.mem 12010 = pos.1
  size : s.mem 12011 = pos.2

private theorem Words.advance (w : Words h n f pos s) (len : Nat) :
    Words h n f pos (advanced s s.mem len) :=
  ⟨w.same,w.checked,w.verdict,w.error,w.kind,w.code,w.index,w.start,w.size⟩

private theorem skip (p i k : Nat) (name : Cells) (ns : List Cells) (miss : k + 1 ≠ i) :
    locate p (i - k) (name :: ns) = locate (p + name.length + 1) (i - (k + 1)) ns := by
  match e : i - k with
  | 0 => rw [show i - (k + 1) = 0 by omega]; rfl
  | 1 => omega
  | l+2 => rw [show i - (k + 1) = l+1 by omega]; rfl

private def record (s : St) (len : Nat) : St :=
  store (store (scanned s len) 12010 (s.regs R.p)) 12011 len

private theorem record_run (s : St) (len : Nat) :
    Run B.found_index (scanned s len) B.halt (record s len) [] := by
  refine Run.store (show 12010 ≠ 9999 by decide) trivial trivial (show 12010 < 33554432 by decide) ?_
  refine Run.store (show 12011 ≠ 9999 by decide) trivial ⟨trivial,trivial⟩
    (show 12011 < 33554432 by decide) (Run.jump (l := .halt) ?_)
  change Run B.halt (store (store (scanned s len) 12010 (s.regs R.p)) 12011
    (s.regs R.p + len - s.regs R.p)) _ _ _
  rw [Nat.add_sub_cancel_left]
  exact Run.refl

private theorem Words.recorded (w : Words h n f (0,0) s) (len : Nat) :
    Words h n f (s.regs R.p,len) (record s len) := by
  refine ⟨?_,w.checked,w.verdict,w.error,w.kind,w.code,w.index,rfl,rfl⟩
  intro i hi
  have off := hi.2.1
  change Isa.upd (Isa.upd s.mem 12010 _) 12011 _ i = h i
  rw [Isa.upd,ite_eq_right (by omega),Isa.upd,ite_eq_right (by omega),w.same _ hi]

/-- The remaining relative index is the guest word minus the number of
names already passed. The subtraction saturates for a zero guest word. -/
private theorem diagnose (cur : Cursor s ns) (ne : ns ≠ [])
    (w : Words h n f (0,0) s) (bad : f.error ≠ 0) :
    ∃ t, Run B.report_name s B.halt t [] ∧
      Words h n f (locate (s.regs R.p) (f.index - s.regs R.index) ns) t := by
  induction ns generalizing s with
  | nil => exact (ne rfl).elim
  | cons name ns ih =>
    have err : s.mem 12006 ≠ 0 := by rw [w.error]; exact bad
    have scan := cur.scan.1
    by_cases hit : s.regs R.index + 1 = f.index
    · have eq := hit.trans w.index.symm
      rw [show f.index - s.regs R.index = 1 by omega,locate]
      refine ⟨_,Run.silentThen scan ?_,w.recorded name.length⟩
      exact Run.no (decide_eq_false err) ⟨trivial,show 12006 < 33554432 by decide⟩ trivial
        (Run.no (decide_eq_false (not_not_intro eq)) trivial ⟨trivial,show 12009 < 33554432 by decide⟩
          (record_run s name.length))
    have miss : s.regs R.index + 1 ≠ s.mem 12009 := by rw [w.index]; exact hit
    have next : Run B.report_name s B.next_name (scanned s name.length) [] :=
      Run.silentThen scan (Run.no (decide_eq_false err) ⟨trivial,show 12006 < 33554432 by decide⟩ trivial
        (Run.yes (l := .next_name) (decide_eq_true miss) trivial ⟨trivial,show 12009 < 33554432 by decide⟩
          Run.refl))
    rw [skip _ _ _ _ _ hit]
    cases ns with
    | nil =>
      have finish := cur.finish s.mem
      rw [ite_eq_right err] at finish
      rw [locate_miss (by rw [List.length_nil]; omega)]
      exact ⟨_,Run.silentThen next finish,w.advance name.length⟩
    | cons n' rest =>
      obtain ⟨more,cursor⟩ := cur.more (m := s.mem) (fun _ _ => rfl)
      obtain ⟨t,path,out⟩ := ih cursor (by simp) (w.advance name.length)
      exact ⟨t,Run.silentThen next (Run.silentThen more path),out⟩

private def patch (s : St) (f : Fault) : St :=
  store (store (store s 12006 f.error) 12008 f.code) 12009 f.index

private theorem failure {p : Code} (ctx : Context h j a n) (pre : Active h j a n s)
    (bad : f.error ≠ 0) (tag : f.kind = j.kind) (head : Run p s B.report (patch s f) []) :
    ∃ t, Run p s B.halt t [] ∧ Stopped h j a n f t := by
  have keep : Keep h (patch s f).mem := by
    apply pre.live.keep.transport
    intro i hi
    unfold Protected at hi
    change Isa.upd (Isa.upd (Isa.upd s.mem 12006 _) 12008 _) 12009 _ i = s.mem i
    rw [Isa.upd,ite_eq_right (by omega),Isa.upd,ite_eq_right (by omega),Isa.upd,ite_eq_right (by omega)]
  obtain ⟨start,cur⟩ := beginReport ctx keep pre.live.names pre.text
  have w : Words h n f (0,0) (initial (patch s f)) :=
    ⟨keep.same,pre.live.regs.checked,pre.live.clear.verdict,rfl,pre.live.tag.trans tag.symm,
      rfl,rfl,pre.live.clear.start,pre.live.clear.size⟩
  obtain ⟨t,path,out⟩ := diagnose cur ctx.nonempty w bad
  change Words h n f (locate (s.regs R.names) (f.index - 0) j.names) t at out
  rw [pre.live.names,Nat.sub_zero] at out
  refine ⟨t,Run.silentThen head (Run.silentThen start path),out.same,out.checked,?_⟩
  simp only [At_cons,At_nil,and_true]
  exact ⟨out.verdict,out.error,out.kind,out.code,out.index,out.start,out.size⟩

/-- `base` is one past the guest's low packet window. The load may
return any word, with no membership or index bound assumed. -/
private theorem loadGuest {g : RAM} {p : Code} {t : St} {addr off : Fin (2^64)}
    (base : s.regs R.base = 17301504) (guest : Guest s.mem g)
    (port : addr.val ≠ 9999) (small : addr.val < 33554432) (ok : off.val ≤ 524288)
    (tail : Run p (store s addr.val (g (524288 - off.val))) B.report t []) :
    Run (.scalar (.store (.lit addr) (.load (.bin (.reg R.base) .sub (.lit off)))) :: p)
      s B.report t [] := by
  have bound : s.regs R.base - off.val < 33554432 := by omega
  refine Run.store port trivial ⟨⟨trivial,trivial⟩,bound⟩ small ?_
  change Run p (store s addr.val (s.mem (s.regs R.base - off.val))) _ _ _
  rw [show s.regs R.base - off.val = 16777216 + (524288 - off.val) by omega,
    guest _ (by omega)]
  exact tail

private theorem replaceIndex (s : St) (v : Nat) :
    store (store s 12009 1) 12009 v = store s 12009 v := by
  refine NamedScalar.State.ext rfl ?_
  funext i
  by_cases eq : i = 12009 <;> simp [store,HostPort.store,Isa.upd,eq]

private theorem checkCode (s : St) (zero : s.mem 12008 = 0) :
    store (store s 12006 4) 12008 0 = store s 12006 4 := by
  refine NamedScalar.State.ext rfl ?_
  funext i
  by_cases eq : i = 12008
  · subst i; exact zero.symm
  · exact ite_eq_right eq

/-- Parsing reports the guest code and, only for a term batch, its index. -/
theorem parse_error (ctx : Context h j a n) (pre : ParseError h io j a n s) :
    ∃ t, Run B.parse_error s B.halt t [] ∧ Stopped h j a n (parseFault h io j) t := by
  refine failure ctx pre.toActive (show 2 ≠ 0 by decide) rfl ?_
  let g := parsed h io j
  let u := store (store s 12006 2) 12008 (g 524286)
  have guest := pre.result.low (show 12006 < 16777216 by decide) 2
  refine Run.store (show 12006 ≠ 9999 by decide) trivial trivial (show 12006 < 33554432 by decide) ?_
  refine loadGuest pre.live.regs.base guest (by decide) (by decide) (by decide) ?_
  refine Run.store (show 12009 ≠ 9999 by decide) trivial trivial (show 12009 < 33554432 by decide) ?_
  change Run _ (store u 12009 1) _ (store u 12009 (if j.kind = 3 then g 524285 else 1)) _
  split
  · rename_i term
    have ready : Guest (store u 12009 1).mem g :=
      (guest.low (show 12008 < 16777216 by decide) (g 524286)).low (by decide) 1
    refine Run.no (decide_eq_false (not_not_intro (pre.live.kind.trans term))) trivial trivial ?_
    refine loadGuest pre.live.regs.base ready (by decide) (by decide) (by decide) ?_
    exact Run.jump (l := .report) (replaceIndex u (g 524285) ▸ Run.refl)
  · rename_i other
    have ne : s.regs R.kind ≠ 3 := by rw [pre.live.kind]; exact other
    exact Run.yes (l := .report) (decide_eq_true ne) trivial trivial Run.refl

/-- Checker rejection retains the initialized zero code, including when
an arbitrary guest word fails to identify any declaration. -/
theorem check_error (ctx : Context h j a n) (pre : CheckError h io j a n s) :
    ∃ t, Run B.check_error s B.halt t [] ∧ Stopped h j a n (checkFault h io j) t := by
  refine failure ctx pre.toActive (show 4 ≠ 0 by decide) rfl ?_
  let g := checked h io j
  let u := store s 12006 4
  refine Run.store (show 12006 ≠ 9999 by decide) trivial trivial (show 12006 < 33554432 by decide) ?_
  refine Run.store (show 12009 ≠ 9999 by decide) trivial trivial (show 12009 < 33554432 by decide) ?_
  change Run _ (store u 12009 1) _
    (store (store (store s 12006 4) 12008 0) 12009 (if j.kind = 3 then g 524286 else 1)) _
  rw [checkCode s pre.live.clear.code]
  split
  · rename_i term
    have ready : Guest (store u 12009 1).mem g :=
      (pre.result.low (show 12006 < 16777216 by decide) 4).low (by decide) 1
    refine Run.no (decide_eq_false (not_not_intro (pre.live.kind.trans term))) trivial trivial ?_
    refine loadGuest pre.live.regs.base ready (by decide) (by decide) (by decide) ?_
    exact Run.label (replaceIndex u (g 524286) ▸ Run.refl)
  · rename_i other
    have ne : s.regs R.kind ≠ 3 := by rw [pre.live.kind]; exact other
    exact Run.yes (l := .report) (decide_eq_true ne) trivial trivial Run.refl

end FormLang.Stage2.HostedProof.Report
