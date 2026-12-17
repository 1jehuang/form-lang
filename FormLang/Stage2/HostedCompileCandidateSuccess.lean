import FormLang.Stage2.HostedCompileCandidateELF
import FormLang.Stage2.HostedCompileCandidateLayout

/-! Slot 23, lines 451 to 486. On the kind-1 path the only output
descriptor is for the complete ELF, including its 5120-word header.
Only the suffix is counted at 12014. No command is issued by `verify`
until *after* both ISA fields are committed. -/
namespace FormLang.Stage2.HostedCompile.Candidate
open ProofDriver SelfHost SelfHost.Stage1

private def descriptor (t : St) (w : Nat) : St :=
  store (store (store t 12014 (w-5120)) 72 3700000) 74 4

private def outputState (t : St) (w : Nat) : St :=
  store (setReg (descriptor t w) R.n (4*w)) 73 (4*w)

def selected (s : St) : St := outputState (elfState s (elfLen s)) (elfLen s)

def verifyState (t : St) : St := store (store t 12002 2100000) 12003 (t.mem 76)

private theorem describe (t : St) (kind : t.regs R.kind = 1) :
    Run elfDone t B.length (descriptor t (t.regs R.w)) [] := by
  have notISA : t.regs R.kind ≠ 2 := by omega
  have notSerial : t.regs R.kind ≠ 3 := by omega
  exact Run.slot (safe := ⟨trivial,trivial⟩)
    (Run.no (decide_eq_false notISA) trivial trivial
      (Run.no (decide_eq_false notSerial) trivial trivial
        (Run.slot (Run.slot (Run.jump (l := .length) Run.refl)))))

private theorem doubled (t : St) (w : Nat) :
    setReg (setReg t R.n (w+w)) R.n ((w+w)+(w+w)) = setReg t R.n (4*w) := by
  rw [show (w+w)+(w+w) = 4*w by omega]
  refine NamedScalar.State.ext ?_ rfl
  funext r
  by_cases hit : r = R.n <;> simp [setReg,HostPort.setReg,hit]

private theorem measure (t : St) (bound : t.regs R.w ≤ 246784) (width : t.mem 74 = 4) :
    Run B.length t B.size (setReg t R.n (4*t.regs R.w)) [] := by
  have a : t.regs R.w + t.regs R.w < 2^64 := by omega
  have b : (t.regs R.w + t.regs R.w) + (t.regs R.w + t.regs R.w) < 2^64 := by omega
  have rd : 74 < 33554432 := by decide
  rw [← doubled]
  exact Run.assign ⟨trivial,trivial,a⟩ (Run.assign ⟨trivial,trivial,b⟩
    (Run.yes (l := .size) (decide_eq_true width) ⟨trivial,rd⟩ trivial Run.refl))

private theorem output (t : St) (kind : t.regs R.kind = 1) (ext : t.regs R.ext ≠ 0)
    (bound : t.regs R.w ≤ 246784) : Run elfDone t B.verify (outputState t (t.regs R.w)) [] := by
  refine Run.silentThen (describe t kind) (Run.silentThen (measure _ bound rfl) ?_)
  exact Run.slot (Run.no (decide_eq_false ext) trivial trivial (Run.label Run.refl))

variable {s : St}

theorem toVerify (pre : Input s) (ok : Valid s) :
    Run B.final_image s B.verify (selected s) [] := by
  have tail := output (elfState s (elfLen s)) pre.kind pre.ext (by rw [elf_w]; exact ok.size.2)
  rw [elf_w] at tail
  exact Run.silentThen (copy pre ok) tail

/-- This suffix applies also to other predecessors of `verify`. -/
theorem verify (t : St) : Run B.verify t B.before_487 (verifyState t) [] := by
  have rd : 76 < 33554432 := by decide
  exact Run.slot (Run.slot (safe := ⟨trivial,rd⟩) Run.refl)

private theorem output_frame (t : St) (w a : Nat) (base : a ≠ 72) (bytes : a ≠ 73)
    (width : a ≠ 74) (ptr : a ≠ 12002) (len : a ≠ 12003) (plen : a ≠ 12014) :
    (verifyState (outputState t w)).mem a = t.mem a := by
  simp only [verifyState,outputState,descriptor,setReg,HostPort.setReg,store,HostPort.store,
    Isa.upd,base,bytes,width,ptr,len,plen,ite_false]

private theorem elf_mem (s : St) (k : Nat) : (elfState s k).mem = elfRAM s k := rfl

private theorem result_frame (s : St) (a : Nat) (base : a ≠ 72) (bytes : a ≠ 73)
    (width : a ≠ 74) (ptr : a ≠ 12002) (len : a ≠ 12003) (plen : a ≠ 12014) :
    (verifyState (selected s)).mem a = elfRAM s (elfLen s) a := by
  rw [selected,output_frame _ _ _ base bytes width ptr len plen,elf_mem]

private theorem output_fields (t : St) (w : Nat) :
    let u := verifyState (outputState t w)
    u.mem 72 = 3700000 ∧ u.mem 73 = 4*w ∧ u.mem 74 = 4 ∧ u.mem 12002 = 2100000 ∧
    u.mem 12003 = u.mem 76 ∧ u.mem 12014 = w-5120 ∧ u.regs R.n = 4*w := by
  simp [verifyState,outputState,descriptor,setReg,HostPort.setReg,store,HostPort.store,Isa.upd]

private theorem output_regs (t : St) (w : Nat) (r : Fin 23) (away : r ≠ R.n) :
    (verifyState (outputState t w)).regs r = t.regs r := by
  simp only [verifyState,outputState,descriptor,setReg,HostPort.setReg,store,HostPort.store,
    away,ite_false]

theorem elf_regs (s : St) (k : Nat) (r : Fin 23) (p : r ≠ R.p) (start : r ≠ R.start)
    (w : r ≠ R.w) : (elfState s k).regs r = s.regs r := by
  simp only [elfState,counter,headerState,isaAt,setReg,HostPort.setReg,serve,HostPort.serve,
    store,HostPort.store,p,start,w,ite_false]

private theorem result_data (pre : Input s) :
    At (verifyState (selected s)).mem 2100000 (image s) ∧
    At (verifyState (selected s)).mem 3700000 (elf s) := by
  have same : ∀ a, 12014 < a → (verifyState (selected s)).mem a = elfRAM s (elfLen s) a :=
    fun a high => result_frame s a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have candidate : At (elfRAM s (elfLen s)) 3700000 (elf s) := write_at
  exact ⟨At_frame (elf_isa pre _) (fun _ lo _ => same _ (by omega)),
    At_frame candidate (fun _ lo _ => same _ (by omega))⟩

private theorem result_layout (pre : Input s) : Layout s (verifyState (selected s)).mem := by
  obtain ⟨isa,elf⟩ := result_data pre
  obtain ⟨base,bytes,width,ptr,words,quoted,_⟩ := output_fields (elfState s (elfLen s)) (elfLen s)
  have saved : (verifyState (selected s)).mem 76 = (image s).length := by
    rw [result_frame s 76 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      elf_saved,image_length]
  refine ⟨isa,elf,base,?_,width,?_,saved,ptr,words.trans saved,?_,?_⟩
  · rw [elf_length]; exact bytes
  · rw [result_frame s 75 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      elf_status]
  · rw [payload_length]; exact quoted
  · intro a _ out ptr len plen ima file
    rw [result_frame s a (by omega) (by omega) (by omega) ptr len plen]
    exact elf_frame _ _ _ (by omega) (by omega) ima file

private theorem elf_pos (s : St) (k : Nat) :
    (elfState s k).regs R.p = k ∧ (elfState s k).regs R.start = 22020096 := ⟨rfl,rfl⟩

theorem copied (pre : Input s) (ok : Valid s) : Copied s (verifyState (selected s)) := by
  have regs : ∀ r, r ≠ R.n → (verifyState (selected s)).regs r = (elfState s (elfLen s)).regs r :=
    output_regs (elfState s (elfLen s)) (elfLen s)
  refine ⟨result_layout pre,ok,?_,?_,?_,?_,?_,?_⟩
  · rw [result_frame s 9999 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact elf_frame _ _ _ (by decide) (by decide) (.inl (by decide)) (.inl (by decide))
  · rw [regs _ (by decide),(elf_pos s _).2]
  · rw [regs _ (by decide),elf_w]
  · rw [regs _ (by decide),(elf_pos s _).1]
  · rw [elf_length]
    exact (output_fields (elfState s (elfLen s)) (elfLen s)).2.2.2.2.2.2
  · intro r p start w n
    exact (regs r n).trans (elf_regs s _ r p start w)

/-- No host service is called on the way to the request. No requirement
is imposed on a reply to it. -/
theorem success (pre : Input s) (ok : Valid s) :
    ∃ t, Run B.final_image s B.before_487 t [] ∧ Copied s t :=
  ⟨_,Run.silentThen (toVerify pre ok) (verify _),copied pre ok⟩

end FormLang.Stage2.HostedCompile.Candidate
