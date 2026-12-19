import FormLang.Machine.ObjectAudit
import FormLang.Machine.RegStart
import FormLang.Machine.RegBody
import FormLang.Machine.RegEnd
import FormLang.Machine.SpillStart
import FormLang.Machine.SpillBody
import FormLang.Machine.SpillEnd

namespace FormLang.Machine.Obj
open Isa Proc

variable {file : Bytes} {m : Mode} {c : Call} {l : Locations} {o : Result}
  {n pc b : Nat} {d : Int} {C : List Instr} {i : Instr} {s : State} {t : HW}

theorem valid_rows {k : Nat} (h : rowsOK file m l n k C = true) (e : C[pc]? = some i) :
    rowOK file m l n (k+pc) i = true := by
  induction C generalizing pc k with
  | nil => simp at e
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
    cases pc with
    | zero => simp at e; cases e; exact head
    | succ p => simpa only [Nat.succ_add, Nat.add_succ] using ih tail (by exact e : xs[p]? = some i)

theorem linear_correct (ok : m.Good) (r : Rel c m s t) (u : usedBy m i = true)
    (a : safe c m.words s i) :
    Rel c m (effect c.gp s i) (linear t (ops m i)) ∧ Flag s (linear t (ops m i)) i := by
  cases m with
  | regs h => exact RegBody.correct ok r u a
  | spill => exact SpillBody.correct r u a

theorem entry_correct (ok : m.Good) (c : Call) :
    Rel c m (inputs m c) (linear c.caller (lead m c.gp)) := by
  rw [lead_eq]
  cases m with
  | regs h => exact RegStart.correct c ok
  | spill => exact SpillStart.correct c

theorem exit_correct (ok : m.Good) (r : Rel c m s t) (a : legal m o = true) :
    Returned c m o s (linear t (epilogue m o)).ret := by
  cases m with
  | regs h => exact RegEnd.correct ok r a
  | spill => exact SpillEnd.correct r a

private theorem jump_eq {p : Nat} {q : Nat} {d : Int} (eq : (p : Int) + d = q) (t : HW) :
    branch p d t = some (q,t) := by simp [branch,eq]

private theorem goes {cond : Bool} (h : tailOK file l n pc b cond d = true) (t : HW) :
    0 ≤ (pc : Int) + d ∧ (pc : Int) + d ≤ n ∧
    step file b t = some (if cond && !t.zf then l (pc+1) else l ((pc:Int)+d).toNat,t) := by
  unfold tailOK at h
  obtain ⟨a,h⟩ := Bool.and_eq_true_iff.mp h
  have g : 0 ≤ (pc : Int) + d ∧ (pc : Int) + d ≤ n := by simpa [target] using a
  refine ⟨g.1,g.2,?_⟩
  split at h <;> try contradiction
  · rename_i off q e
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at h
    simp [step,e,h.1.1,jump_eq h.2]
  · rename_i off q e
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    cases z : t.zf
    · simp [step,e,h.1.1,z,h.1.2]
    · simp [step,e,h.1.1,z,jump_eq h.2]

theorem row_run (h : rowOK file m l n pc i = true) (lt : pc < n)
    (flag : Flag s (linear t (ops m i)) i) :
    0 ≤ next s pc i ∧ next s pc i ≤ n ∧
    run file (cost m i) (l pc) t = some (l (next s pc i).toNat,linear t (ops m i)) := by
  unfold rowOK at h
  obtain ⟨_,h⟩ := Bool.and_eq_true_iff.mp h
  split at h <;> try contradiction
  rename_i p e
  rw [cost,run_add,scanned e]
  cases i with
  | basic a =>
    have eq : p = l (pc+1) := eq_of_beq h
    simp [hasTail,next,eq,run] <;> omega
  | jmp d =>
    obtain ⟨lo,hi,z⟩ := goes (cond := false) (d := d) h (linear t (ops m (.jmp d)))
    exact ⟨lo,hi,by simp [next,hasTail,run,z]⟩
  | bz i d =>
    have fl : (linear t (ops m (.bz i d))).zf = (s.r i == 0) := flag
    obtain ⟨lo,hi,z⟩ := goes (cond := true) (d := d) h (linear t (ops m (.bz i d)))
    rw [fl] at z
    by_cases a : s.r i = 0
    · exact ⟨by simpa [next,a] using lo,by simpa [next,a] using hi,by simp [next,hasTail,run,a,z]⟩
    · refine ⟨by simp [next,a]; omega,by simp [next,a]; omega,?_⟩
      simp [next,hasTail,run,a,z]

/-- A path can re-enter a row any number of times. Its final argument is the
number of native retirements in the body, excluding entry and exit code. -/
inductive Path (C : List Instr) (m : Mode) (c : Call) : Nat → State → Nat → State → Nat → Prop where
  | refl {pc : Nat} {s : State} : Path C m c pc s pc s 0
  | step {pc : Nat} {s j z i n} : C[pc]? = some i → safe c m.words s i →
      Path C m c (next s pc i).toNat (effect c.gp s i) j z n →
      Path C m c pc s j z (cost m i + n)

/-- No assumption about control flow, absence of loops, or a final result.
Only object-data accesses must avoid the live stack frame and return word. -/
def Defined (C : List Instr) (m : Mode) (c : Call) (p : Nat) (s : State) : Prop :=
  ∀ {q u n i}, Path C m c p s q u n → C[q]? = some i → safe c m.words u i

structure Certificate (file : Bytes) (C : List Instr) (header : List Uop) (m : Mode) (o : Result)
    (l : Locations) : Prop where
  mode : m.Good
  result : legal m o = true
  entry : scan file 0 header = some (l 0)
  rows : ∀ {pc i}, C[pc]? = some i → rowOK file m l C.length pc i = true
  finish : ∃ p, scan file (l C.length) (epilogue m o) = some p ∧
    ObjectFetch.fetch file p = some (.ret,file.size)

theorem certificate {header} (h : validWith file C header m o l = true) :
    Certificate file C header m o l := by
  simp only [validWith,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨a,b⟩,d⟩,e⟩,g⟩ := h
  refine ⟨ObjectMap.good_sound a,b,d,fun f => by simpa using valid_rows e f,?_⟩
  unfold endOK at g
  split at g <;> try contradiction
  exact ⟨_,by assumption,of_decide_eq_true g⟩

namespace Certificate
variable {header : List Uop} (a : Certificate file C header m o l)
include a

theorem row (e : C[pc]? = some i) (sep : safe c m.words s i) (r : Rel c m s t) :
    (next s pc i).toNat ≤ C.length ∧
    ∃ u, run file (cost m i) (l pc) t = some (l (next s pc i).toNat,u) ∧
      Rel c m (effect c.gp s i) u := by
  have check := a.rows e
  have used := (Bool.and_eq_true_iff.mp check).1
  obtain ⟨rel,flag⟩ := linear_correct a.mode r used sep
  obtain ⟨_,hi,exec⟩ := row_run check (List.getElem?_eq_some_iff.mp e).choose flag
  exact ⟨by omega,_,exec,rel⟩

theorem body {q z} (h : Path C m c pc s q z n) (r : Rel c m s t) :
    ∃ u, run file n (l pc) t = some (l q,u) ∧ Rel c m z u := by
  induction h generalizing t with
  | refl => exact ⟨t,rfl,r⟩
  | step read sep _ ih =>
    obtain ⟨_,_,front,rel⟩ := a.row read sep r
    rw [run_add,front]
    exact ih rel

theorem forward {z} (init : linear c.caller header = linear c.caller (lead m c.gp))
    (p : Path C m c 0 (inputs m c) C.length z n) :
    ∃ r, Exit file 0 c.caller (header.length + n + (epilogue m o).length) r ∧
      Returned c m o z r := by
  obtain ⟨t,b,r⟩ := a.body p (entry_correct a.mode c)
  obtain ⟨q,e,ret⟩ := a.finish
  refine ⟨_, ⟨q,_,_,?_,ret,rfl⟩,exit_correct a.mode r a.result⟩
  rw [run_add,run_add,scanned a.entry,init]
  simpa only [Option.bind_some,b] using scanned e t

omit a in
private theorem stop {q u z k r} (h : ObjectFetch.fetch file q = some (.ret,z))
    (e : Exit file q u k r) : k = 0 ∧ u.ret = r := by
  obtain ⟨p,v,_,x,_,eq⟩ := e
  cases k with
  | zero => simp [run] at x; exact ⟨rfl,x.2.symm ▸ eq⟩
  | succ k => simp [run,step,h] at x

private theorem recover {r} (bound : pc ≤ C.length) (init : Rel c m s t)
    (D : Defined C m c pc s) (e : Exit file (l pc) t n r) :
    ∃ z k, Path C m c pc s C.length z k ∧ n = k + (epilogue m o).length ∧ Returned c m o z r := by
  induction n using Nat.strongRecOn generalizing pc s t with
  | ind n ih =>
    by_cases eq : pc = C.length
    · subst pc
      obtain ⟨_,finish,ret⟩ := a.finish
      obtain ⟨len,rest⟩ := consume (scanned finish t) e
      obtain ⟨rem,rfl⟩ := stop ret rest
      exact ⟨_,_,.refl,by omega,exit_correct a.mode init a.result⟩
    have lt : pc < C.length := by omega
    have read := List.getElem?_eq_getElem lt
    have sep := D .refl read
    obtain ⟨hi,u,front,rel⟩ := a.row read sep init
    obtain ⟨len,rest⟩ := consume front e
    have pos := cost_pos m C[pc]
    obtain ⟨z,k,p,sz,out⟩ := ih _ (by omega) hi rel (fun path => D (.step read sep path)) rest
    exact ⟨z,_,.step read sep p,by omega,out⟩

theorem backward {r} (init : linear c.caller header = linear c.caller (lead m c.gp))
    (D : Defined C m c 0 (inputs m c)) (e : Exit file 0 c.caller n r) :
    ∃ z k, Path C m c 0 (inputs m c) C.length z k ∧
      n = header.length + k + (epilogue m o).length ∧ Returned c m o z r := by
  obtain ⟨len,rest⟩ := consume (scanned a.entry c.caller) e
  rw [init] at rest
  obtain ⟨z,k,p,sz,out⟩ := a.recover (Nat.zero_le _) (entry_correct a.mode c) D rest
  exact ⟨z,k,p,by omega,out⟩

end Certificate

/-- End-to-end statement for *any* accepted relocatable and any initial
caller. The ELF is canonical; the instructions are fetched from its actual
text, not from the expected expansion. n excludes the RET itself; the last
step of Exit consumes RET and reads the dynamic caller address from memory.
No well-foundedness or termination hypothesis is made. -/
theorem sysv {obj : ByteArray} {sym : String}
    (ok : accept obj sym C c.gp o = true) :
    let m := ObjectMap.assign C o.regs
    ∃ file : Bytes, obj = Backend.X64.elfObj sym ⟨file⟩ ∧
      file = obj.data.extract 64 (64+file.size) ∧
      (∀ {z k}, Path C m c 0 (inputs m c) C.length z k →
        ∃ r, Exit file 0 c.caller ((lead m c.gp).length + k + (epilogue m o).length) r ∧
          Returned c m o z r) ∧
      (Defined C m c 0 (inputs m c) → ∀ {r n}, Exit file 0 c.caller n r →
        ∃ z k, Path C m c 0 (inputs m c) C.length z k ∧
          n = (lead m c.gp).length + k + (epilogue m o).length ∧ Returned c m o z r) := by
  obtain ⟨file,l,read,v⟩ := accepted ok
  have cert := certificate (header := lead _ c.gp) v
  exact ⟨file,ObjectElf.exact_file read,(ObjectElf.actual_bytes read).2.2,
    fun path => cert.forward rfl path,fun defd {_ _} done => cert.backward rfl defd done⟩

end FormLang.Machine.Obj
