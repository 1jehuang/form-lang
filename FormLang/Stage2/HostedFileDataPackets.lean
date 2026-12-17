import FormLang.Stage2.HostedFileDataSteps

/-!
# Slot 20: the issued write, chmod, sync and pread packets

Instantiate the arbitrary replies of `HostedFileDataSteps` with the actual
buffer and return-slot updates. The readback decision mentions the bytes
in the original output window and the absolute words of the `pread` reply.
The intervening operations may clobber the ABI slots, but not those source
words or the saved descriptor identity.
-/
namespace FormLang.Stage2.HostedFile.Data.Stage
open HostPort

/-- Only the last packet may read back. Even then its *input* still sees
the original readback window, irrespective of the reply or return code. -/
structure Part (p : Cursor) (s : St) (q : Cursor) (t : St)
    (es : List Event) (ops : List Action) (reads : Bool := false) : Prop where
  run : Run p s q t es
  records : Records es ops
  regs : ∀ i, i ≠ R.p → i ≠ R.q → t.regs i = s.regs i
  keeps : ∀ {i}, (i < 9980 ∨ 9999 < i) → (i < 54000 ∨ 54017 < i) →
    i ≠ 55000 → (reads = true → i < 12000000 ∨ 14000000 ≤ i) → Keeps s t es i
  readback : ∀ i, ∀ e ∈ es, e.before (12000000+i) = s.mem (12000000+i)

variable {p q v : Cursor} {s t u : St} {es fs : List Event} {ops more : List Action} {reads : Bool}

theorem Part.buffer (h : Part p s q t es ops) (i : Nat) : Keeps s t es (12000000+i) :=
  h.keeps (by omega) (by omega) (by omega) (by simp)

theorem Part.trans (h : Part p s q t es ops) (k : Part q t v u fs more reads) :
    Part p s v u (es ++ fs) (ops ++ more) reads := by
  refine ⟨h.run.trans k.run, h.records.append k.records,
    fun i a b => (k.regs i a b).trans (h.regs i a b),
    fun a b c d => (h.keeps a b c (by simp)).trans (k.keeps a b c d), ?_⟩
  intro i e he
  rcases List.mem_append.mp he with before | after
  · exact h.readback i e before
  · exact (k.readback i e after).trans (h.buffer i).frame

theorem Part.silent (h : Part p s q t es ops) (path : Run q t v u []) (mem : u.mem = t.mem)
    (regs : ∀ i, i ≠ R.q → u.regs i = t.regs i) : Part p s v u es ops := by
  refine ⟨h.run.thenSilent path, h.records, fun i a b => (regs i b).trans (h.regs i a b), ?_,
    h.readback⟩
  intro i a b c d
  have prior := h.keeps a b c d
  exact ⟨(congrFun mem i).trans prior.frame, prior.before⟩

private theorem sys_off {a : St} {i : Nat} (r : Reply)
    (op : a.mem 9980 = 1 ∨ a.mem 9980 = 91 ∨ a.mem 9980 = 74 ∨ a.mem 9980 = 17)
    (slots : i < 9980 ∨ 9999 < i) (away : a.mem 9980 = 17 → i < 12000000 ∨ 14000000 ≤ i) :
    (sys a r).after i = (sys a r).before i := by
  change (if i = 9987 then r.rc else kernel (sys a r).before r i) = _
  rw [ite_eq_right (by omega),kernel,show (sys a r).before 9980 = a.mem 9980 from rfl,
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
  split
  · rw [ite_eq_right (by omega)]
  · rfl

private theorem packet {a : St} {r : Reply} {act : Action}
    (path : Run p s q t [sys a r]) (record : Recorded (sys a r) act)
    (unchanged : ∀ i, i ≠ R.p → t.regs i = s.regs i) (mem : t.mem = (sys a r).after)
    (op : a.mem 9980 = 1 ∨ a.mem 9980 = 91 ∨ a.mem 9980 = 74 ∨ a.mem 9980 = 17)
    (args : ∀ {i}, (i < 9980 ∨ 9999 < i) → a.mem i = s.mem i) :
    Part p s q t [sys a r] [act] (decide (a.mem 9980 = 17)) := by
  have before {i : Nat} (slots : i < 9980 ∨ 9999 < i) : (sys a r).before i = s.mem i :=
    (ite_eq_right (by omega : i ≠ 9999)).trans (args slots)
  refine ⟨path, .single record, fun i hi _ => unchanged i hi, ?_, ?_⟩
  · intro i slots _ _ away
    rw [decide_eq_true_eq] at away
    refine ⟨(congrFun mem i).trans ((sys_off r op slots away).trans (before slots)), fun e he => ?_⟩
    rw [List.mem_singleton.mp he]; exact before slots
  · intro i e he
    rw [List.mem_singleton.mp he]; exact before (by omega)

private def answer (a : St) (r : Reply) := serve a (sys a r).after

private theorem write_part (s : St) (r : Reply) :
    Part B.write s (if r.rc = s.regs R.size then B.set_mode else B.abort_stage)
      (answer (writeArgs s) r) [sys (writeArgs s) r] [.io .write (s.regs R.fd) (s.regs R.size) r] := by
  refine packet (write_run s (sys (writeArgs s) r).after) (.io _ _ _ _ _ rfl)
    (fun _ _ => rfl) rfl (.inl rfl) ?_
  intro i slots
  have off : ∀ j, 9980 ≤ j → j ≤ 9984 → i ≠ j := by omega
  simp [writeArgs, store, Isa.upd, off]

private theorem mode_slot (s : St) (v : Nat) :
    let a := store (store (store s 9980 91) 9981 (s.regs R.fd)) 9982 v
    call a.mem = ⟨91, s.regs R.fd, v, a.mem 9983, a.mem 9984, a.mem 9985, a.mem 9986⟩ := rfl

private theorem chmod_call (s : St) :
    call (chmodArgs s).mem = LinuxMetadata.call (chmodArgs s).mem
      (.chmod (s.regs R.fd) (writeMode (s.regs R.mode))) := by
  rw [LinuxMetadata.call]
  exact mode_slot s ((writeMode (s.regs R.mode)).expected - 32768)

private theorem chmod_part (s : St) (r : Reply) :
    Part B.set_mode s (if r.rc = 0 then B.sync else B.abort_stage)
      (answer (chmodArgs s) r) [sys (chmodArgs s) r]
      [.meta (.chmod (s.regs R.fd) (writeMode (s.regs R.mode))) r] := by
  refine packet (chmod_run s (sys (chmodArgs s) r).after) (.meta _ _ _ (chmod_call s))
    (fun _ _ => rfl) rfl (.inr (.inl rfl)) ?_
  intro i slots
  have off : ∀ j, 9980 ≤ j → j ≤ 9984 → i ≠ j := by omega
  simp [chmodArgs, store, Isa.upd, off]

private theorem sync_part (s : St) (r : Reply) :
    Part B.sync s (if r.rc = 0 then B.synced else B.abort_stage)
      (answer (syncArgs s) r) [sys (syncArgs s) r] [.meta (.sync (s.regs R.fd)) r] := by
  refine packet (sync_run s (sys (syncArgs s) r).after) (.meta _ _ _ rfl)
    (fun _ _ => rfl) rfl (.inr (.inr (.inl rfl))) ?_
  intro i slots
  have off : ∀ j, 9980 ≤ j → j ≤ 9984 → i ≠ j := by omega
  simp [syncArgs, store, Isa.upd, off]

def early (s : St) (o : DataReplies) : List Action :=
  .io .write (s.regs R.fd) (s.regs R.size) o.write :: if o.write.rc = s.regs R.size then
    .meta (.chmod (s.regs R.fd) (writeMode (s.regs R.mode))) o.chmod :: if o.chmod.rc = 0 then
      [.meta (.sync (s.regs R.fd)) o.sync]
    else []
  else []

/-- A failed write suppresses the mode change, and a failed mode change
suppresses `fsync`. No operation here consumes the descriptor. -/
theorem write_phase (s : St) (o : DataReplies) :
    ∃ t es, Part B.write s (if wrote s o then B.synced else B.abort_stage) t es (early s o) := by
  have w := write_part s o.write
  simp only [wrote,decide_eq_true_eq,early]
  by_cases wroteAll : o.write.rc = s.regs R.size
  case neg =>
    simp only [wroteAll,false_and,ite_false] at w ⊢
    exact ⟨_,_,w⟩
  simp only [wroteAll,true_and,ite_true] at w ⊢
  have c := chmod_part (answer (writeArgs s) o.write) o.chmod
  by_cases mode : o.chmod.rc = 0
  case neg =>
    simp only [mode,false_and,ite_false] at c ⊢
    exact ⟨_,_,w.trans c⟩
  simp only [mode,true_and,ite_true] at c ⊢
  exact ⟨_,_,(w.trans c).trans (sync_part _ o.sync)⟩

private theorem pread_off (s : St) {i : Nat} (slots : i < 9980 ∨ 9999 < i) :
    (preadArgs s).mem i = s.mem i := by
  have off : ∀ j, 9980 ≤ j → j ≤ 9984 → i ≠ j := by omega
  simp [preadArgs, store, Isa.upd, off]

private theorem pread_word (s : St) (r : Reply) {i : Nat} (hi : i < 2000000) :
    (sys (preadArgs s) r).after (10000000+i) = s.mem (10000000+i) ∧
    (sys (preadArgs s) r).after (12000000+i) = r.words (12000000+i) := by
  constructor
  · rw [sys_off r (.inr (.inr (.inr rfl))) (by omega) (by omega)]
    exact (ite_eq_right (by omega : 10000000+i ≠ 9999)).trans (pread_off s (by omega))
  · let a := sys (preadArgs s) r
    change (if 12000000+i = 9987 then r.rc else kernel a.before r (12000000+i)) = _
    rw [ite_eq_right (by omega), kernel, show a.before 9980 = 17 from rfl,
      ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide),
      ite_eq_left rfl,ite_eq_left (by omega)]

private theorem agree_reply (s : St) (o : DataReplies) (room : s.regs R.last < 2000000) :
    agree (answer (preadArgs s) o.pread) = same s o := by
  apply Bool.eq_iff_iff.mpr
  rw [agree_iff, same_iff]
  change (∀ i < s.regs R.last+1, (sys (preadArgs s) o.pread).after (10000000+i) =
    (sys (preadArgs s) o.pread).after (12000000+i)) ↔ _
  simp only [Nat.lt_succ_iff]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  obtain ⟨src,dst⟩ := pread_word s o.pread (Nat.lt_of_le_of_lt hi room)
  rw [src,dst]

/-- Observe *all* compared reply words, including padding, without assuming
an exact read count, cleanliness, or agreement of any individual byte. -/
theorem pread_phase (s : St) (o : DataReplies) (room : s.regs R.last < 2000000) :
    ∃ t, Part B.pread s (if o.pread.rc = s.regs R.size ∧ same s o then B.close_stage else B.abort_stage)
      t [sys (preadArgs s) o.pread] [.io .pread (s.regs R.fd) (s.regs R.size) o.pread] true := by
  obtain ⟨t,path,mem,regs⟩ := pread_run s (sys (preadArgs s) o.pread).after room
  have agrees := agree_reply s o room
  unfold answer at agrees
  rw [sys_rc,agrees] at path
  exact ⟨t,packet path (.io _ _ _ _ _ rfl) regs mem (.inr (.inr (.inr rfl))) (pread_off s)⟩

end FormLang.Stage2.HostedFile.Data.Stage
