import FormLang.Stage2.HostedCompileSimdRun
import FormLang.Stage2.HostedCompileCandidateSpec

/-!
# Slot 23: word and register frames at the SIMD boundary

`request_frame` compares the event's input to the compiler result.
`installed_frame` compares the final state to the service's actual reply,
not to an assumed unchanged compiler image. Crossing this boundary needs
a proof about the service for exactly the cells being transported.
-/
namespace FormLang.Stage2.HostedCompile.Simd
open SelfHost SelfHost.Stage1 ProofDriver
open HostedProof (Guest)
open Assemble (counter)

variable {s : St} {m g : RAM}

theorem scalar_frame (s : St) (a : Nat) (off : a ≠ 75) : (scalar s).mem a = s.mem a :=
  ite_eq_right off

theorem scalar_regs (s : St) (r : Fin 23) (off : r ≠ R.w) : (scalar s).regs r = s.regs r := by
  simp [scalar,withCursor,setReg,store,HostPort.setReg,HostPort.store,off]

theorem stopped_frame (s : St) (a : Nat) (off : a ≠ 75) (count : a ≠ 8500001) :
    (stopped s).mem a = s.mem a := by
  unfold stopped
  repeat' split
  all_goals simp [withEnd,testing,scalar,withCursor,setReg,store,HostPort.setReg,
    HostPort.store,off,count]

theorem stopped_status (s : St) : (stopped s).mem 75 =
    if s.mem 18874367 < 2097152 ∨ width s > 4 * s.regs R.n then 36 else 99 := by
  unfold stopped
  repeat' split
  all_goals first | rfl | omega

/-- The actual three counts, untouched plan, and the three freshly copied spans. -/
def packetWords (s : St) := s.mem 8500000 :: width s :: limit s ::
  (plan s ++ (rows s ++ (payload s ++ table s)))

private theorem tableRAM_before (s : St) (a : Nat) (lt : a < rowsAddr s) :
    tableRAM s a = (header s).mem a := by
  have t : tableAddr s = payloadAddr s + limit s := rfl
  have p : payloadAddr s = rowsAddr s + width s := rfl
  rw [tableRAM,write_out (.inl (by omega)),payloadRAM,write_out (.inl (by omega)),
    rowRAM,write_out (.inl lt)]

@[simp] theorem request_status (s : St) : request s 75 = 99 := by
  rw [request,Isa.upd,ite_eq_right (by decide),tableRAM_before s _ (by unfold rowsAddr; omega)]
  rfl

private theorem counts (s : St) :
    (header s).mem 8500001 = width s ∧ (header s).mem 8500002 = limit s := by
  change Isa.upd (Isa.upd (testing s).mem 8500001 (width s)) 8500002 (limit s) 8500001 = _ ∧
    Isa.upd (Isa.upd (testing s).mem 8500001 (width s)) 8500002 (limit s) 8500002 = _
  simp [Isa.upd]

theorem request_words (s : St) : At (request s) 8500000 (packetWords s) := by
  have t : tableAddr s = payloadAddr s + limit s := rfl
  have p : payloadAddr s = rowsAddr s + width s := rfl
  have r : rowsAddr s = 8500003 + s.mem 8500000 := rfl
  apply At_upd_out _ (.inl (by decide))
  rw [packetWords,At_cons,At_cons,At_cons,At_append,At_append,At_append]
  rw [tableRAM_before _ _ (by omega),tableRAM_before _ (8500000+1) (by omega),
    tableRAM_before _ (8500000+1+1) (by omega)]
  have lplan : (plan s).length = s.mem 8500000 := read_length
  have lrows : (rows s).length = width s := read_length
  have lbody : (payload s).length = limit s := read_length
  rw [lplan,lrows,lbody]
  refine ⟨rfl,(counts s).1,(counts s).2,?_,?_,?_,write_at⟩
  · refine At_frame (m := s.mem) (xs := plan s) read_at ?_
    intro a lo hi
    rw [lplan] at hi
    rw [tableRAM_before s a (by omega),header_frame s a (by omega) (by omega) (by omega)]
  · apply write_preserves _ (.inl (by rw [lrows]; omega))
    exact write_preserves write_at (.inl (by rw [lrows]; omega))
  · exact write_preserves write_at (.inl (by rw [lbody]; omega))

theorem request_low (s : St) (a : Nat) (lo : 9999 < a) (hi : a < 8500001) : request s a = s.mem a :=
  request_frame s a (by omega) (by omega) (by omega) (by omega) (.inl (by unfold rowsAddr; omega))

theorem request_guest (pre : Input s) (h : Ready s) (guest : Guest s.mem g) : Guest (request s) g := by
  intro a lt
  have room := h.room pre
  rw [request_frame s _ (by omega) (by omega) (by omega) (by omega) (.inr (by omega)),guest a lt]

theorem returned_regs (s : St) (m : RAM) (r : Fin 23) (w : r ≠ R.w) (start : r ≠ R.start)
    (limit : r ≠ R.limit) (dst : r ≠ R.dst) (p : r ≠ R.p) (q : r ≠ R.q) :
    (returned s m).regs r = s.regs r := by
  simp [returned,staged,tableCounter,tableBase,payloadBase,counter,header,withEnd,testing,
    scalar,withCursor,setReg,store,serve,HostPort.setReg,HostPort.store,HostPort.serve,
    w,start,limit,dst,p,q]

theorem installed_regs (s : St) (m : RAM) (r : Fin 23) (w : r ≠ R.w) (start : r ≠ R.start)
    (limit : r ≠ R.limit) (dst : r ≠ R.dst) (p : r ≠ R.p) (q : r ≠ R.q) (image : r ≠ R.image) :
    (installed s m).regs r = s.regs r := by
  simp [installed,withSplit,counter,setReg,serve,HostPort.setReg,HostPort.serve,w,p,image,
    returned_regs s m r w start limit dst p q]

theorem installed_mem (s : St) (m : RAM) :
    (installed s m).mem = write m 22025216 (patch s m) := by
  simp only [installed,counter,setReg,serve,HostPort.setReg,HostPort.serve]

theorem installed_frame (s : St) (m : RAM) (a : Nat)
    (out : a < 22025216 ∨ 22025216 + limit s ≤ a) : (installed s m).mem a = m a := by
  rw [installed_mem]
  exact write_out (by rwa [patch,read_length])

theorem installed_low (s : St) (m : RAM) (a : Nat) (lo : a < 16777216) :
    (installed s m).mem a = m a := installed_frame s m a (.inl (by omega))

theorem installed_port (s : St) (m : RAM) : (installed s m).mem 9999 = m 9999 :=
  installed_low s m _ (by decide)

theorem installed_at (s : St) (m : RAM) : At (installed s m).mem 22025216 (patch s m) := by
  rw [installed_mem]
  exact write_at

theorem installed_rows (h : Ready s) (ok : Passed s m) : At (installed s m).mem 9000000 (compact m) := by
  have bound := Nat.le_trans ok.bound h.small
  rw [installed_mem,compact]
  exact write_preserves read_at (.inl (by rw [read_length]; omega))

theorem scalar_input (pre : Input s) (ok : FormOK s) (ext : s.regs R.ext ≠ 0)
    (aligned : 4 ∣ width s) : Candidate.Input (scalar s) := by
  have := pre.bound
  have := ok.bound
  exact ⟨pre.kind,ext,.inl pre.image,by rw [scalar_width]; omega,by rw [scalar_width]; exact aligned⟩

theorem installed_input (pre : Input s) (h : Ready s) (ok : Passed s m) (ext : s.regs R.ext ≠ 0)
    (aligned : 4 ∣ m 524285) : Candidate.Input (installed s m) :=
  ⟨pre.kind,ext,.inr rfl,Nat.le_trans (Nat.le_trans ok.bound h.small) (by decide),aligned⟩

theorem scalar_image (pre : Input s) : Candidate.image (scalar s) = rows s := by
  rw [Candidate.image,scalar_width,scalar_regs _ R.image (by decide),pre.image]
  have data : At (scalar s).mem 18874368 (rows s) :=
    At_frame read_at fun a lo _ => scalar_frame s a (by omega)
  simpa only [rows,read_length] using read_eq data

private theorem payloadLen {t : St} (eq : t.mem 22020095 = s.mem 22020095) :
    Candidate.elfLen t - 5120 = limit s := by
  unfold Candidate.elfLen limit
  rw [eq,Nat.sub_sub,show 5242880 + 5120 = 5248000 by decide]

theorem scalar_payload (s : St) : Candidate.payload (scalar s) = payload s := by
  rw [Candidate.payload,payloadLen (scalar_frame s _ (by decide))]
  have data : At (scalar s).mem 22025216 (payload s) :=
    At_frame read_at fun a lo _ => scalar_frame s a (by omega)
  simpa only [payload,read_length] using read_eq data

theorem installed_image (h : Ready s) (ok : Passed s m) : Candidate.image (installed s m) = compact m := by
  have eq := read_eq (installed_rows h ok)
  rw [compact,read_length] at eq
  exact eq

theorem installed_payload (same : m 22020095 = s.mem 22020095) :
    Candidate.payload (installed s m) = patch s m := by
  have cursor := (installed_frame s m 22020095 (.inl (by decide))).trans same
  rw [Candidate.payload,payloadLen cursor]
  simpa only [patch,read_length] using read_eq (installed_at s m)

end FormLang.Stage2.HostedCompile.Simd
