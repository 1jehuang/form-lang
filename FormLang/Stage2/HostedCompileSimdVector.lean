import FormLang.Stage2.HostedCompileSimdFrame
import FormLang.Stage2.SimdGuestStage

/-!
# The actual slot 23 copies implement the counted SIMD protocol

The single upper window supplies all three streams. The counted plan
already resides in the lower window, including on a dirty host. The reply
window in `installed_overlay` is explicit: it is for the service proof to
relate it to the compiler window.
-/
namespace FormLang.Stage2.HostedCompile.Simd
open SelfHost SelfHost.Stage1 ProofDriver NativeBootstrap
open HostedProof (Guest)

variable {s : St} {m g : RAM} {ws : List Nat}

private theorem guest_read (guest : Guest m g) (a n : Nat) (room : a+n ≤ 16777216) :
    read m (16777216 + a) n = read g a n := by
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  rw [Nat.add_assoc,guest _ (by omega)]

private theorem diff {x y d e : Nat} (same : x = y) (base : d = e) : x - d = y - e := by
  rw [same,base]

theorem width_eq (guest : Guest s.mem g) : width s = g LENW - OUT := by
  have eq : s.mem 18874367 = g LENW := guest LENW (by decide)
  exact diff eq (show 2097152 = OUT by decide)

theorem limit_eq (guest : Guest s.mem g) : limit s = g 5242879 - 5248000 := by
  have eq : s.mem 22020095 = g 5242879 := guest 5242879 (by decide)
  exact congrArg (· - 5248000) eq

theorem width_isa (guest : Guest s.mem g) : width s = (isaSnapshot g).length := by
  rw [isaSnapshot,List.length_map,List.length_range,width_eq guest]

theorem limit_raw (guest : Guest s.mem g) : limit s = (ProofVector.raw g).length :=
  (limit_eq guest).trans (ProofVector.raw_length g).symm

theorem form_of_guest (guest : Guest s.mem g) (form : NativePublication.formOK g (s.regs R.n)) :
    FormOK s ∧ 4 ∣ width s := by
  have eq : s.mem 18874367 = g LENW := guest LENW (by decide)
  obtain ⟨floor,bound,aligned⟩ := form
  refine ⟨⟨by rw [eq]; exact floor,by rw [width_eq guest]; omega⟩,?_⟩
  rw [width_eq guest]
  exact Nat.dvd_of_mod_eq_zero aligned

theorem ready_of_staged {n : Nat} {input : Artifact.Bytes} {rs : List (List Nat)} {code : List Nat}
    (guest : Guest s.mem g) (count : s.mem 8500000 = ws.length) (size : s.regs R.n = n)
    (posted : ProofVector.Staged ws g n input rs code) : Ready s := by
  subst n
  have elf : s.mem 22020095 = g 5242879 := guest 5242879 (by decide)
  refine ⟨(form_of_guest guest posted.guard.1).1,?_,?_,?_,?_,?_⟩
  · rw [count]; exact Nat.ne_of_gt posted.plan.1
  · rw [width_isa guest]; exact posted.width.1
  · rw [width_isa guest]; exact posted.width.2
  · rw [elf]; exact posted.guard.2.1
  · rw [elf]; exact posted.guard.2.2

theorem rows_eq (guest : Guest s.mem g) (bound : width s ≤ 524288) : rows s = isaSnapshot g := by
  have eq : read s.mem 18874368 (width s) = read g OUT (width s) :=
    guest_read guest OUT _ (by rw [show OUT = 2097152 by decide]; omega)
  rw [rows,eq,width_eq guest]
  rfl

theorem payload_eq (guest : Guest s.mem g) (bound : limit s ≤ 241664) :
    payload s = ProofVector.raw g := by
  have eq : read s.mem 22025216 (limit s) = read g NativePass.payload (limit s) :=
    guest_read guest NativePass.payload _ (by rw [show NativePass.payload = 5248000 by decide]; omega)
  have actual : At g NativePass.payload (ProofVector.raw g) :=
    fun _ hi => (ProofVector.raw_at hi).symm
  rw [payload,eq,limit_raw guest,read_eq actual]

theorem table_eq (guest : Guest s.mem g) (bound : width s ≤ 524288) : table s = ProofVector.table g := by
  have eq : read s.mem 20971520 (entries s) = read g NativePass.table (entries s) :=
    guest_read guest NativePass.table _ (by rw [show NativePass.table = 4194304 by decide]; unfold entries; omega)
  rw [table,eq,entries,width_eq guest]
  rfl

theorem plan_at (source : plan s = ws) : At s.mem 8500003 ws := by
  rw [← source]
  exact read_at

theorem packet_of_plan (guest : Guest s.mem g) (source : plan s = ws)
    (w : width s ≤ 524288) (size : limit s ≤ 241664) : packetWords s = ProofVector.packet ws g := by
  have count : s.mem 8500000 = ws.length := by rw [← source,plan,read_length]
  rw [packetWords,source,count,rows_eq guest w,payload_eq guest size,table_eq guest w,
    width_isa guest,limit_raw guest]
  rfl

theorem packet_eq (h : Ready s) (guest : Guest s.mem g) (count : s.mem 8500000 = ws.length)
    (data : At s.mem 8500003 ws) : packetWords s = ProofVector.packet ws g :=
  packet_of_plan guest (by rw [plan,count,read_eq data]) (Nat.le_trans h.small (by decide)) h.size.2

theorem request_packet (h : Ready s) (guest : Guest s.mem g) (count : s.mem 8500000 = ws.length)
    (data : At s.mem 8500003 ws) : At (request s) 8500000 (ProofVector.packet ws g) := by
  rw [← packet_eq h guest count data]
  exact request_words s

private theorem packet_end (s : St) : 8500000 + (packetWords s).length = tableAddr s + entries s := by
  simp only [packetWords,List.length_cons,List.length_append,plan,rows,payload,table,read_length,
    tableAddr,payloadAddr,rowsAddr]
  omega

/-- Whole-RAM equality, not just a prefix or room argument. The only
non-packet changes are the diagnostic and actual command store. -/
theorem request_stage_of_eq (packet : packetWords s = ProofVector.packet ws g) :
    request s = SimdGuest.stage (Isa.upd (Isa.upd s.mem 75 99) 9999 37) ws g := by
  rw [SimdGuest.stage,← packet]
  funext a
  by_cases inside : 8500000 ≤ a ∧ a < 8500000 + (packetWords s).length
  · have lt : a - 8500000 < (packetWords s).length := by omega
    have eq := (request_words s _ lt).trans
      (write_at (m := Isa.upd (Isa.upd s.mem 75 99) 9999 37) (addr := 8500000) _ lt).symm
    rw [Nat.add_sub_of_le inside.1] at eq
    exact eq
  rw [write_out (by omega)]
  by_cases port : a = 9999
  · subst a; exact request_port s
  by_cases status : a = 75
  · subst a; exact request_status s
  have := packet_end s
  have lo : 8500003 ≤ rowsAddr s := by unfold rowsAddr; omega
  have hi : rowsAddr s ≤ tableAddr s := by unfold tableAddr payloadAddr; omega
  rw [Isa.upd,ite_eq_right port,Isa.upd,ite_eq_right status]
  exact request_frame s a status port (by omega) (by omega) (by omega)

theorem request_stage (h : Ready s) (guest : Guest s.mem g) (source : plan s = ws) :
    request s = SimdGuest.stage (Isa.upd (Isa.upd s.mem 75 99) 9999 37) ws g :=
  request_stage_of_eq (packet_of_plan guest source (Nat.le_trans h.small (by decide)) h.size.2)

theorem scalar_guest (guest : Guest s.mem g) : Guest (scalar s).mem g := guest.low (by decide) 36

private theorem write_overlay (g : RAM) (xs : List Nat) :
    write g NativePass.payload xs = ProofVector.overlay g xs := by
  funext i
  by_cases inside : NativePass.payload ≤ i ∧ i < NativePass.payload + xs.length
  · have lt : i - NativePass.payload < xs.length := by omega
    have eq := (write_at (m := g) (addr := NativePass.payload) _ lt).trans
      (ProofVector.inside (m := g) lt).symm
    rw [Nat.add_sub_of_le inside.1] at eq
    exact eq
  rw [write_out (by omega),ProofVector.outside (by omega)]

theorem installed_overlay (s : St) (after : Guest m g) :
    Guest (installed s m).mem (ProofVector.overlay g (patch s m)) := by
  rw [installed_mem,← write_overlay]
  exact after.write NativePass.payload _

theorem Passed.readPayload (ok : Passed s m) : patch s m = SimdGuest.readPayload m := by
  rw [patch,SimdGuest.readPayload,ok.total,Nat.add_sub_cancel_left]

theorem Passed.overlay (ok : Passed s m) (after : Guest m g) :
    Guest (installed s m).mem (ProofVector.overlay g (SimdGuest.readPayload m)) := by
  rw [← ok.readPayload]
  exact installed_overlay s after

theorem guest_elf (guest : Guest s.mem g) (elf : NativePublication.elfOK g) :
    Candidate.elf s = NativePublication.words g := by
  have cursor : s.mem 22020095 = g (NativeElf.base-1) := guest (NativeElf.base-1) (by decide)
  have len : Candidate.elfLen s = NativePublication.count g :=
    diff cursor (show 5242880 = NativeElf.base by decide)
  have room : NativeElf.base + NativePublication.count g ≤ 16777216 := by
    have bound : g 5242879 ≤ 5489664 := elf.2
    change 5242880 + (g 5242879 - 5242880) ≤ 16777216
    omega
  rw [Candidate.elf,len]
  exact guest_read guest NativeElf.base _ room

/-- The candidate loop sees the full ELF (including the original prefix),
not merely the installed suffix. No validity test is dropped on transfer. -/
theorem valid_iff (guest : Guest s.mem g) :
    Candidate.Valid s ↔ NativePublication.elfOK g ∧ NativePublication.narrowOK g := by
  have cursor : s.mem 22020095 = g 5242879 := guest 5242879 (by decide)
  have guards : (5248000 < s.mem 22020095 ∧ s.mem 22020095 ≤ 5489664) ↔
      NativePublication.elfOK g := by rw [cursor]; rfl
  constructor
  · intro ok
    have elf := guards.mp ⟨ok.1,ok.2.1⟩
    refine ⟨elf,fun w hit => ?_⟩
    rw [← guest_elf guest elf] at hit
    exact Nat.lt_succ_of_le (ok.words w hit)
  · rintro ⟨elf,narrow⟩
    obtain ⟨lo,hi⟩ := guards.mpr elf
    refine ⟨lo,hi,?_⟩
    intro i lt
    have atElf : At s.mem 22020096 (Candidate.elf s) := read_at
    have within : i < (Candidate.elf s).length := by rwa [Candidate.elf_length]
    rw [atElf i within]
    have mem : (Candidate.elf s)[i] ∈ NativePublication.words g := by
      rw [← guest_elf guest elf]
      exact List.getElem_mem within
    exact Nat.le_of_lt_succ (narrow _ mem)

theorem candidate_guest {n : Nat} {file : Artifact.Bytes} (guest : Guest s.mem g)
    (hit : HostFile.candidate g n = some file) :
    Candidate.Valid s ∧ Candidate.elf s = NativePublication.words g ∧
      Candidate.payload s = ProofVector.raw g ∧ Backend.Rv64.words32 (Candidate.elf s) = file := by
  obtain ⟨_,elf,narrow,out⟩ := HostFile.candidate_exact.mp hit
  have ok := (valid_iff guest).mpr ⟨elf,narrow⟩
  have eq := guest_elf guest elf
  refine ⟨ok,eq,?_,?_⟩
  · rw [← ok.suffix,eq]; rfl
  · rw [eq]; exact out

end FormLang.Stage2.HostedCompile.Simd
