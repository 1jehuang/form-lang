import FormLang.Stage2.NativePayloadReject

/-! Non-vacuity checks at the two size boundaries. Compute just one lowering
chunk. Induction handles the repeated records, including the final ECALL. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa SelfHost SelfHost.Stage1 Backend.Rv64 SafeLink

-- Enter the writer directly, without the outer guard clearing the stale cell.
private theorem stale_writer (alloc : Nat) :
    let s : MSt := ⟨fun _ => 2^64 - 1, fun _ => 99⟩
    ∃ t, Run (Sys.gen NativeElf.package alloc) s t ∧
      t.mem (NativeElf.base-1) = 0 ∧ t.mem NativeElf.base = 99 := by
  intro s
  obtain ⟨t,run,_,mem⟩ := NativeElf.package_reject s alloc (by decide) (by decide)
  exact ⟨t,run,by rw [mem]; rfl,by rw [mem]; rfl⟩

private theorem repeats {b : Basic} {ws : List RInstr} (ok : lowerB b = .ok ws)
    (C : List Instr) (k n : Nat) :
    ∃ xs, lowerFrom C k (List.replicate n (.basic b)) = .ok xs ∧
      xs.length = n * ws.length + 1 := by
  induction n generalizing k with
  | zero => exact ⟨[.ecall],rfl,by simp⟩
  | succ n ih =>
    obtain ⟨xs,tail,len⟩ := ih (k+1)
    refine ⟨ws ++ xs,?_,?_⟩
    · rw [List.replicate_succ,lowerFrom,show lowerI C k (.basic b) = .ok ws from ok]
      simp only [bind,Except.bind,tail]; rfl
    · rw [List.length_append,len,Nat.succ_mul]; omega

private theorem sample (n : Nat) (b : Basic) {ws : List RInstr} (ok : lowerB b = .ok ws)
    (span : n ≤ NativePass.maxRecords + 1) :
    ∃ p s xs, Ready p s ∧ (compile p).length = n ∧ lowerA (compile p) = .ok xs ∧
      xs.length = n * ws.length + 1 := by
  let p := Stmt.asm (List.replicate n (.basic b))
  have len : (compile p).length = n := List.length_replicate ..
  let words := assemble (compile p)
  let m := NativeRuntime.writeWords (fun _ => 99) OUT words
  let s : MSt := ⟨fun _ => 17, upd m LENW (OUT + words.length)⟩
  have data : At s.mem OUT words := At_upd_out (NativeRuntime.written _ _ _) (.inl (by decide))
  have limit : OUT + words.length < NativePass.elf-1 := by
    have room : OUT + 4 * (NativePass.maxRecords + 1) < NativePass.elf-1 := by decide
    unfold words; rw [assemble_length,len]; omega
  obtain ⟨xs,lower,size⟩ := repeats ok (compile p) 0 n
  exact ⟨p,guardStart s,xs,(guard_ready (p := p) data rfl limit).1,len,lower,size⟩

-- One slot per fence: both the record and payload limits are inclusive.
private theorem last_fitting :
    ∃ p s t xs, Ready p s ∧ (compile p).length = NativePass.maxRecords ∧
    lowerA (compile p) = .ok xs ∧ xs.length = NativeElf.maxWords ∧
    Block body s t ∧ t.mem (NativeElf.base-1) = NativeElf.payload + NativeElf.maxWords := by
  obtain ⟨p,s,xs,ready,count,ok,len⟩ := sample 241663 .fence rfl (by decide)
  have fit : xs.length * 4 ≤ 0xec000 := by rw [len]; decide
  obtain ⟨t,block⟩ := backend_safe NativeLiteral.emit_safe ok fit s ready
  obtain ⟨_,_,trace⟩ := block.whole
  obtain ⟨u,_,steps,pub⟩ := body_run ok fit s ready
  obtain rfl := (Steps.det (fetch_end _) steps trace.toSteps).1
  exact ⟨p,s,_,xs,ready,count,ok,len,block,by rw [pub.1,len]; rfl⟩

-- Four slots per subtraction: the ECALL is the first word beyond the limit.
private theorem first_excess_word :
    ∃ p s t xs, Ready p s ∧ (compile p).length < NativePass.maxRecords ∧
    lowerA (compile p) = .ok xs ∧ xs.length = NativeElf.maxWords + 1 ∧
    Block body s t ∧ t.mem (NativeElf.base-1) = 0 := by
  obtain ⟨p,s,xs,ready,count,ok,len⟩ := sample 60416 (.sub 0 0 0) rfl (by decide)
  have small : (compile p).length < NativePass.maxRecords := by rw [count]; decide
  have one : xs.length = NativeElf.maxWords + 1 := by rw [len]; rfl
  obtain ⟨t,run,clear⟩ := payload_reject ready (Nat.le_of_lt small) ok (by rw [one]; decide)
  exact ⟨p,s,t,xs,ready,small,ok,one,run,clear⟩

-- One extra record rejects before dispatch, even when every record lowers.
private theorem first_excess_record :
    ∃ p s t xs, Ready p s ∧ (compile p).length = NativePass.maxRecords + 1 ∧
    lowerA (compile p) = .ok xs ∧ xs.length = NativeElf.maxWords + 1 ∧
    Block body s t ∧ t.mem (NativeElf.base-1) = 0 := by
  obtain ⟨p,s,xs,ready,count,ok,len⟩ := sample 241664 .fence rfl (by decide)
  obtain ⟨t,run,clear⟩ := records_reject ready (by rw [count]; decide)
  exact ⟨p,s,t,xs,ready,count,ok,len,run,clear⟩

end FormLang.Stage2.NativeBootstrap
