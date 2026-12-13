import FormLang.Stage2.SafeLink
import FormLang.Stage2.NativePatchProof
import FormLang.Stage2.SysReloc
import FormLang.Stage2.NativePassProof

/-! The production relocation pass on a first-pass image. The loop counts Form
records, not native words. It preserves the table, basic words and final ECALL. -/
namespace FormLang.Stage2.NativeReloc
open Isa SelfHost SelfHost.Stage1 NativeRuntime NativeBranch Backend.Rv64 NativePass SafeLink

private def SafeRuns (a : Stmt) (s : MSt) (Q : MSt → Prop) := ∃ t, Run a s t ∧ Q t

private theorem SafeRuns.mono {a s Q} {R : MSt → Prop} (h : SafeRuns a s Q) (f : ∀ t, Q t → R t) :
    SafeRuns a s R := by
  obtain ⟨t,run,q⟩ := h
  exact ⟨t,run,f t q⟩

private theorem loopFree_eq {a : Stmt} {s t : MSt} {c} (ev : Eval a s t c)
    (hf : LoopFree a = true) : t = lrun a s := by
  obtain ⟨_,e⟩ := lrun_runs a hf s
  exact (ev.det e).1

private theorem safe_lf {a : Stmt} {s t : MSt} {c} (hf : LoopFree a = true)
    (ok : OK a s) (ev : Eval a s t c) : Run a s t := by
  rw [loopFree_eq ev hf]
  exact Run.lf hf ok

private theorem basic_ok {b : Basic} {xs : List RInstr} (h : lowerB b = .ok xs) :
    (encode (.basic b))[0]! ≤ 5 ∧ 0 < xs.length := by
  cases b with
  | li => rw [(lowerB_li h).2.2]; exact ⟨by simp [encode],liS_len_pos _ _ _ (by decide)⟩
  | add => rw [(lowerB_add h).2.2.2]; exact ⟨by simp [encode], by simp⟩
  | sub => rw [(lowerB_sub h).2.2.2]; exact ⟨by simp [encode], by simp⟩
  | ld => rw [(lowerB_ld h).2.2]; exact ⟨by simp [encode], by simp⟩
  | st => rw [(lowerB_st h).2.2]; exact ⟨by simp [encode], by simp⟩
  | fence => cases h; decide
  | ldw | stw => cases h

private def Increasing (C : List Instr) := ∀ i j, i < j → j ≤ C.length → start C i < start C j

private theorem increasing {C : List Instr} {xs : List RInstr} (ok : lowerA C = .ok xs) :
    Increasing C := by
  have step (k : Nat) (hk : k < C.length) : start C k < start C (k+1) := by
    obtain ⟨b,_,_,hb,_⟩ := (lowerFrom_layout C C 0 xs ok).1 k hk
    rw [start_succ C hk, ← lowerI_len hb]
    apply Nat.lt_add_of_pos_right
    cases hi : C[k] with
    | basic a => rw [hi] at hb; exact (basic_ok (b := a) hb).2
    | bz | jmp => rw [lowerI_len hb, hi]; exact Nat.zero_lt_one
  intro i j lt le
  induction j with
  | zero => omega
  | succ j ih =>
    have h := step j (by omega)
    by_cases e : i = j
    · exact e.symm ▸ h
    exact Nat.lt_trans (ih (by omega) (by omega)) h

private def resolveStmt (P : Bool → Stmt) : Stmt :=
  .seq (Sys.gen targetIndex) (.ifz 12
    (.seq (Sys.gen readPair) (.ifz 3 (P false) (P true))) .skip)

private def normalize : Stmt :=
  .seq (.seq (.basic (.li 9 6)) (.basic (.sub 3 3 9)))
    (.ifz 3 (boundedStmt 4 26 .skip) (canonicalStmt 6
      (.seq (.seq (.basic (.li 9 0)) (.basic (.add 6 5 9))) (.basic (.add 5 4 9)))))

private def select (P : Bool → Stmt) : Stmt :=
  .seq (.seq (.basic (.li 9 5)) (.basic (.sub 8 3 9)))
    (.ifz 8 .skip (boundedStmt 3 7 (.seq normalize (.ifz 12
      (boundedStmt 5 1 (resolveStmt P)) .skip))))

private def body (P : Bool → Stmt) : Stmt :=
  .seq (.seq (.seq (.seq (.seq (.seq readStmt (.basic (.li 9 5))) (.basic (.sub 8 3 9)))
    (.ifz 8 .skip (boundedStmt 3 7 (.seq normalize (.ifz 12
      (boundedStmt 5 1 (resolveStmt P)) .skip))))) (.basic (.li 9 1)))
    (.basic (.add 13 13 9))) (.basic (.sub 10 10 9))

private def init : Stmt := .seq (.seq (.basic (.li 1 OUT)) (.basic (.li 12 0))) (.basic (.li 13 0))

private def word (j : Bool) (r : Nat) (o : Int) :=
  if j then RInstr.j o else RInstr.beq (5+r) 0 o

private def Frame (s t : MSt) := t.regs 1 = s.regs 1 ∧ t.regs 2 = s.regs 2 ∧
  t.regs 10 = s.regs 10 ∧ t.regs 11 = s.regs 11 ∧ t.regs 12 = s.regs 12 ∧ t.regs 13 = s.regs 13

private def PatchSpec (P : Bool → Stmt) := ∀ j (s : MSt),
  (s.regs 5 = 0 ↔ s.regs 14 ≤ s.regs 15) → (j = false → s.regs 4 ≤ 26) →
  fits (4 * ((s.regs 15 : Int) - s.regs 14)) (if j then 21 else 13) = true →
  s.regs 14 < Resource.memoryEnd →
  SafeRuns (P j) s fun t => Frame s t ∧
    t.mem = upd s.mem (s.regs 14) (word j (s.regs 4) ((s.regs 15 : Int) - s.regs 14)).encode

private def Room (C : List Instr) (s : MSt) :=
  C.length ≤ maxRecords ∧ s.regs 11 + C.length < payload

-- Only the forward case adds an offset. Both table reads allow the ECALL slot.
private theorem index_pair_safe {s v t : MSt} {c d} {C : List Instr} (room : Room C s)
    (count : s.regs 13 + s.regs 10 = C.length) (valid : SysReloc.Valid s)
    (idx : Eval (Sys.gen targetIndex) s v c) (pair : Eval (Sys.gen readPair) v t d) :
    Run (Sys.gen targetIndex) s v ∧ Run (Sys.gen readPair) v t := by
  have code : Sys.gen targetIndex = .ifz 5
      (.seq (.basic (.sub 8 6 10)) (.ifz 8 (.basic (.add 15 13 6)) rejectStmt))
      (.seq (.basic (.sub 8 6 13)) (.ifz 8 (.ifz 6 rejectStmt (.basic (.sub 15 13 6))) rejectStmt)) := rfl
  rw [code] at idx ⊢
  have sep := room.2
  have low : payload < Resource.memoryEnd := by decide
  have high : Resource.memoryEnd < W := by decide
  have bounds : v.regs 11 + v.regs 13 < payload ∧ v.regs 11 + v.regs 15 < payload := by
    rw [loopFree_eq idx rfl]
    rcases valid with ⟨sg,le⟩ | ⟨sg,nz,le⟩
    · simp [lrun,execB,upd,sg,Nat.sub_eq_zero_of_le le]; omega
    · simp [lrun,execB,upd,sg,nz,Nat.sub_eq_zero_of_le le]; omega
  constructor
  · refine safe_lf rfl ?_ idx
    rcases valid with ⟨sg,le⟩ | ⟨sg,nz,le⟩
    · simp [OK,Safe,lrun,execB,upd,sg,Nat.sub_eq_zero_of_le le]; omega
    · simp [OK,Safe,lrun,execB,upd,sg,nz,Nat.sub_eq_zero_of_le le]
  · refine safe_lf rfl ?_ pair
    change ((v.regs 11 + v.regs 13 < W ∧ v.regs 11 + v.regs 13 < Resource.memoryEnd) ∧
      v.regs 11 + v.regs 15 < W) ∧ v.regs 11 + v.regs 15 < Resource.memoryEnd
    omega

private theorem resolve_ok {P} (patch : PatchSpec P) {C : List Instr} (inc : Increasing C)
    (s : MSt) (j : Bool) (d o : Int) (tab : SysReloc.Table C payload s) (room : Room C s)
    (pc : s.regs 13 < C.length) (count : s.regs 13 + s.regs 10 = C.length)
    (status : s.regs 12 = 0) (op : s.regs 3 = j.toNat)
    (off : encInt d = (s.regs 5,s.regs 6)) (hr : j = false → s.regs 4 ≤ 26)
    (dst : tgt C (s.regs 13) d = .ok o)
    (fit : fits (4*o) (if j then 21 else 13) = true) :
    SafeRuns (resolveStmt P) s fun t => Frame s t ∧
      t.mem = upd s.mem (payload + start C (s.regs 13)) (word j (s.regs 4) o).encode := by
  have valid := (SysReloc.valid_iff s d off).mpr (by rw [count]; exact ⟨(tgt_ok dst).1,(tgt_ok dst).2.1⟩)
  obtain ⟨v,t,_,_,idx,flag,pair,m,src,target,displ,keep⟩ :=
    SysReloc.resolved C payload s tab pc count status valid
  obtain ⟨idxSafe,pairSafe⟩ := index_pair_safe room count valid idx pair
  have dec := decInt_encInt d
  rw [off] at dec
  rw [dec,dst] at displ
  have eq := Except.ok.inj displ
  have sg : t.regs 5 = 0 ↔ t.regs 14 ≤ t.regs 15 := by
    rw [keep 5 (by decide) (by decide) (by decide),src,target]
    unfold SysReloc.target
    rcases valid with ⟨z,le⟩ | ⟨z,nz,le⟩
    · rw [ite_eq_left z]
      by_cases hx : s.regs 6 = 0
      · simp [hx,z]
      have := inc (s.regs 13) (s.regs 13 + s.regs 6) (by omega) (by omega)
      omega
    · rw [ite_eq_right (by omega)]
      have := inc (s.regs 13 - s.regs 6) (s.regs 13) (by omega) (by omega)
      omega
  have r := keep 4 (by decide) (by decide) (by decide)
  rw [eq] at fit
  have addr : t.regs 14 < Resource.memoryEnd := by
    rw [src]
    have := SysReloc.capacity C (s.regs 13)
    have := room.1
    have := NativePass.layout.2.2
    unfold Resource.memoryEnd; omega
  obtain ⟨u,run,⟨a,b,c,e,f,g⟩,mem⟩ := patch j t sg (by rw [r]; exact hr) fit addr
  have op' := (keep 3 (by decide) (by decide) (by decide)).trans op
  have br : Run (.ifz 3 (P false) (P true)) t u := by
    cases j
    · exact .ifz_z op' run
    · exact .ifz_nz (by rw [op']; decide) run
  refine ⟨u,.seq idxSafe (.ifz_z flag (.seq pairSafe br)),?_,?_⟩
  · exact ⟨a.trans (keep 1 (by decide) (by decide) (by decide)),
      b.trans (keep 2 (by decide) (by decide) (by decide)),
      c.trans (keep 10 (by decide) (by decide) (by decide)),
      e.trans (keep 11 (by decide) (by decide) (by decide)),
      f.trans (keep 12 (by decide) (by decide) (by decide)),
      g.trans (keep 13 (by decide) (by decide) (by decide))⟩
  · rw [mem,m,r,eq,src]

private def dataReady (s : MSt) (j : Bool) (r : Nat) (d : Int) :=
  s.regs 3 = 6 + j.toNat ∧ s.regs 4 = (if j then (encInt d).1 else r) ∧
  s.regs 5 = (if j then (encInt d).2 else (encInt d).1) ∧
  s.regs 6 = (if j then 0 else (encInt d).2)

private def normResult (s : MSt) (j : Bool) (r : Nat) (d : Int) (t : MSt) :=
  Frame s t ∧ t.mem = s.mem ∧ t.regs 3 = j.toNat ∧
  encInt d = (t.regs 5,t.regs 6) ∧ (j = false → t.regs 4 = r)

private theorem norm_run (s : MSt) (j : Bool) (r : Nat) (d : Int)
    (ready : dataReady s j r d) (hr : r ≤ 26) (mag : (encInt d).2 < W) :
    SafeRuns normalize s (normResult s j r d) := by
  obtain ⟨op,a,b,c⟩ := ready
  refine ⟨_,Run.lf (a := normalize) rfl ?_,?_⟩
  · have sign : (encInt d).1 < W := by unfold encInt; split <;> simp
    cases j <;> simp [normalize,boundedStmt,canonicalStmt,OK,Safe,lrun,execB,upd,op,b,c,a,
      show 27-r ≠ 0 by omega,mag,sign]
  cases j with
  | false =>
    change s.regs 4 = r at a
    simp [normalize,boundedStmt,lrun,execB,upd,op,normResult,Frame,b,c,a,
      show 27-r ≠ 0 by omega]
  | true => simp [normalize,canonicalStmt,lrun,execB,upd,op,c,normResult,Frame,b,a]

private def guardState (s : MSt) (r n : Nat) :=
  execB (.sub 8 9 r) (execB (.li 9 (n+1)) s)

private theorem bounded_go {s : MSt} {r n : Nat} (ne : r ≠ 9) (ok : s.regs r ≤ n)
    {yes : Stmt} {t : MSt} (run : Run yes (guardState s r n) t) :
    Run (boundedStmt r n yes) s t := by
  have nz : (guardState s r n).regs 8 ≠ 0 := by
    simp [guardState,execB,upd,ne]; omega
  exact .seq (.basic trivial) (.seq (.basic trivial) (.ifz_nz nz run))

private theorem select_branch {P} (patch : PatchSpec P) {C : List Instr} (inc : Increasing C)
    (s : MSt) (j : Bool) (r : Nat) (d o : Int) (tab : SysReloc.Table C payload s) (room : Room C s)
    (pc : s.regs 13 < C.length) (count : s.regs 13 + s.regs 10 = C.length)
    (status : s.regs 12 = 0) (ready : dataReady s j r d) (hr : r ≤ 26)
    (dst : tgt C (s.regs 13) d = .ok o)
    (fit : fits (4*o) (if j then 21 else 13) = true) :
    SafeRuns (select P) s fun t => Frame s t ∧
      t.mem = upd s.mem (payload + start C (s.regs 13)) (word j r o).encode := by
  let a := execB (.sub 8 3 9) (execB (.li 9 5) s)
  have nz : a.regs 8 ≠ 0 := by change s.regs 3 - 5 ≠ 0; rw [ready.1]; omega
  have small : a.regs 3 ≤ 7 := by change s.regs 3 ≤ 7; rw [ready.1]; cases j <;> decide
  have mag : (encInt d).2 < W := by
    obtain ⟨lo,hi,_⟩ := tgt_ok dst
    have := room.1
    have : maxRecords < W := by decide
    unfold encInt; split <;> simp only <;> omega
  obtain ⟨v,norm,⟨p,q,n,x,f,k⟩,m,op,off,reg⟩ := norm_run (guardState a 3 7) j r d ready hr mag
  change v.regs 13 = s.regs 13 at k
  change v.regs 10 = s.regs 10 at n
  change v.mem = s.mem at m
  change v.regs 11 = s.regs 11 at x
  have flag : v.regs 12 = 0 := f.trans status
  have sign : v.regs 5 ≤ 1 := by
    have h := congrArg Prod.fst off
    change (encInt d).1 = v.regs 5 at h
    rw [← h]; unfold encInt; split <;> simp
  have tableV : SysReloc.Table C payload v := by unfold SysReloc.Table; rw [m,x]; exact tab
  let w := guardState v 5 1
  obtain ⟨t,run,⟨h1,h2,h10,h11,h12,h13⟩,mem⟩ := resolve_ok patch inc w j d o tableV
    (by change Room C v; unfold Room; rw [x]; exact room)
    (k.symm ▸ pc : v.regs 13 < C.length) (by change v.regs 13 + v.regs 10 = _; rw [k,n,count])
    flag op off (fun h => (reg h).symm ▸ hr : j = false → v.regs 4 ≤ 26)
    (by change tgt C (v.regs 13) d = _; rw [k,dst]) fit
  have sg := bounded_go (by decide : 5 ≠ 9) sign run
  have code := bounded_go (by decide : 3 ≠ 9) small (.seq norm (.ifz_z (b := .skip) flag sg))
  refine ⟨t,.seq (.seq (.basic trivial) (.basic trivial)) (.ifz_nz nz code),
    ⟨h1.trans p,h2.trans q,h10.trans n,h11.trans x,h12.trans f,h13.trans k⟩,?_⟩
  change t.mem = upd v.mem (payload + start C (v.regs 13)) (word j (v.regs 4) o).encode at mem
  rw [mem,m,k]; cases j
  · rw [reg rfl]
  · rfl

private def ChunkOK (s t : MSt) (p : Nat) (xs : List RInstr) :=
  At t.mem p (xs.map RInstr.encode) ∧
  ∀ a, a < p ∨ p + xs.length ≤ a → t.mem a = s.mem a

private theorem chunk_single {s t : MSt} {p : Nat} {x : RInstr}
    (mem : t.mem = upd s.mem p x.encode) : ChunkOK s t p [x] := by
  simp only [ChunkOK,mem,List.map_cons,List.map_nil,At_cons,List.length_singleton]
  refine ⟨⟨ite_eq_left rfl,At_nil _ _⟩,?_⟩
  intro a away; exact ite_eq_right (by omega : a ≠ p)

private def Basics (C : List Instr) (k : Nat) (s : MSt) :=
  ∀ i (hi : i < C.length), k ≤ i → ∀ b xs, C[i] = .basic b → lowerB b = .ok xs →
    At s.mem (payload + start C i) (xs.map RInstr.encode)

private theorem dispatch_ok {P} (patch : PatchSpec P) {C : List Instr} (inc : Increasing C)
    (s : MSt) (tab : SysReloc.Table C payload s) (room : Room C s)
    (pc : s.regs 13 < C.length) (count : s.regs 13 + s.regs 10 = C.length)
    (status : s.regs 12 = 0) (bs : Basics C (s.regs 13) s)
    {i : Instr} (atPC : C[s.regs 13] = i) (ready : Ready i s) {xs : List RInstr}
    (ok : lowerI C (s.regs 13) i = .ok xs) :
    SafeRuns (select P) s fun t => Frame s t ∧ ChunkOK s t (payload + start C (s.regs 13)) xs := by
  cases i with
  | basic b =>
    have op := (basic_ok (b := b) ok).1
    have z : s.regs 3 - 5 = 0 := Nat.sub_eq_zero_of_le (ready.1.symm ▸ op)
    refine ⟨_,.seq (.seq (.basic trivial) (.basic trivial)) (.ifz_z z .skip),
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,bs _ pc (Nat.le_refl _) b xs atPC ok,fun _ _ => rfl⟩
  | bz r d =>
    obtain ⟨hr,o,eq,rfl⟩ := lowerI_bz ok
    have fit : fits (4*o) 13 = true := by
      cases e : fits (4*o) 13
      · simp [lowerI,lowerUsing,eq,bind,Except.bind,e,throw,throwThe,MonadExceptOf.throw] at ok
      · rfl
    apply (select_branch patch inc s false r d o tab room pc count status ready hr eq fit).mono
    rintro t ⟨frame,mem⟩; exact ⟨frame,chunk_single mem⟩
  | jmp d =>
    obtain ⟨o,eq,rfl⟩ := lowerI_jmp ok
    have fit : fits (4*o) 21 = true := by
      cases e : fits (4*o) 21
      · simp [lowerI,lowerUsing,eq,bind,Except.bind,e,throw,throwThe,MonadExceptOf.throw] at ok
      · rfl
    apply (select_branch patch inc s true 0 d o tab room pc count status ready (by decide) eq fit).mono
    rintro t ⟨frame,mem⟩; exact ⟨frame,chunk_single mem⟩

private theorem read_safe (s : MSt) (space : s.regs 1 + 4 ≤ payload) :
    Run readStmt s (brun readStmt s) := by
  refine safe_lf rfl ?_ (brun_eval readStmt rfl s)
  have : payload < Resource.memoryEnd := by decide
  have : Resource.memoryEnd < W := by decide
  simp [readStmt,OK,Safe,lrun,execB,upd]; omega

private theorem body_ok {P} (patch : PatchSpec P) {C : List Instr} (inc : Increasing C)
    (s : MSt) (tab : SysReloc.Table C payload s) (room : Room C s)
    (pc : s.regs 13 < C.length) (count : s.regs 13 + s.regs 10 = C.length)
    (status : s.regs 12 = 0) (bs : Basics C (s.regs 13) s)
    {i : Instr} (atPC : C[s.regs 13] = i) (space : s.regs 1 + 4 ≤ payload)
    (record : At s.mem (s.regs 1) (encode i))
    {xs : List RInstr} (ok : lowerI C (s.regs 13) i = .ok xs) :
    SafeRuns (body P) s fun t => ChunkOK s t (payload + start C (s.regs 13)) xs ∧
      t.regs 1 = s.regs 1 + 4 ∧ t.regs 2 = s.regs 2 ∧ t.regs 10 = s.regs 10 - 1 ∧
      t.regs 11 = s.regs 11 ∧ t.regs 12 = 0 ∧ t.regs 13 = s.regs 13 + 1 := by
  have has : HasRecord i s.mem (s.regs 1) := by
    obtain ⟨a,b,c,d,e⟩ := encode_eq i
    rw [e] at record
    simp only [At_cons] at record
    rw [HasRecord,e]
    exact ⟨record.1,record.2.1,record.2.2.1,record.2.2.2.1⟩
  obtain ⟨t,run,⟨p,q,n,x,f,k⟩,chunk⟩ := dispatch_ok patch inc (brun readStmt s)
    tab room pc count status bs atPC (read_run i s has).1 ok
  cases run with
  | seq pre branch =>
    cases pre with
    | seq a b =>
      have rd := read_safe s space
      have add : t.regs 13 + 1 < W := by
        change t.regs 13 = s.regs 13 at k
        have := room.1
        have : maxRecords < W := by decide
        omega
      refine ⟨_,.seq (.seq (.seq (.seq (.seq (.seq rd a) b) branch) (.basic trivial))
        (.basic add)) (.basic trivial),
        chunk,p,q,?_,x,f.trans status,?_⟩
      · exact congrArg (· - 1) n
      · exact congrArg (· + 1) k

private theorem join {s t u : MSt} {p : Nat} {xs ys : List RInstr}
    (h : ChunkOK s t p xs) (g : ChunkOK t u (p + xs.length) ys) :
    ChunkOK s u p (xs ++ ys) := by
  constructor
  · rw [List.map_append,At_append,List.length_map]
    refine ⟨At_frame h.1 ?_,g.1⟩
    intro a _ lt; rw [List.length_map] at lt; exact g.2 a (.inl lt)
  · intro a away
    rw [List.length_append] at away
    exact (g.2 a (by omega)).trans (h.2 a (by omega))

private structure Cursor (C rest : List Instr) (s : MSt) : Prop where
  suffix : C.drop (s.regs 13) = rest
  count : s.regs 10 = rest.length
  total : s.regs 13 + s.regs 10 = C.length
  status : s.regs 12 = 0
  input : At s.mem (s.regs 1) (assemble rest)
  space : s.regs 1 + 4 * rest.length ≤ payload
  sep : s.regs 11 + C.length < payload
  tab : SysReloc.Table C payload s
  bs : Basics C (s.regs 13) s
  halt : s.mem (payload + start C C.length) = 0x73

private theorem advance {C : List Instr} (inc : Increasing C) {i : Instr} {rest : List Instr}
    {s t : MSt} (cur : Cursor C (i::rest) s) (suffix : C.drop (s.regs 13 + 1) = rest)
    (tail : At s.mem (s.regs 1 + 4) (assemble rest))
    (frame : ∀ a, a < payload + start C (s.regs 13) ∨
      payload + start C (s.regs 13 + 1) ≤ a → t.mem a = s.mem a)
    (p : t.regs 1 = s.regs 1 + 4) (n : t.regs 10 = s.regs 10 - 1)
    (x : t.regs 11 = s.regs 11) (f : t.regs 12 = 0) (k : t.regs 13 = s.regs 13 + 1) :
    Cursor C rest t := by
  have count := cur.count
  have total := cur.total
  have space := cur.space
  rw [List.length_cons] at count space
  refine ⟨by rw [k,suffix],by omega,by omega,f,?_,by omega,by rw [x]; exact cur.sep,?_,?_,?_⟩
  · rw [p]; apply At_frame tail
    intro a _ lt; rw [assemble_length] at lt; exact frame a (.inl (by omega))
  · intro a ha; have := cur.sep
    rw [x,frame _ (.inl (by omega)),cur.tab _ ha]
  · intro a ha le b xs eq lower
    apply At_frame (cur.bs a ha (by omega) b xs eq lower)
    intro addr lo _
    apply frame addr; right
    by_cases h : s.regs 13 + 1 = a
    · rwa [h]
    have := inc (s.regs 13 + 1) a (by omega) (by omega)
    omega
  · rw [frame _ (.inr ?_),cur.halt]
    by_cases h : s.regs 13 + 1 = C.length
    · rw [h]; exact Nat.le_refl _
    have := inc (s.regs 13 + 1) C.length (by omega) (Nat.le_refl _)
    omega

private theorem traverse {P} (patch : PatchSpec P) {C : List Instr} (inc : Increasing C)
    (size : C.length ≤ maxRecords) (rest : List Instr) (s : MSt) (cur : Cursor C rest s) (xs : List RInstr)
    (ok : lowerFrom C (s.regs 13) rest = .ok xs) :
    SafeRuns (.whilenz 10 (body P)) s fun t => ChunkOK s t (payload + start C (s.regs 13)) xs ∧
      t.regs 2 = s.regs 2 ∧ t.regs 12 = 0 ∧ t.regs 10 = 0 ∧ t.regs 13 = C.length ∧
      t.regs 1 = s.regs 1 + 4*rest.length := by
  induction rest generalizing s xs with
  | nil =>
    have n : s.regs 10 = 0 := cur.count
    have k : s.regs 13 = C.length := by simpa [n] using cur.total
    simp only [lowerFrom,Except.ok.injEq] at ok
    subst xs
    refine ⟨s,.w_z n,⟨?_,fun _ _ => rfl⟩,rfl,cur.status,n,k,rfl⟩
    rw [k,List.map_cons,List.map_nil,At_cons]; exact ⟨cur.halt,At_nil _ _⟩
  | cons i rest ih =>
    have count := cur.count
    rw [List.length_cons] at count
    have pc : s.regs 13 < C.length := by have := cur.total; omega
    have suffix := cur.suffix
    rw [List.drop_eq_getElem_cons pc,List.cons.injEq] at suffix
    have input := cur.input
    change At _ _ (encode i ++ assemble rest) at input
    obtain ⟨record,tail⟩ := At_append.mp input
    rw [encode_length] at tail
    simp only [lowerFrom,bind,Except.bind] at ok
    split at ok; · cases ok
    rename_i b hb
    split at ok; · cases ok
    rename_i bs hbs
    simp [pure,Except.pure] at ok; subst xs
    have pos : payload + start C (s.regs 13 + 1) = payload + start C (s.regs 13) + b.length := by
      rw [start_succ C pc,suffix.1,lowerI_len hb,Nat.add_assoc]
    obtain ⟨v,run,chunk,p,q,n,x,f,k⟩ := body_ok patch inc s cur.tab ⟨size,cur.sep⟩ pc cur.total
      cur.status cur.bs suffix.1 (by have := cur.space; rw [List.length_cons] at this; omega) record hb
    have next := advance inc cur suffix.2 tail (t := v) (by rw [pos]; exact chunk.2) p n x f k
    obtain ⟨t,loop,more,dst,status,left,last,src⟩ := ih v next bs (by rw [k,hbs])
    rw [k,pos] at more
    refine ⟨t,.w_nz (by omega) run loop,join chunk more,dst.trans q,status,left,last,?_⟩
    rw [List.length_cons,src,p]; omega

-- Compare the two fixed unrolled statement trees once. Here cbv avoids expensive
-- definitional equality through nested Sys.block states. No inputs are enumerated.
set_option maxRecDepth 8192 in
private theorem generated (alloc : Nat) : Sys.gen NativeBranch.codegen alloc =
    .seq init (.whilenz 10 (body patchStmt)) := by
  cbv

private theorem verified : PatchSpec patchStmt := by
  intro j s sign hr fit addr
  obtain ⟨mem,keep⟩ := patch_run j s sign hr fit
  refine ⟨_,patch_safe j s hr addr,?_,mem⟩
  exact ⟨keep 1 (by decide) (by decide) (by decide) (by decide),
    keep 2 (by decide) (by decide) (by decide) (by decide),
    keep 10 (by decide) (by decide) (by decide) (by decide),
    keep 11 (by decide) (by decide) (by decide) (by decide),
    keep 12 (by decide) (by decide) (by decide) (by decide),
    keep 13 (by decide) (by decide) (by decide) (by decide)⟩

private theorem initial {C : List Instr} {s : MSt} (ready : RelocationReady C s)
    (size : C.length ≤ maxRecords) : Cursor C C (brun init s) := by
  have sep : table + maxRecords < payload := by decide
  refine ⟨rfl,ready.count,?_,rfl,ready.input,?_,?_,?_,?_,ready.halt⟩
  · change 0 + s.regs 10 = C.length; rw [Nat.zero_add,ready.count]
  · change OUT + 4*C.length ≤ payload
    have := NativePass.layout.1; omega
  · change s.regs 11 + C.length < payload; rw [ready.base]; omega
  · change SysReloc.Table C payload s
    unfold SysReloc.Table; rw [ready.base]; exact ready.lookup
  · intro k hk _ b xs eq lower
    have h := ready.words k hk
    rw [eq,emitted,lower] at h; exact h

/-- Every assembled record is visited once. All additions fit in an RV64 word,
and all record reads, table reads and patch stores stay below `Resource.memoryEnd`.
Only reserved B/J slots can change.
The output contains the complete reference image including the final ECALL.
The virtual zero temporary belongs to a different, straight-line lowering. -/
theorem codegen_safe {C : List Instr} {s : MSt} {ws : List Nat} (alloc : Nat)
    (ready : RelocationReady C s) (size : C.length ≤ maxRecords)
    (normal : usesZeroTemp C = false) (ok : Reloc.words C = .ok ws) :
    ∃ t, SafeLink.Run (Sys.gen NativeBranch.codegen alloc) s t ∧
      At t.mem payload ws ∧ t.regs 2 = payload + ws.length ∧ t.regs 12 = 0 ∧
      t.regs 10 = 0 ∧ t.regs 13 = C.length ∧ t.regs 1 = OUT + 4*C.length ∧
      ∀ a, a < payload ∨ payload + ws.length ≤ a → t.mem a = s.mem a := by
  rw [Reloc.words_eq] at ok
  simp only [lower,lowerProgram,normal,Bool.false_eq_true,↓reduceIte,bind,Except.bind] at ok
  split at ok; · cases ok
  rename_i xs code
  simp [pure,Except.pure] at ok; subst ws
  obtain ⟨t,loop,⟨words,frame⟩,dst,flag,n,last,src⟩ :=
    traverse verified (increasing code) size C _ (initial ready size) xs code
  rw [generated]
  refine ⟨t,.seq (Run.lf (a := init) rfl ⟨⟨trivial,trivial⟩,trivial⟩) loop,words,?_,flag,n,last,src,?_⟩
  · obtain ⟨pre,eq,len⟩ := (lowerFrom_layout C C 0 xs code).2
    change t.regs 2 = s.regs 2 at dst
    rw [dst,ready.cursor,start_len,eq,List.length_map,List.length_append,len,List.length_singleton,
      Nat.add_assoc]
  · rw [List.length_map]; exact frame

theorem codegen_run {C : List Instr} {s : MSt} {ws : List Nat} (alloc : Nat)
    (ready : RelocationReady C s) (size : C.length ≤ maxRecords)
    (normal : usesZeroTemp C = false) (ok : Reloc.words C = .ok ws) :
    Runs (Sys.gen NativeBranch.codegen alloc) s fun t =>
      At t.mem payload ws ∧ t.regs 2 = payload + ws.length ∧ t.regs 12 = 0 ∧
      t.regs 10 = 0 ∧ t.regs 13 = C.length ∧ t.regs 1 = OUT + 4*C.length ∧
      ∀ a, a < payload ∨ payload + ws.length ≤ a → t.mem a = s.mem a := by
  obtain ⟨t,run,post⟩ := codegen_safe alloc ready size normal ok
  obtain ⟨c,ev⟩ := run.eval
  exact ⟨t,c,ev,post⟩

end FormLang.Stage2.NativeReloc
