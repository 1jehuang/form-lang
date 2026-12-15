import FormLang.Sys.KBootQuota
import FormLang.Backend.X64Branch
import FormLang.Backend.X64StackLow
import FormLang.Backend.X64Enc

/-! SERVICE admission in the sequential low-address machine. The direct-map
window below is only an index set for `gsrun`, never the executing GP. -/
namespace FormLang.Backend.X64.Quota.Low
open Isa Sys Sys.ByteMem Sys.KAdmission Sys.KBootQuota Dispatch.Low

private def pa (a : Nat) := 0x400000 + 8*a
private def region (p : Nat) := p = 0x4001e0 ∨ (0x600200 ≤ p ∧ p < 0x600270)
-- The one-byte tag also rules out subword instructions via SubWin.
private def env : Env := ⟨X86.KBASE + 0x400001, 0, fun p => ¬ region (p-1), fun _ => 0⟩
private theorem window (a : Nat) : Win env a ↔ region (pa a) := by
  have k : X86.KBASE = 140737488355328 := rfl
  have eq : env.gp + 8*a = X86.KBASE + (pa a + 1) := by
    change X86.KBASE + 0x400001 + 8*a = _
    unfold pa; omega
  unfold Win
  rw [eq, Nat.add_sub_cancel_left]
  change _ ∧ _ ∧ ¬ ¬ region (pa a + 1 - 1) ↔ _
  rw [Nat.add_sub_cancel,k]
  exact ⟨fun h => Classical.byContradiction h.2.2, fun h => ⟨by omega, by unfold region at h; omega,fun n => n h⟩⟩

/-! Constant propagation over straight lines and both branches. Discard all
facts at joins. This checks the emitted source, not a hand-selected path. -/
private abbrev Facts := Nat → Option Nat
private def forget : Facts := fun _ => none
private def assign (f : Facts) (d : Nat) (v : Option Nat) : Facts := fun q => if q = d then v else f q
private def agrees (f : Facts) (s : MSt) := ∀ q n, f q = some n → s.regs q = n
private def known (f : Facts) (q : Nat) : Bool :=
  (f q).any fun a => pa a == 0x4001e0 || (0x600200 ≤ pa a && pa a < 0x600270)
private def checkB (f : Facts) : Basic → Bool × Facts
  | .li d n => (true, assign f d (some n))
  | .sub d _ _ => (true, assign f d none)
  | .ld d a => (known f a, assign f d none)
  | .st a _ => (known f a, f)
  | .add d a b => ((f a).any fun x => (f b).any fun y => x+y < W, assign f d none)
  | _ => (false, forget)
private def check : Stmt → Facts → Bool × Facts
  | .asm [], f => (true,f)
  | .basic b, f => checkB f b
  | .seq a b, f => let x := check a f; let y := check b x.2; (x.1 && y.1, y.2)
  | .ifz _ a b, f => ((check a f).1 && (check b f).1, forget)
  | _, _ => (false, forget)

private theorem assign_ok {f s} (h : agrees f s) (d v) (n : Option Nat)
    (ok : ∀ k, n = some k → v = k) : agrees (assign f d n) {s with regs := upd s.regs d v} := by
  intro q k eq
  by_cases e : q = d
  · subst q; simp [assign] at eq; simpa [upd] using ok _ eq
  · simp [assign,e] at eq; simpa [upd,e] using h _ _ eq

private theorem checkB_ok {f s} (h : agrees f s) (b : Basic) (ok : (checkB f b).1) :
    SafeG env b s ∧ agrees (checkB f b).2 (execB b s) := by
  have loc (q) (a : known f q) : Win env (s.regs q) := by
    rw [window]; unfold known at a
    cases e : f q with
    | none => simp [e] at a
    | some n => rw [h _ _ e]; simpa [e, region] using a
  cases b <;> simp only [checkB] at ok ⊢
  case li => exact ⟨trivial,assign_ok h _ _ _ (by simp)⟩
  case sub => exact ⟨trivial,assign_ok h _ _ _ (by simp)⟩
  case ld => exact ⟨loc _ ok,assign_ok h _ _ _ (by simp)⟩
  case st => exact ⟨loc _ ok,h⟩
  case add d a b =>
    refine ⟨?_,assign_ok h _ _ _ (by simp)⟩
    change s.regs a + s.regs b < W
    cases ea : f a <;> cases eb : f b <;> simp [ea,eb] at ok
    rw [h _ _ ea,h _ _ eb]; exact ok
  all_goals contradiction

private theorem checked (p : Stmt) {f s} (h : agrees f s) (ok : (check p f).1) :
    ∃ u c, GEval (SafeG env) p s u c ∧ agrees (check p f).2 u := by
  induction p generalizing f s with
  | basic b =>
    have a := checkB_ok h b ok
    exact ⟨_,_,.basic a.1,a.2⟩
  | seq a b ia ib =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (show (check a f).1 && (check b (check a f).2).1 from ok)
    obtain ⟨_,_,e,m⟩ := ia h x
    obtain ⟨_,_,d,n⟩ := ib m y
    exact ⟨_,_,.seq e d,n⟩
  | ifz r a b ia ib =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (show (check a f).1 && (check b f).1 from ok)
    have any (u) : agrees forget u := by simp [agrees,forget]
    by_cases hz : s.regs r = 0
    · obtain ⟨_,_,e,_⟩ := ia h x; exact ⟨_,_,.ifz_z hz e,any _⟩
    · obtain ⟨_,_,e,_⟩ := ib h y; exact ⟨_,_,.ifz_nz hz e,any _⟩
  | asm l => cases l with
    | nil => exact ⟨_,_,.skip,h⟩
    | cons => contradiction
  | whilenz => contradiction

def source (i : Bool) (op : Op) := gen (transition (idOf i) false op)
private theorem verified (i op) : (check (source i op) (assign forget 0 (some 0))).1 = true := by
  cases i <;> cases op <;> rfl

/-- Only the CUR word and two quota rows need cached identity translations. -/
def Hot (x : XSt) := ∀ p, (p = 0x4001e0 ∨ (0x600200 ≤ p ∧ p < 0x600270)) →
  ∀ w, Hit x.m p w

private structure Tracks (x : XSt) (s : MSt) (t : XSt) : Prop where
  gpx : t.r GP = 0x400000
  rsp : t.r RSP = x.r RSP
  reg : ∀ r q, homeO r = some q → t.r q = s.regs r
  word : ∀ r q, homeO r = some q → s.regs r < W
  mem : ∀ a, Win env a → t.m.mem (pa a) = s.mem a
  mword : ∀ a, Win env a → s.mem a < W
  frame : ∀ p, (∀ a, Win env a → p ≠ pa a) → t.m.mem p = x.m.mem p
  stable : Stable x t
  hot : Hot x

private theorem Tracks.hit {x s t} (h : Tracks x s t) {a} (ok : Win env a) (w) :
    Hit t.m (pa a) w := h.stable.hit (h.hot _ ((window a).mp ok) w)

private theorem Tracks.set {x s t} (h : Tracks x s t) {rd q v : Nat} (hq : homeO rd = some q) (hv : v < W) :
    Tracks x { s with regs := upd s.regs rd v } (t.set q v) := by
  obtain ⟨_, h4, h13, h14, h15⟩ := homeO_ne hq
  refine ⟨?_, ?_, ?_, ?_, h.mem, h.mword, h.frame, h.stable.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩, h.hot⟩
  · have : GP ≠ q := fun e => h15 e.symm
    simp [this, h.gpx]
  · have : RSP ≠ q := fun e => h4 e.symm
    simp [this, h.rsp]
  · intro r q' hr'
    simp only [set_r, upd]
    by_cases e : r = rd
    · subst e; rw [hr'] at hq; cases hq; simp
    · have : q' ≠ q := fun e' => e (homeO_inj hr' (e' ▸ hq))
      simp [this, e, h.reg r q' hr']
  · intro r q' hr'; simp only [upd]; split
    · exact hv
    · exact h.word r q' hr'

private theorem Tracks.congr {x s t t'} (h : Tracks x s t) (hx : ∀ q, q ≠ U → q ≠ T → t'.r q = t.r q)
    (hm : t'.m.mem = t.m.mem) (ctx : Stable t t') : Tracks x s t' := by
  refine ⟨?_, ?_, ?_, h.word, ?_, h.mword, ?_, h.stable.trans ctx, h.hot⟩
  · rw [hx _ (by decide) (by decide), h.gpx]
  · rw [hx _ (by decide) (by decide), h.rsp]
  · intro r q hr; obtain ⟨_, _, h13, h14, _⟩ := homeO_ne hr; rw [hx q h13 h14, h.reg r q hr]
  · intro a ha; rw [hm, h.mem a ha]
  · intro p hp; rw [hm, h.frame p hp]

private theorem basic {x : XSt} {b : Basic} {L : List XInstr} {s : MSt} {t : XSt}
    (hL : lowerB b = .ok L) (hR : Tracks x s t) (hs : Safe env (.basic b) s) :
    Tracks x (execB b s) (execL L t) ∧ ∀ i ∈ L, isSeq i = true := by
  cases b with
  | li rd n =>
    obtain ⟨hn, q, hq, rfl⟩ := lowerB_li hL
    refine ⟨?_, by simp [isSeq]⟩
    simp only [execL, List.foldl_cons, List.foldl_nil, exec1, x86_mov, execB]
    exact hR.set hq hn
  | add rd a b =>
    obtain ⟨qd, qa, qb, hd, ha, hb, rfl⟩ := lowerB_add hL
    simp only [Safe] at hs
    refine ⟨?_, by simp [isSeq]⟩
    simp only [execL, List.foldl_cons, List.foldl_nil, exec1, x86_add, execB,
      hR.reg a qa ha, hR.reg b qb hb]
    exact hR.set hd hs
  | sub rd a b =>
    obtain ⟨qd, qa, qb, hd, ha, hb, rfl⟩ := lowerB_sub hL
    refine ⟨?_, by simp [isSeq]⟩
    have wa := hR.word a qa ha; have wb := hR.word b qb hb
    obtain ⟨_, _, a13, a14, _⟩ := homeO_ne ha
    obtain ⟨_, _, b13, b14, _⟩ := homeO_ne hb
    obtain ⟨_, _, d13, d14, _⟩ := homeO_ne hd
    have hv : s.regs a - s.regs b < W := by omega
    have ra := hR.reg a qa ha; have rb := hR.reg b qb hb
    simp only [XSt.r] at ra rb
    simp only [U, T] at a13 a14 b13 b14 d13 d14
    have e1 : ¬ s.regs a < s.regs b → wr ((s.regs a : Int) - s.regs b) = s.regs a - s.regs b := by
      intro _; unfold wr; omega
    refine (hR.set hd hv).congr ?_ ?_ ?_
    all_goals by_cases lt : s.regs a < s.regs b
    all_goals simp [execL, exec1, XSt.r, XSt.set, X86.upd, U, T, b14, b13, ra, rb, lt, e1]
    all_goals first | done | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | (intro q h13 h14; by_cases e : q = qd <;> simp [e, h13, h14] <;> omega)
  | ld rd ra =>
    obtain ⟨qd,qa,hd,ha,rfl⟩ := lowerB_ld hL
    refine ⟨?_,by simp [isSeq]⟩
    change Win env (s.regs ra) at hs
    simp only [execL,List.foldl_cons,List.foldl_nil,show exec1 (.leaS T GP qa) t =
      t.set 14 (pa (s.regs ra)) by rw [exec1,hR.gpx,hR.reg _ _ ha]; rfl]
    unfold T
    rw [load t qd _ (hR.hit hs false),hR.mem _ hs]
    refine (hR.set hd (hR.mword _ hs)).congr ?_ rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    intro q _ ne
    change q ≠ 14 at ne
    simp [show ∀ r, (touch (t.set 14 (pa (s.regs ra))) (pa (s.regs ra))).r r =
      (t.set 14 (pa (s.regs ra))).r r from fun _ => rfl,ne]
  | st ra rs =>
    obtain ⟨qa,qs,ha,hq,rfl⟩ := lowerB_st hL
    refine ⟨?_,by simp [isSeq]⟩
    change Win env (s.regs ra) at hs
    simp only [execL,List.foldl_cons,List.foldl_nil,show exec1 (.leaS T GP qa) t =
      t.set 14 (pa (s.regs ra)) by rw [exec1,hR.gpx,hR.reg _ _ ha]; rfl]
    unfold T
    rw [store t qs _ (hR.hit hs true),set_r,ite_eq_right (show qs ≠ 14 from (homeO_ne hq).2.2.2.1),hR.reg _ _ hq]
    refine ⟨hR.gpx,hR.rsp,?_,hR.word,?_,?_,?_,hR.stable.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,hR.hot⟩
    · intro r q h
      change (t.set 14 _).r q = s.regs r
      rw [set_r,ite_eq_right (show q ≠ 14 from (homeO_ne h).2.2.2.1),hR.reg _ _ h]
    · intro a e
      change X86.upd t.m.mem (pa (s.regs ra)) (s.regs rs) (pa a) = upd s.mem (s.regs ra) (s.regs rs) a
      simp [X86.upd,upd,show pa a = pa (s.regs ra) ↔ a = s.regs ra by unfold pa; omega,hR.mem _ e]
    · intro a e
      simp only [execB,upd]; split
      · exact hR.word _ _ hq
      · exact hR.mword _ e
    · intro p e
      exact (ite_eq_right (e _ hs)).trans (hR.frame p e)
  | fence => exact ⟨lowerB_fence hL ▸ hR,by simp [lowerB_fence hL,isSeq]⟩
  | ldw | stw => exact False.elim ((by decide : env.gp % 8 ≠ 0) hs.2.2)

-- The control-flow induction of X64Proof.sim with low translation and physical framing.
private theorem simulate {C : List Instr} {tail P : List XInstr} {x : XSt} (hP : lowerA C tail = .ok P)
    {pc pc' : Int} {s s' : MSt} {c : Cost Res} {n : Nat} (h : SRun C env pc s pc' s' c n) :
    ∀ t, 0 ≤ pc → pc ≤ C.length → Tracks x s t →
    ∃ t', XSteps P (start C pc.toNat) t (start C pc'.toNat) t' n ∧ Tracks x s' t' ∧
      0 ≤ pc' ∧ pc' ≤ C.length := by
  have lay := (lowerFrom_layout C tail C 0 P hP).1
  induction h with
  | refl => intro t h0 h1 hR; exact ⟨t, .refl, hR, h0, h1⟩
  | @step pc s i pc' s' c pc'' s'' c' n hf hst hsafe _ ih =>
    intro t h0 _ hR
    simp only [fetch, h0, ite_true] at hf
    have hk : pc.toNat < C.length := by
      rcases Nat.lt_or_ge pc.toNat C.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hf; cases hf
    have hi : C[pc.toNat] = i := by rw [List.getElem?_eq_getElem hk] at hf; simpa using hf
    obtain ⟨b, pre, post, hb, hPb, hpre⟩ := lay pc.toNat hk
    simp only [Nat.zero_add, hi] at hb
    have hpre' : pre.length = start C pc.toNat := hpre
    have hs1 := start_succ C hk
    rw [hi] at hs1
    cases i with
    | basic bb =>
      simp only [stepI, Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl, rfl⟩ := hst
      simp only [lowerI] at hb
      obtain ⟨R1, hseq⟩ := basic hb hR hsafe
      have r1 := run_seq P post b pre t (by simp [hPb]) hseq
      obtain ⟨t', r2, R2, h2⟩ := ih (execL b t) (by omega) (by omega) R1
      have hl := lowerI_len (C := C) (pc := pc.toNat) (i := .basic bb) hb
      have e1 : ((pre.length : Int) + (b.length : Int)) = ((start C (pc + 1).toNat : Nat) : Int) := by
        rw [show (pc + 1).toNat = pc.toNat + 1 by omega, hs1, hpre', hl]; omega
      rw [e1] at r1
      have := r1.trans r2
      rw [hpre', hl] at this
      exact ⟨t', this, R2, h2⟩
    | bz r d =>
      obtain ⟨q, o, hq, ho, rfl⟩ := lowerI_bz hb
      obtain ⟨g0, g1, ho'⟩ := tgt_ok ho
      rw [show (pc.toNat : Int) = pc by omega] at g0 g1 ho'
      have hf1 : fetchX P pre.length = some (.test q) := by rw [hPb]; simp [fetchX]
      have hf2 : fetchX P (pre.length + 1) = some (.jz (o - 1)) := by
        rw [hPb]; unfold fetchX
        rw [ite_eq_left (by omega), show ((pre.length : Int) + 1).toNat = pre.length + 1 by omega]
        simp [List.append_assoc]
      simp only [stepI, Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl, rfl⟩ := hst
      let t1 := exec1 (.test q) t
      have R1 : Tracks x s t1 := hR.congr (fun _ _ _ => rfl) rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
      have hz1 : t1.zf = decide (s.regs r = 0) := by
        simp [t1, exec1, hR.reg r q hq]
      have r1 := XSteps.one (t := t) hf1 (next_seq rfl _ _)
      have e0 : exec1 (.jz (o - 1)) t1 = t1 := rfl
      by_cases hz : s.regs r = 0
      · simp only [hz, ite_true] at ih ⊢
        obtain ⟨t', r2, R2, h2⟩ := ih t1 (by omega) (by omega) R1
        have hn : next (.jz (o - 1)) ((pre.length : Int) + 1) t1 = some (start C (pc + d).toNat) := by
          simp only [next, hz1, hz, decide_true, ite_true]; rw [hpre', ho']
          simp; omega
        have := r1.trans ((XSteps.one hf2 hn).trans (e0 ▸ r2))
        rw [hpre'] at this
        exact ⟨t', by rw [show xLen (.bz r d) + n = 1 + (1 + n) by simp [xLen]; omega]; exact this, R2, h2⟩
      · simp only [hz, ite_false] at ih ⊢
        obtain ⟨t', r2, R2, h2⟩ := ih t1 (by omega) (by omega) R1
        have hn : next (.jz (o - 1)) ((pre.length : Int) + 1) t1 = some (start C (pc + 1).toNat) := by
          simp only [next, hz1, hz, decide_false]
          rw [show (pc + 1).toNat = pc.toNat + 1 by omega, hs1, hpre']; simp [xLen]; omega
        have := r1.trans ((XSteps.one hf2 hn).trans (e0 ▸ r2))
        rw [hpre'] at this
        exact ⟨t', by rw [show xLen (.bz r d) + n = 1 + (1 + n) by simp [xLen]; omega]; exact this, R2, h2⟩
    | jmp d =>
      obtain ⟨o, ho, rfl⟩ := lowerI_jmp hb
      obtain ⟨g0, g1, ho'⟩ := tgt_ok ho
      rw [show (pc.toNat : Int) = pc by omega] at g0 g1 ho'
      have hf' : fetchX P pre.length = some (.jmp o) := by rw [hPb]; simp [fetchX]
      simp only [stepI, Prod.mk.injEq] at hst
      obtain ⟨rfl, rfl, rfl⟩ := hst
      have e0 : exec1 (.jmp o) t = t := rfl
      obtain ⟨t', r2, R2, h2⟩ := ih t (by omega) (by omega) hR
      have hn : next (.jmp o) pre.length t = some (start C (pc + d).toNat) := by
        simp only [next]; rw [hpre', ho']; simp; omega
      have := (XSteps.one hf' hn).trans (e0 ▸ r2)
      rw [hpre'] at this
      exact ⟨t', by simpa [xLen, Nat.add_comm] using this, R2, h2⟩


def code (i : Bool) (op : Op) := compile (source i op)
def headCode := X64.saved.map XInstr.push ++ [.movR GP 2]
def text (body : List XInstr) := headCode ++ body

def Decoded (b : ByteArray) (i : Bool) (op : Op) (body : List XInstr) :=
  lowerA (code i op) (epi ++ [.ret]) = .ok body ∧
  let p := text body
  let bs := b.extract (offset i op) (offset i op + bpos p p.length)
  bs.size = bpos p p.length ∧ ∀ k (hk : k < p.length),
    dec ((bs.data.toList.map UInt8.toNat).drop (bpos p k)) =
      some (withRel (relAt p k p[k]) p[k], blen p[k]) ∧ brOk p k p[k] = true

/-- Decode the accepted file slice, including the dynamic-base prologue. -/
theorem decode {b} (gate : Architecture.PairedImage.accept b) (i op) :
    ∃ body, Decoded b i op body := by
  obtain ⟨bs,enc,_,cut⟩ := (KBootQuota.linked gate).2 i op
  change (do let body ← lowerA (code i op) (epi ++ [XInstr.ret]); encodeAll (text body)) = .ok bs at enc
  simp only [bind,Except.bind] at enc
  split at enc; · contradiction
  rename_i body hb
  refine ⟨body,hb,?_⟩
  have valid : ∀ x ∈ text body, XOk x := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · simp [headCode,X64.saved] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [XOk,GP]
    · refine lowerFrom_xok (code i op) _ ?_ _ 0 _ hb x hx
      intro y hy; simp [epi,X64.saved] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [XOk]
  simp only [encodeAll,bind,Except.bind] at enc
  split at enc; · contradiction
  rename_i bytes eb
  obtain ⟨len,d⟩ := encodeAll_dec eb valid
  have eq : bs = ⟨bytes.toArray⟩ := (Except.ok.inj enc).symm
  have size : bs.size = bpos (text body) (text body).length := by simp [eq,ByteArray.size,len]
  rw [size] at cut
  dsimp only
  rw [cut]
  exact ⟨size,by simpa [eq] using d⟩

/-- Word addresses in the SERVICE environment. Only the two quota rows
and the selected-tenant pointer are constrained, not the entire physical RAM. -/
def Account (j : Nat) := j = base + Kernel.CUR ∨ (0xc0040 ≤ j ∧ j < 0xc0040 + 14)
def Fits (m : Mem) := ∀ j, Account j → m j < W
def View (x : XSt) (m : Mem) := ∀ j, Account j → x.m.mem (8*j) = m j

def Outside (x : XSt) (p : Nat) := p < x.r RSP - 48 ∨ x.r RSP ≤ p
def Unchanged (i : Bool) (p : Nat) := ∀ k, 1 ≤ k → k ≤ 3 → p ≠ 8*(addr i+k)

structure Entry (x : XSt) (m : Mem) (i : Bool) : Prop where
  stack : 48 ≤ x.r RSP ∧ x.r RSP < 0x400000
  stackHit : ∀ k, k < 6 → ∀ w, Hit x.m (x.r RSP - 8*(k+1)) w
  hot : Hot x
  ptr : x.r 2 = 0x400000
  epoch : x.r 7 = 0
  charge : x.r 6 = m (KBootQuota.saved i)
  reservation : x.m.mem (8*KBootQuota.saved i) = m (KBootQuota.saved i)
  separate : Outside x (8*KBootQuota.saved i)
  regs : ∀ r q, homeO r = some q → x.r q < W
  view : View x m
  fits : Fits m

structure Post (x y : XSt) (i : Bool) (n : Mem) (bit : Nat) : Prop where
  decision : y.r 0 = bit
  regs : ∀ r q, homeO r = some q → y.r q < W
  stack : y.r RSP = x.r RSP
  restored : ∀ r ∈ X64.saved, y.r r = x.r r
  stable : Stable x y
  view : View y n
  fits : Fits n
  frame : ∀ p, Outside x p → Unchanged i p → y.m.mem p = x.m.mem p

private theorem scale (a : Nat) : pa a = 8*(base+a) := by unfold pa base; omega
private theorem indices (a : Nat) : Win env a ↔ Account (base+a) := by
  rw [window,scale]; unfold Account region base Kernel.CUR; omega

private def input (x : XSt) (m : Mem) (i : Bool) :=
  args (fun r => x.r ((homeO r).getD 0)) (arena m) 0 (m (KBootQuota.saved i))

private theorem prologue {x m i} (e : Entry x m i) :
    let t := execL headCode x
    Tracks t (input x m i) t ∧ t.r RSP = x.r RSP - 48 ∧ Stable x t ∧
    (∀ k (hk : k < X64.saved.length), t.m.mem (x.r RSP - 8*(k+1)) = x.r X64.saved[k]) ∧
    (∀ p, Outside x p → t.m.mem p = x.m.mem p) := by
  obtain ⟨regs,slots,frame,ctx⟩ := Dispatch.Low.pushes X64.saved x (by decide) e.stack.1
    (fun k hk => e.stackHit k hk true)
  have eq : execL headCode x = (execL (X64.saved.map .push) x).set GP 0x400000 := by
    rw [headCode,execL_append]
    change (execL _ x).set GP ((execL (X64.saved.map .push) x).r 2) = _
    rw [regs,ite_eq_right (by decide : (2:Nat) ≠ RSP),e.ptr]
  rw [eq]
  generalize execL (X64.saved.map .push) x = t at regs slots frame ctx ⊢
  have arg (r q) (h : homeO r = some q) : x.r q = (input x m i).regs r := by
    by_cases a : r = 0
    · subst r; change some 7 = some q at h; cases h; exact e.epoch
    by_cases b : r = 1
    · subst r; change some 6 = some q at h; cases h; exact e.charge
    simp [input,args,upd,a,b,h]
  refine ⟨⟨by simp,rfl,?_,?_,?_,fun a ha => e.fits _ ((indices a).mp ha),fun _ _ => rfl,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,fun p hp w => ctx.hit (e.hot p hp w)⟩,?_,
    ctx.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,slots,frame⟩
  · intro r q h
    obtain ⟨_,hs,_,_,hg⟩ := homeO_ne h
    simp [regs,hg,hs,arg r q h]
  · intro r q h; rw [← arg r q h]; exact e.regs r q h
  · intro a ha
    rw [set_mem,scale,frame _ (.inr (by have := e.stack; unfold base; omega))]
    exact e.view _ ((indices a).mp ha)
  · simp [regs,GP,RSP,X64.saved]

private theorem account_post {x s t i m n bit op r}
    (h : Tracks x s t) (mem : arena n = s.mem) (reg : s.regs 16 = bit)
    (result : KAdmission.Result (idOf i) false op (input r m i) s)
    (view : View x m) :
    t.r 0 = bit ∧ View t n ∧ Fits n ∧ ∀ p, Unchanged i p → t.m.mem p = x.m.mem p := by
  have idx (j) (hj : Account j) : base ≤ j := by unfold Account base at hj; unfold base; omega
  refine ⟨(h.reg 16 0 rfl).trans reg,?_,?_,?_⟩
  · intro j hj
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (idx j hj)
    rw [← scale,h.mem _ ((indices a).mpr hj),← mem]; rfl
  · intro j hj
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (idx j hj)
    change arena n a < W
    rw [mem]; exact h.mword _ ((indices a).mpr hj)
  intro p hp
  by_cases outside : ∀ a, Win env a → p ≠ pa a
  · exact h.frame _ outside
  obtain ⟨a,ne⟩ := Classical.not_forall.mp outside
  have win : Win env a := Classical.byContradiction (fun hn => ne (fun ok => False.elim (hn ok)))
  have eq : p = pa a := Classical.byContradiction (fun hn => ne (fun _ => hn))
  subst p
  rw [h.mem _ win,scale,view _ ((indices a).mp win)]
  have diff (k) (lo : 1 ≤ k) (hi : k ≤ 3) : a ≠ row (idOf i)+k := by
    have bad := hp k lo hi
    rw [scale] at bad; unfold addr at bad; omega
  rcases result with ⟨_,_,f⟩|⟨_,_,f⟩
  · rw [f]; simp [commit,upd,slot,input,args,arena,diff 1 (by decide) (by decide),
      diff 2 (by decide) (by decide),diff 3 (by decide) (by decide),Nat.add_assoc]
  · rw [f]; rfl

private theorem simple_source (i op) : Branch.simple (source i op) = true := by
  cases i <;> cases op <;> rfl

private theorem body_run {x m i r op n bit body}
    (e : Entry x m i) (call : KBootQuota.Call r i op m n bit)
    (lower : lowerA (code i op) (epi ++ [.ret]) = .ok body) :
    let t := execL headCode x
    ∃ v, XSteps body 0 t (start (code i op) (code i op).length) v
      (Branch.bill (source i op) (input x m i)).2 ∧
      v.r RSP = t.r RSP ∧ Stable t v ∧ (∀ r q, homeO r = some q → v.r q < W) ∧
      v.r 0 = bit ∧ View v n ∧ Fits n ∧
      ∀ p, Unchanged i p → v.m.mem p = t.m.mem p := by
  intro t
  have init : Tracks t (input x m i) t := (prologue e).1
  have ok : agrees (assign forget 0 (some 0)) (input x m i) := by
    intro q a eq; by_cases h : q = 0 <;> simp [assign,forget,h] at eq
    subst q; subst a; rfl
  obtain ⟨u,c,ge,_⟩ := checked _ ok (verified i op)
  obtain ⟨bitEq,mem⟩ := call.exact (fun r => x.r ((homeO r).getD 0)) ge.eval
  obtain ⟨u',_,eval,result⟩ := transition_spec (idOf i) false op (input x m i)
  obtain rfl := (Eval.det ge.eval eval).1
  have run := (Branch.exact ge (simple_source i op)).2 (codeAt_self _)
  have path : SRun (code i op) env 0 (input x m i) (code i op).length u c
      (Branch.bill (source i op) (input x m i)).2 :=
    run.cast rfl (by rw [Int.zero_add]; rfl) rfl
  obtain ⟨v,steps,h,_⟩ := simulate lower path t (by decide) (by simp) init
  rw [Int.toNat_natCast] at steps
  refine ⟨v,steps,h.rsp,h.stable,
    fun r q g => (h.reg _ _ g).symm ▸ h.word r q g, account_post h mem.symm bitEq result ?_⟩
  intro j hj
  have lower : 0x400000 ≤ 8*j := by unfold Account base at hj; omega
  exact ((prologue e).2.2.2.2 _ (.inr (by have := e.stack; omega))).trans (e.view _ hj)

private theorem epilogue {x m i v n bit} (e : Entry x m i)
    (sp : v.r RSP = (execL headCode x).r RSP) (ctx : Stable (execL headCode x) v)
    (bound : ∀ r q, homeO r = some q → v.r q < W)
    (decision : v.r 0 = bit) (view : View v n) (fits : Fits n)
    (fr : ∀ p, Unchanged i p → v.m.mem p = (execL headCode x).m.mem p) :
    Post x (execL epi v) i n bit := by
  obtain ⟨_,startSP,st,slots,frame⟩ := prologue e
  have stable := st.trans ctx
  have len : X64.saved.length = 6 := rfl
  have vs := sp.trans startSP
  have stack := e.stack
  have read (k) (hk : k < X64.saved.reverse.length) : Hit v.m (v.r RSP + 8*k) false := by
    rw [List.length_reverse,len] at hk
    rw [vs,show x.r RSP - 48 + 8*k = x.r RSP - 8*((5-k)+1) by omega]
    exact stable.hit (e.stackHit _ (by omega) false)
  obtain ⟨rsp,popped,other,mem,done⟩ := Dispatch.Low.pops X64.saved.reverse v
    (by decide) (by decide) read
  unfold epi
  have restore : ∀ r ∈ X64.saved, (execL epi v).r r = x.r r := by
    intro r hr
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hr
    have p := popped (5-k) (by rw [List.length_reverse]; omega)
    have sep : Unchanged i (x.r RSP - 8*(k+1)) := by
      have bound : 0x400000 ≤ 8*addr i := by cases i <;> decide
      intro j _ _; omega
    simp only [List.getElem_reverse,show X64.saved.length - 1 - (5-k) = k by omega,vs,
      show x.r RSP - 48 + 8*(5-k) = x.r RSP - 8*(k+1) by omega,fr _ sep,slots k hk] at p
    exact p
  refine ⟨(other 0 (by decide) (by decide)).trans decision,?_,?_,restore,stable.trans done,?_,fits,?_⟩
  · intro r q h
    by_cases hs : q ∈ X64.saved
    · change (execL epi v).r q < W
      rw [restore q hs]; exact e.regs _ _ h
    rw [other q (homeO_ne h).2.1 (by simpa using hs)]; exact bound _ _ h
  · rw [rsp,List.length_reverse,len,vs]; omega
  · intro j hj; rw [mem]; exact view j hj
  · intro p hp sep; rw [mem,fr _ sep,frame p hp]

def stop (i : Bool) (op : Op) : Int := 7 + (start (code i op) (code i op).length : Int) + 6

private theorem wrap {x i op body v k}
    (lower : lowerA (code i op) (epi ++ [.ret]) = .ok body)
    (steps : XSteps body 0 (execL headCode x) (start (code i op) (code i op).length) v k) :
    XSteps (text body) 0 x (stop i op) (execL epi v) (7+k+6) ∧
      fetchX (text body) (stop i op) = some .ret := by
  have p : XSteps (text body) 0 x 7 (execL headCode x) 7 :=
    run_seq _ body headCode [] x rfl (by decide)
  have b : XSteps (text body) 7 (execL headCode x)
      (7 + (start (code i op) (code i op).length : Int)) v k := steps.shift headCode
  obtain ⟨pre,eq,len⟩ := sim_end lower
  have endPC : stop i op = ((headCode ++ pre ++ epi).length : Int) := by
    simp [stop,len,Int.add_assoc,show headCode.length = 7 by rfl,show epi.length = 6 by rfl]
  have cut : text body = headCode ++ pre ++ epi ++ [.ret] := by simp [text,eq]
  have last (a : List XInstr) : fetchX (a ++ [.ret]) a.length = some .ret := by simp [fetchX]
  refine ⟨(p.trans b).trans ?_,by rw [cut,endPC]; exact last _⟩
  have r := run_seq _ [.ret] epi (headCode ++ pre) v cut (by decide)
  simpa [stop,len,show headCode.length = 7 by rfl,show epi.length = 6 by rfl] using r

/-- Preserve the branch-dependent instruction index of the checked simulation.
The seven head operations and six pops are included, but the RET is not. -/
theorem billed {x m i r op n bit body} (e : Entry x m i)
    (call : KBootQuota.Call r i op m n bit)
    (lower : lowerA (code i op) (epi ++ [.ret]) = .ok body) :
    ∃ v, XSteps (text body) 0 x (stop i op) v
      (7 + (Branch.bill (source i op)
        (args (fun j => x.r ((homeO j).getD 0)) (arena m) 0 (m (KBootQuota.saved i)))).2 + 6) ∧
      fetchX (text body) (stop i op) = some .ret ∧ Post x v i n bit := by
  obtain ⟨v,path,sp,stable,bound,decision,view,fits,frame⟩ := body_run e call lower
  obtain ⟨run,last⟩ := wrap lower path
  exact ⟨_,run,last,epilogue e sp stable bound decision view fits frame⟩

#print axioms billed

/-- The checked image executes from its first push to RET, excluding RET.
No hypothesis about a successful decision, branch path or execution. -/
theorem execute {b x m i r op n bit} (gate : Architecture.PairedImage.accept b)
    (e : Entry x m i) (call : KBootQuota.Call r i op m n bit) :
    ∃ body v k, Decoded b i op body ∧ XSteps (text body) 0 x (stop i op) v k ∧
      fetchX (text body) (stop i op) = some .ret ∧ Post x v i n bit := by
  obtain ⟨body,d⟩ := decode gate i op
  obtain ⟨v,path,last,post⟩ := billed e call d.1
  exact ⟨body,v,_,d,path,last,post⟩

/-- The next decision boundary reloads only EDI, RSI and EDX. It reads
RSI from the physical saved reservation, not the logical post-state. This
models argument setup, not the caller instructions or the return PC. -/
def reenter (i : Bool) (y : XSt) :=
  ((y.set 7 0).set 6 (y.m.mem (8*KBootQuota.saved i))).set 2 0x400000

private theorem again {x y i r op m n bit} (e : Entry x m i)
    (call : KBootQuota.Call r i op m n bit) (post : Post x y i n bit) :
    Entry (reenter i y) n i := by
  obtain ⟨_,_,_,_,_,low⟩ := call
  have sp : (reenter i y).r RSP = x.r RSP := by simp [reenter,RSP,show y.r 4 = x.r 4 from post.stack]
  have read : y.m.mem (8*KBootQuota.saved i) = m (KBootQuota.saved i) := by
    rw [post.frame _ e.separate,e.reservation]
    have lt : KBootQuota.saved i < addr i := by cases i <;> decide
    intro k _ _; omega
  have same := low (KBootQuota.saved i) (by cases i <;> decide)
  refine ⟨by rw [sp]; exact e.stack,?_,fun p hp w => post.stable.hit (e.hot p hp w),rfl,rfl,
    read.trans same.symm,read.trans same.symm,?_,?_,post.view,post.fits⟩
  · intro k hk w; rw [sp]; exact post.stable.hit (e.stackHit k hk w)
  · unfold Outside; rw [sp]; exact e.separate
  · intro r q h
    have charge := e.regs 1 6 rfl
    rw [e.charge] at charge
    simp only [reenter,set_r,read]
    repeat' split
    all_goals first | decide | exact charge | exact post.regs r q h

def Effect (b : ByteArray) (i : Bool) (op : Op) (x y : XSt) (n : Mem) (bit : Nat) :=
  ∃ body k, Decoded b i op body ∧ XSteps (text body) 0 x (stop i op) y k ∧
    fetchX (text body) (stop i op) = some .ret ∧ Post x y i n bit

def Sequence (b : ByteArray) (i : Bool) (op op' : Op) (m n : Mem) (bit : Nat) :=
  ∀ x, Entry x m i → ∃ y z u, Effect b i op x y u 1 ∧ Entry (reenter i y) u i ∧
    Effect b i op' (reenter i y) z n bit ∧
    ∀ p, Outside x p → Unchanged i p → z.m.mem p = x.m.mem p

private theorem sequence {b r i op op' m u n bit} (gate : Architecture.PairedImage.accept b)
    (a : KBootQuota.Call r i op m u 1) (d : KBootQuota.Call r i op' u n bit) :
    Sequence b i op op' m n bit := by
  intro x e
  obtain ⟨p,y,k,dec,steps,last,h⟩ := execute gate e a
  have e' := again e a h
  obtain ⟨p',z,l,dec',steps',last',h'⟩ := execute gate e' d
  exact ⟨y,z,u,⟨p,k,dec,steps,last,h⟩,e',⟨p',l,dec',steps',last',h'⟩,
    fun q out sep => (h'.frame q (by
      unfold Outside; simp [reenter,RSP,show y.r 4 = x.r 4 from h.stack]; exact out) sep).trans (h.frame q out sep)⟩

/-- Both calls run back-to-back on the same physical account and stack.
The dispatch consumes the actual queued row left by reservation. -/
theorem launch {b r m i n} (gate : Architecture.PairedImage.accept b)
    (a : Launch r m i n) : Sequence b i .reserve .dispatch (setup m i) n 1 := by
  obtain ⟨_,_,first,_,second⟩ := a
  exact sequence gate first second

/-- Finish advances the epoch. The stale reserve really executes and fails. -/
theorem retire {b r m i n} (gate : Architecture.PairedImage.accept b)
    (a : Retire r m i n) : ∃ w, Reset r m (data i) 1024 w ∧
      Sequence b i .finish .reserve (select w i) n 0 := by
  obtain ⟨w,reset,first,_,second⟩ := a
  exact ⟨w,reset,sequence gate first second⟩

def NativeStart (b : ByteArray) (r m n : Mem) :=
  ∃ w u, Reset r m 0xc0040 14 w ∧ Sequence b false .reserve .dispatch (setup w false) u 1 ∧
    Held u false (m (data false + 2)) false ∧ Sequence b true .reserve .dispatch (setup u true) n 1

def NativeEnd (b : ByteArray) (r m : Mem) (i : Bool) (n : Mem) :=
  ∃ w u, Reset r m (data i) 1024 w ∧ Sequence b i .finish .reserve (select w i) u 0 ∧
    Schedule r u i false n

private theorem nativeEnd {b r m i n} (gate : Architecture.PairedImage.accept b)
    (h : EndService r m i n) : NativeEnd b r m i n := by
  obtain ⟨u,a,d⟩ := h
  obtain ⟨w,s,e⟩ := retire gate a
  exact ⟨w,u,s,e,d⟩

/-- Two launches and either retirement order. Reset, selection, setup and
scheduling here are the KBootQuota boundary specs, not x64 runs of the caller. -/
theorem paired {b : ByteArray} (gate : Architecture.PairedImage.accept b) (r m : Mem)
    (load : ∀ i, m (data i + 2) = gas b i) (first : Bool) (valid : ∀ i, gas b i ≤ 256) :
    ∃ n u v, NativeStart b r m n ∧ (∀ i, Held n i (gas b i) false) ∧
      NativeEnd b r n first u ∧ Held u first (gas b first) true ∧
      Held u (!first) (gas b (!first)) false ∧ NativeEnd b r u (!first) v ∧
      ∀ i, Held v i (gas b i) true := by
  obtain ⟨n,u,v,⟨w,t,reset,a,ha,d⟩,live,end1,done,peer,end2,both⟩ :=
    (KBootQuota.paired gate r m load first).2.mpr valid
  exact ⟨n,u,v,⟨w,t,reset,launch gate a,ha,launch gate d⟩,live,nativeEnd gate end1,
    done,peer,nativeEnd gate end2,both⟩

/-! Concrete placement witness. The launcher calls both tenants under root A
with RSP = jobA + TOP - FRAME - 24. Only the three relevant 4KiB pieces
are assumed warm, not the whole direct map. -/
private def placed (m : Mem) : Mem := fun a =>
  if a = 0x103000 then 0x104027 else if a = 0x104000 then 0x105027 else
  if a = 0x105000 then 0xe3 else if a = 0x105010 then 2^63 + 0x4000e3 else
  if a = 0x105018 then 2^63 + 0x6000e3 else m (a/8)

def seed (m : Mem) (i : Bool) : XSt :=
  { m := {
    reg := fun q => if q = 4 then 0x10cf38 else if q = 2 then 0x400000 else
      if q = 6 then m (KBootQuota.saved i) else 0
    mem := placed m
    cr3 := 0x103000
    tlb := fun q v => if q ≠ 0 then none else
      if v = 0x10c then some 0x10c042 else
      if v = 0x400 then some (2^63 + 0x400042) else
      if v = 0x600 then some (2^63 + 0x600042) else none
    btb := fun _ => none
    specCtrl := 0 } }

private theorem seed_hit (m i a) (page : (0x10c000 ≤ a ∧ a < 0x10d000) ∨
    (0x400000 ≤ a ∧ a < 0x401000) ∨ (0x600000 ≤ a ∧ a < 0x601000)) (w) :
    Hit (seed m i).m a w := by
  refine ⟨by change a < 140737488355328; omega,?_⟩
  rcases page with h|h|h
  · rw [show X86.vpn a = 0x10c by unfold X86.vpn; omega]
    exact ⟨0x10c042,by simp [X86.look,X86.pcid,seed],by cases w <;> rfl,by cases w <;> rfl,
      by change 0x10c000 + a%4096 = a; omega⟩
  · rw [show X86.vpn a = 0x400 by unfold X86.vpn; omega]
    exact ⟨2^63+0x400042,by simp [X86.look,X86.pcid,seed],by cases w <;> rfl,by cases w <;> rfl,
      by change 0x400000 + a%4096 = a; omega⟩
  · rw [show X86.vpn a = 0x600 by unfold X86.vpn; omega]
    exact ⟨2^63+0x600042,by simp [X86.look,X86.pcid,seed],by cases w <;> rfl,by cases w <;> rfl,
      by change 0x600000 + a%4096 = a; omega⟩

/-- Entry is constructible for arbitrary representable accounting data. -/
theorem witness (m i) (words : Fits m) (q : m (KBootQuota.saved i) < W) :
    Entry (seed m i) m i := by
  refine ⟨by change 48 ≤ 0x10cf38 ∧ 0x10cf38 < 0x400000; decide,?_,?_,rfl,rfl,rfl,?_,?_,?_,?_,words⟩
  · intro k hk w; apply seed_hit; left
    rw [show (seed m i).r RSP = 0x10cf38 from rfl]; omega
  · intro a ha w; exact seed_hit _ _ _ (by omega) w
  · cases i <;> rfl
  · left; cases i <;> change _ < 0x10cf38 - 48 <;> decide
  · intro r v _
    simp only [seed,XSt.r]
    repeat' split
    all_goals first | decide | exact q
  · intro j hj
    have lo : 0x400000 ≤ 8*j := by unfold Account base at hj; omega
    change placed m (8*j) = m j
    simp [placed,show 8*j ≠ 0x103000 by omega,show 8*j ≠ 0x104000 by omega,
      show 8*j ≠ 0x105000 by omega,show 8*j ≠ 0x105010 by omega,
      show 8*j ≠ 0x105018 by omega]

/-- The concrete page-table words are the paired image's entries with A/D
bits set. In particular both quota regions are supervisor-only and NX. -/
theorem placement {b} (gate : Architecture.PairedImage.accept b) (m i) :
    let s := (seed m i).m
    let root := KBootPages.root .a
    s.cr3 = KBootPages.jobCR3 b .a ∧
    s.mem 0x103000 = X86.setA (KBootPages.entry b root 0) ∧
    s.mem 0x104000 = X86.setA (KBootPages.entry b (root+1) 0) ∧
    ∀ j ∈ [0,2,3], s.mem (0x105000+8*j) =
      X86.setD (X86.setA (KBootPages.entry b (root+2) j)) := by
  simp only [Architecture.PairedImage.accept,KBootPages.accept,Bool.and_eq_true,
    List.all_eq_true,beq_iff_eq] at gate
  have h := KBootPages.checked gate.1.1.1 .a
  refine ⟨(gate.1.1.2 .a (by simp)).symm,?_,?_,?_⟩
  · rw [← Nat.add_zero (KBootPages.root .a),h 0 (by decide) 0 (by decide)]; rfl
  · rw [h 1 (by decide) 0 (by decide)]; rfl
  · intro j hj; simp at hj
    rcases hj with rfl|rfl|rfl <;> rw [h 2 (by decide) _ (by decide)] <;> rfl

/-- From an empty row and valid gas, including the boundary gas = 256.
Unlike the per-call simulation this needs no prior Call, decision or Entry.
`seed` witnesses the launcher placement for either tenant. -/
theorem reserve_dispatch {b} (gate : Architecture.PairedImage.accept b) (m i)
    (empty : Row m i 0 0 0 0) (valid : m (data i + 2) ≤ 256)
    (rows : ∀ j, 0xc0040 ≤ j → j < 0xc0040+14 → m j < W) :
    let x := seed (setup m i) i
    Entry x (setup m i) i ∧ ∃ y z u n,
      Effect b i .reserve x y u 1 ∧ Row u i 257 1 0 (m (data i+2)+1) ∧
      Effect b i .dispatch (reenter i y) z n 1 ∧ Held n i (m (data i+2)) false ∧
      (∀ p, Outside x p → Unchanged i p → z.m.mem p = x.m.mem p) := by
  intro x
  have ready : Entry x (setup m i) i := by
    apply witness
    · intro j hj
      have idBound : Kernel.rec (idOf i).val < W := by cases i <;> decide
      simp only [setup,select,upd]
      split
      · omega
      split
      · decide
      split
      · exact idBound
      · unfold Account at hj; apply rows <;> omega
    · simp [setup,upd]; omega
  obtain ⟨n,⟨_,u,a,row,d⟩,live,_⟩ := KBootQuota.launch (fun _ => 0) m i empty valid
  obtain ⟨p,y,k,dec,steps,last,h⟩ := execute gate ready a
  obtain ⟨p',z,l,dec',steps',last',h'⟩ := execute gate (again ready a h) d
  refine ⟨ready,y,z,u,n,⟨p,k,dec,steps,last,h⟩,row,⟨p',l,dec',steps',last',h'⟩,live,?_⟩
  intro q out sep
  have sp : (reenter i y).r RSP = x.r RSP := by
    simp [reenter,RSP,show y.r 4 = x.r 4 from h.stack]
  exact (h'.frame q (by unfold Outside; rw [sp]; exact out) sep).trans (h.frame q out sep)

end FormLang.Backend.X64.Quota.Low
