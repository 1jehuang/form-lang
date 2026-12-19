import FormLang.Machine.CutSlots

/-! Address obligations visible at source level. The ELF checker and the
    stack ranking discharge all compiler-generated stack stores. Only
    explicit pointer destinations (including the ABI return frame) and
    outside writes remain. We use the *requested* maximum write extent,
    even when an entropy request can fail after a shorter prefix. -/
namespace FormLang.Machine.Access
open Proc GateOrigins Spine Supervisor Session StackRank StackBound

structure Span where
  lo : Nat
  hi : Nat
  base : Word
  count : Nat

def site (g : Frame) (top : Nat) : Stmt → Option Span
  | .store w v _ d => some ⟨g.bp.toNat,top,v.get g+d,w.bytes⟩
  | _ => none

def port (x : Out) (top : Nat) (o : Primitives.Op) : Option Span :=
  let r := Observable.regs x
  let atArg := fun n => some (Span.mk x.frame.sp.toNat top (r .di) n)
  match o with
  | .memory .kCopy | .memory .kFill => atArg (r .dx).toNat
  | .memory .kZero | .entropy => atArg (r .si).toNat
  | .memory .kSetWords => atArg (8 * (r .dx).toNat)
  | .control .save => atArg 512
  | .enter => some ⟨0,0,r .di,176⟩
  | _ => none

def span (x : Out) (top : Nat) : Option Route → Option Span
  | some (.site s) => site x.frame top s.stmt
  | some (.port o) => port x top o
  | _ => none

def safe (f : File) : Option Span → Bool
  | none => true
  | some p => Window.clear f p.lo p.hi p.base p.count

def Separated (f : File) (k : Kernel.Image) (s : State Out) (e : Input) : Prop :=
  match s.out.next with
  | .inside x => safe f (span x s.top (locate k x.pc)) = true
  | .outside (.user u) m => ∀ r, e.user u m s.out.bank = some r → Apart f r.writes
  | .outside _ _ => True

def Limited (k : Kernel.Image) (s : State Out) : Prop :=
  match s.out.next with
  | .inside x => Shallow k s.top x.frame
  | _ => True

/-- Local records are only used for operations which can grow the
    stack or use space below SP. No test on cumulative call counts. -/
def records (k : Kernel.Image) (g : Frame) : Route → Prop
  | .site d => match d.stmt with
    | .enter .. => Pending k g
    | .call .. => Suspended k g
    | _ => True
  | .port _ => Pending k g
  | _ => True

def Data (k : Kernel.Image) (s : State Out) : Prop :=
  match s.out.next with
  | .inside x => ∀ r, locate k x.pc = some r → records k x.frame r
  | _ => True

def Enough (k : Kernel.Image) (top : Nat) (g : Frame) (p : Prop) :=
  Shallow k top g ∨ DepthGraph.accept k = true ∧ p

private theorem enough {k top g n p} (cap : Enough k top g p) (live : Live k top g n)
    (data : DepthGraph.accept k = true → p → n ≤ 4) : n ≤ 773 := by
  rcases cap with small | ⟨ok,h⟩
  · exact small n live
  · exact Nat.le_trans (data ok h) (by decide)

variable {i : Inputs} {f : File} {k : Kernel.Image} {sz : Sizes} {b : Price}
  {top : Nat} {x : Out} {s : State Out} {e : Input}

private theorem room (sm : Ceiling top) {n : Nat} (h : n ≤ 773) :
    floor + 1800 + 336*n + 336 ≤ top := by
  unfold floor; rcases sm with rfl | rfl <;> omega

private theorem roomAtEntry {total sp size required body budget limit : Nat}
    (price : 16 + size + body ≤ required) (space : total + required ≤ sp + 8 + 1800 + budget)
    (credit : limit + 1800 + budget + 336 ≤ total) : limit + 8 + size ≤ sp := by
  omega

theorem statement (good : Good k b) (szd : Sized k sz) (sm : Ceiling top)
    {d : Site} (loc : At k sz top x (.site d))
    (cap : Enough k top x.frame (records k x.frame (.site d)))
    (sep : safe f (site x.frame top d.stmt) = true) : CheckStmt.check f top x d = true := by
  have frame := loc.frame
  have mem : d ∈ k.sites := loc.valid
  unfold CheckStmt.check
  cases st : d.stmt with
  | enter arity slots =>
    simp only [FrameAt,st,records] at frame cap
    obtain ⟨n,live,space,rank⟩ := arriving good szd sm frame
    have enter := good.entry d mem arity slots st
    simp only [decide_eq_true_eq]
    exact roomAtEntry enter space (room sm (enough cap live rank))
  | call q vs =>
    simp only [FrameAt,st,records] at frame cap
    obtain ⟨n,live,space,rank⟩ := running good szd sm frame
    have := room sm (enough cap live rank)
    have call := good.call d mem q vs st
    have small := good.minimum d mem q vs st
    simp only [decide_eq_true_eq]
    split at call <;> omega
  | store _ _ _ _ => rw [st] at sep; exact sep
  | _ => rfl

private theorem scratch (elf : BootElf.accept f = true) (sm : Ceiling top) {sp : Word}
    (lo : floor + 8 ≤ sp.toNat) (hi : sp.toNat+8 ≤ top) :
    Window.clear f sp.toNat top (sp-8) 8 = true := by
  have up := sm.small
  have textEnd : (text f).limit ≤ 0x121000 := by
    have := (BootElf.checked elf).2.2.2.1
    change 0x100000 + BootElf.textSize f ≤ 0x121000
    omega
  unfold floor at lo
  have atWord : (sp-8).toNat = sp.toNat - 8 := by
    rw [UInt64.toNat_sub_of_le sp 8 (UInt64.le_iff_toNat_le.mpr (show 8 ≤ sp.toNat by omega))]
    rfl
  rw [Window.clear_iff]
  intro a zone j short h
  subst a
  simp only [Window.area,Guard.desc,UInt64.toNat_add,atWord,UInt64.toNat_ofNat'] at zone
  omega

theorem primitive (elf : BootElf.accept f = true) (good : Good k b) (szd : Sized k sz)
    (sm : Ceiling top) {o : Primitives.Op} (loc : At k sz top x (.port o))
    (cap : Enough k top x.frame (Pending k x.frame)) (sep : safe f (port x top o) = true) :
    CheckPort.check f top x o = true := by
  have frame : Incoming k sz top x.frame (o.pc k.raw) := loc.frame
  obtain ⟨n,live,space,rank⟩ := arriving good szd sm frame
  have budget := room sm (enough cap live rank)
  have entry := good.port o loc.valid
  have hi := frame.2.1
  have small := sm.small
  cases o with
  | memory h => cases h <;> exact sep
  | control c =>
    cases c <;> try exact sep
    simp only [need] at entry
    unfold floor at budget
    exact decide_eq_true (by omega)
  | entropy =>
    simp only [need] at entry
    simp only [CheckPort.check,Bool.and_eq_true]
    exact ⟨sep,by split; rfl; exact scratch elf sm (by omega) hi⟩
  | _ => exact sep

/-- Derive all implicit frame, interrupt, and scratch guards from ranked
    stack accounting. No assumption on the number of completed calls. -/
theorem sufficient (ok : Kernel.Admitted i f k) (good : Good k b) (szd : Sized k sz)
    {m t} (link : Link f k sz m s t) (cap : Limited k s ∨ Data k s) (sep : Separated f k s e) :
    Session.Allowed f k s e := by
  have pair := link.pair.next
  unfold Limited Data at cap
  unfold Separated at sep
  unfold Session.Allowed
  cases z : s.out.next with
  | outside a m => rw [z] at sep; cases a <;> exact sep
  | inside x =>
    rw [z] at cap sep pair
    generalize t.out.next = u at pair
    cases pair with
    | inside rel =>
      obtain ⟨r,loc⟩ := rel.here
      have hit := select ok loc
      have use : Enough k s.top x.frame (records k x.frame r) :=
        cap.imp_right (fun a => ⟨ok.components, a r hit⟩)
      simp only [hit] at sep
      apply (Preflight.here_iff ok.elf).mp
      unfold Preflight.here
      rw [hit]
      cases r with
      | site => exact statement good szd link.ceiling loc use sep
      | port => exact primitive ok.elf good szd link.ceiling loc use sep
      | _ => rfl

theorem allowed (ok : Kernel.Admitted i f k) (good : Good k b) (szd : Sized k sz)
    {m t} (link : Link f k sz m s t) (cap : Limited k s) (sep : Separated f k s e) :
    Session.Allowed f k s e :=
  sufficient ok good szd link (.inl cap) sep

end FormLang.Machine.Access
