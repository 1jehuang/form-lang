import FormLang.Stage2.HostedCompileSimdCopy

/-!
# Slot 23: staging the exact command-37 request

The width, payload limit and all three streams are projections of the
state at `compiled`. Nothing in the precondition describes a compiler
result or grants a successful reply to the caller.
-/
namespace FormLang.Stage2.HostedCompile.Simd
open SelfHost SelfHost.Stage1 ProofDriver
open Assemble (counter)

structure Input (s : St) : Prop where
  kind : s.regs R.kind = 1
  image : s.regs R.image = 18874368
  bound : s.regs R.n ≤ 131072
  plan : s.mem 8500000 ≤ 65536

def width (s : St) := s.mem 18874367 - 2097152
def limit (s : St) := s.mem 22020095 - 5248000
def entries (s : St) := width s / 4 + 1

def rowsAddr (s : St) := 8500003 + s.mem 8500000
def payloadAddr (s : St) := rowsAddr s + width s
def tableAddr (s : St) := payloadAddr s + limit s

def plan (s : St) := read s.mem 8500003 (s.mem 8500000)
def rows (s : St) := read s.mem 18874368 (width s)
def payload (s : St) := read s.mem 22025216 (limit s)
def table (s : St) := read s.mem 20971520 (entries s)

structure FormOK (s : St) : Prop where
  floor : 2097152 ≤ s.mem 18874367
  bound : width s ≤ 4 * s.regs R.n

/-- Exactly the tests for reaching the call, not a parsing or alignment hypothesis. -/
structure Ready (s : St) : Prop extends FormOK s where
  plan : s.mem 8500000 ≠ 0
  pos : 0 < width s
  small : width s ≤ 65536
  elf : 5248000 < s.mem 22020095
  top : s.mem 22020095 ≤ 5489664

variable {s : St} {m : RAM}

theorem Ready.size (h : Ready s) : 0 < limit s ∧ limit s ≤ 241664 := by
  have := h.elf
  have := h.top
  unfold limit
  omega

theorem Ready.room (h : Ready s) (pre : Input s) : tableAddr s + entries s ≤ 9000000 := by
  have := pre.plan
  have := h.small
  have := h.size.2
  unfold tableAddr payloadAddr rowsAddr entries
  omega

/-- Distinct states are needed on either side of each destructive header read. -/
def withCursor (s : St) := setReg (store s 75 36) R.w (s.mem 18874367)
def scalar (s : St) := setReg (withCursor s) R.w (width s)
def testing (s : St) := store (scalar s) 75 99

def withEnd (s : St) :=
  let t := store (testing s) 8500001 (width s)
  setReg (setReg t R.start (16777216 + 5242880)) R.limit (s.mem 22020095)

def header (s : St) :=
  let t := setReg (withEnd s) R.limit (limit s)
  setReg (store t 8500002 (limit s)) R.dst (rowsAddr s)

def rowRAM (s : St) := write (header s).mem (rowsAddr s) (rows s)
def payloadRAM (s : St) := write (rowRAM s) (payloadAddr s) (payload s)
def tableRAM (s : St) := write (payloadRAM s) (tableAddr s) (table s)

def payloadBase (s : St) (m : RAM) :=
  let t := counter (header s) m (width s)
  setReg (setReg t R.start (16777216 + 5242880 + 5120)) R.dst (payloadAddr s)

def tableBase (s : St) (m : RAM) :=
  setReg (counter (payloadBase s (rowRAM s)) m (limit s)) R.dst (tableAddr s)

def staged (s : St) := tableCounter (tableBase s (payloadRAM s)) (tableRAM s) (entries s)
def request (s : St) := Isa.upd (tableRAM s) 9999 37
def event (s : St) (m : RAM) : Event := ⟨37,request s,m⟩
def returned (s : St) (m : RAM) := serve (staged s) m

theorem header_frame (s : St) (a : Nat) (off : a ≠ 75) (first : a ≠ 8500001)
    (second : a ≠ 8500002) : (header s).mem a = s.mem a := by
  change Isa.upd (Isa.upd (Isa.upd (Isa.upd s.mem 75 36) 75 99) 8500001 (width s))
    8500002 (limit s) a = _
  simp only [Isa.upd,ite_eq_right off,ite_eq_right first,ite_eq_right second]

private theorem high {a : Nat} {xs : List Nat} (data : At s.mem a xs) (lo : 16777216 ≤ a) :
    At (header s).mem a xs :=
  At_frame data fun _ _ _ => header_frame _ _ (by omega) (by omega) (by omega)

theorem assignValue {s t : St} {p q : Code} {e : NamedScalar.Expr 23 true}
    {r : Fin 23} {v : Nat} {es : List Event} (safe : HostPort.SafeExpr e s) (value : e.eval s = v)
    (tail : Run p (setReg s r v) q t es) : Run (.scalar (.assign r e) :: p) s q t es :=
  Run.assign safe (value.symm ▸ tail)

private theorem payloadSetup (s : St) (m : RAM) (d w : Nat) (start : s.regs R.start = 16777216 + 5242880)
    (dest : s.regs R.dst = d) (count : s.regs R.w = w) (room : d + w < 2^64) :
    Run (B.stage_rows.drop 3) (counter s m w) B.stage_payload
      (counter (setReg (setReg (counter s m w) R.start (16777216 + 5242880 + 5120)) R.dst (d+w)) m 0) [] := by
  have plus : 16777216 + 5242880 + 5120 < 2^64 := by decide
  have a : s.regs R.start + 5120 < 2^64 := by rw [start]; exact plus
  have b : s.regs R.dst + s.regs R.w < 2^64 := by rwa [dest,count]
  have addr : s.regs R.dst + s.regs R.w = d + w := by rw [dest,count]
  exact assignValue ⟨trivial,trivial,a⟩ (congrArg (· + 5120) start)
    (assignValue ⟨trivial,trivial,b⟩ addr
      (Run.assign trivial (Run.label Run.refl)))

private theorem tableSetup (s : St) (m : RAM) (d n : Nat) (dest : s.regs R.dst = d)
    (count : s.regs R.limit = n) (room : d + n < 2^64) :
    Run (B.stage_payload.drop 3) (counter s m n)
      B.stage_table (tableCounter (setReg (counter s m n) R.dst (d+n)) m 0) [] := by
  have add : s.regs R.dst + s.regs R.limit < 2^64 := by rwa [dest,count]
  have addr : s.regs R.dst + s.regs R.limit = d + n := by rw [dest,count]
  exact assignValue ⟨trivial,trivial,add⟩ addr
    (Run.assign trivial (Run.assign trivial (Run.label Run.refl)))

private theorem rowsHere (s : St) : At (header s).mem 18874368 (rows s) := high read_at (by decide)

private theorem payloadHere (s : St) (room : payloadAddr s ≤ 9000000) :
    At (rowRAM s) 22025216 (payload s) := by
  unfold payloadAddr at room
  exact write_preserves (high read_at (by decide)) (.inr (by rw [rows,read_length]; omega))

private theorem tableHere (s : St) (room : tableAddr s ≤ 9000000) :
    At (payloadRAM s) 20971520 (table s) := by
  unfold tableAddr at room
  apply write_preserves _ (.inr (by rw [payload,read_length]; omega))
  unfold payloadAddr at room
  exact write_preserves (high read_at (by decide)) (.inr (by rw [rows,read_length]; omega))

theorem headerWidth (s : St) : (header s).regs R.w = width s := by
  simp [header,withEnd,testing,scalar,setReg,store,HostPort.setReg,HostPort.store,
    show R.w ≠ R.dst by decide,show R.w ≠ R.limit by decide,show R.w ≠ R.start by decide]

theorem payloadLimit (s : St) : (payloadBase s (rowRAM s)).regs R.limit = limit s := by
  simp [payloadBase,counter,header,setReg,serve,store,HostPort.setReg,HostPort.serve,HostPort.store,
    show R.limit ≠ R.dst by decide,show R.limit ≠ R.start by decide,show R.limit ≠ R.p by decide]

theorem tableWidth (s : St) : (tableBase s (payloadRAM s)).regs R.w = width s := by
  simp [tableBase,payloadBase,counter,setReg,serve,HostPort.setReg,HostPort.serve,
    show R.w ≠ R.dst by decide,show R.w ≠ R.start by decide,show R.w ≠ R.p by decide,headerWidth]

/-- The three destinations are contiguous. Every source still denotes the
original upper window at the moment its loop starts. -/
theorem stage (pre : Input s) (h : Ready s) :
    Run B.stage_rows (counter (header s) (header s).mem 0) B.before_393 (staged s) [] := by
  have room := h.room pre
  have t : tableAddr s = payloadAddr s + limit s := rfl
  have p : payloadAddr s = rowsAddr s + width s := rfl
  have lo : 9999 < rowsAddr s := by unfold rowsAddr; omega
  have r := stageRows (header s) pre.image (dst := rowsAddr s) rfl (headerWidth s) h.pos lo
    (by omega) (rowsHere s) read_length
  have b := stagePayload (payloadBase s (rowRAM s)) rfl (dst := payloadAddr s) rfl (payloadLimit s)
    h.size.1 (by omega) (by omega) (payloadHere s (by omega)) read_length
  have e := stageTable (tableBase s (payloadRAM s)) (dst := tableAddr s) rfl
    (tableWidth s) h.small (by omega) room (tableHere s (by omega)) read_length
  have toPayload := payloadSetup (header s) (rowRAM s) (rowsAddr s) (width s) rfl rfl
    (headerWidth s) (by omega)
  have toTable := tableSetup (payloadBase s (rowRAM s)) (payloadRAM s) (payloadAddr s) (limit s)
    rfl (payloadLimit s) (by omega)
  exact Run.silentThen r (Run.silentThen toPayload (Run.silentThen b (Run.silentThen toTable e)))

/-- Only the status, command, two new counts and the three copied spans
are written. In particular the plan count and plan words stay untouched. -/
theorem request_frame (s : St) (a : Nat) (status : a ≠ 75) (port : a ≠ 9999)
    (first : a ≠ 8500001) (second : a ≠ 8500002)
    (out : a < rowsAddr s ∨ tableAddr s + entries s ≤ a) : request s a = s.mem a := by
  have t : tableAddr s = payloadAddr s + limit s := rfl
  have p : payloadAddr s = rowsAddr s + width s := rfl
  rw [request,Isa.upd,ite_eq_right port,tableRAM,write_out (by rw [table,read_length]; omega),
    payloadRAM,write_out (by rw [payload,read_length]; omega),rowRAM,
    write_out (by rw [rows,read_length]; omega),header_frame s a status first second]

@[simp] theorem request_port (s : St) : request s 9999 = 37 := rfl

end FormLang.Stage2.HostedCompile.Simd
