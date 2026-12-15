import FormLang.Sys.KResidentStreamFraming

/-!
# Streaming prediction and complete resident captures

`predict?` records the decisions of `header?` and `step?` on complete message
bodies. Its `input` is the serial stream obtained by echoing the ticket of
each predicted record, not the private u16-framed stream. `output` includes
READY, the records and NEXT of every turn, and DONE. A complete run ends at
the designated stop message. There is no claim that an IO loop checks EOF
after that message, that the host echoes faithfully, or that IO succeeds.
-/
namespace FormLang.Sys.KResident.Stream

/-- A proof-side log, not additional state retained by the predictor. -/
structure Trace where
  input : Bytes
  output : Bytes
  entries : List Entry
  after : State

def Trace.append (x y : Trace) : Trace :=
  ⟨x.input ++ y.input, x.output ++ y.output, x.entries ++ y.entries, y.after⟩

def turnTrace (h : Header) (bs : Bytes) (t : Turn) : Trace :=
  let out := t.bytes h.nonce
  ⟨bs ++ echo t.entries.length out, out, t.entries, t.after⟩

/-- Replay nonterminal batches. `none` ends at an open boundary, `some bs`
requires `bs` to be the stop message. Neither is supplied to `step?` when
predicting an earlier turn. -/
def replay? (h : Header) (s : State) (marker : Option Bytes) : List Bytes → Option Trace
  | [] =>
    match marker with
    | none => some ⟨[], [], [], s⟩
    | some bs =>
      match step? h s bs with
      | some .stop => some ⟨bs, done s.count, [], s⟩
      | _ => none
  | bs::rest =>
    match step? h s bs with
    | some (.turn t) => (replay? h t.after marker rest).map (turnTrace h bs t).append
    | _ => none

def predict? (hdr : Bytes) (batches : List Bytes) (marker : Bytes) : Option Trace := do
  let h ← header? hdr
  let x ← replay? h h.start (some marker) batches
  return { x with input := hdr ++ x.input, output := h.ready ++ x.output }

/-- Every prefix can be predicted independently. Its exact serial input,
replies and entries are preserved, and its state suffices for *any* suffix,
including a suffix that fails to parse. -/
theorem replay?_append (h : Header) (s : State) (marker : Option Bytes) (pre post : List Bytes) :
    replay? h s marker (pre ++ post) = (replay? h s none pre).bind fun x =>
      (replay? h x.after marker post).map x.append := by
  induction pre generalizing s with
  | nil =>
    simp only [List.nil_append, replay?, Option.bind_some]
    cases replay? h s marker post <;> rfl
  | cons bs pre ih =>
    simp only [List.cons_append, replay?]
    cases step? h s bs with
    | none => rfl
    | some action =>
      cases action with
      | stop => rfl
      | turn t =>
        simp only [ih]
        cases replay? h t.after none pre with
        | none => rfl
        | some x =>
          simp only [Option.map_some, Option.bind_some, Option.map_map]
          apply congrArg (fun f => Option.map f (replay? h x.after marker post))
          funext y
          simp [Trace.append]

private theorem replay?_sound {h s marker batches x}
    (ok : replay? h s (some marker) batches = some x) :
    marker = [0,0] ∧ ∃ rs, batches = rs.map Batch.bytes ∧
      Dialogue h s x.input x.output rs x.entries x.after := by
  induction batches generalizing s x with
  | nil =>
    rw [replay?] at ok
    split at ok <;> try contradiction
    rename_i read
    cases ok
    obtain rfl := step?_stop_iff.mp read
    exact ⟨rfl, [], rfl, .stop s⟩
  | cons bs rest ih =>
    rw [replay?] at ok
    split at ok <;> try contradiction
    rename_i t read
    obtain ⟨b, valid, rfl, rfl⟩ := step?_turn_iff.mp read
    obtain ⟨x, more, rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨rfl, rs, rfl, d⟩ := ih more
    refine ⟨rfl, b::rs, rfl, ?_⟩
    simpa only [Trace.append, turnTrace, echo_turn] using Dialogue.turn valid d

private theorem replay?_complete {h s input output rs es u}
    (d : Dialogue h s input output rs es u) :
    replay? h s (some [0,0]) (rs.map Batch.bytes) = some ⟨input, output, es, u⟩ := by
  induction d with
  | stop => rfl
  | turn valid _ ih =>
    have read := step?_turn_iff.mpr ⟨_, valid, rfl, rfl⟩
    simp [replay?, read, ih, Trace.append, turnTrace, echo_turn]

/-- Exact equivalence at the complete-message boundary, retaining the
header, batches, individual replies and full final state of the session. -/
theorem predict?_iff {hdr batches marker x} : predict? hdr batches marker = some x ↔
    ∃ (h : Header) (rs : List Batch), hdr = h.bytes ∧ batches = rs.map Batch.bytes ∧
      marker = [0,0] ∧ Session x.input x.output h rs x.entries x.after := by
  constructor
  · intro ok
    obtain ⟨h, read, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨x, more, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨valid, rfl⟩ := header?_iff.mp read
    obtain ⟨rfl, rs, rfl, d⟩ := replay?_sound more
    exact ⟨h, rs, rfl, rfl, rfl, .run valid d⟩
  · cases x
    dsimp only
    rintro ⟨h, rs, rfl, rfl, rfl, run⟩
    cases run with
    | run valid d =>
      have read := header?_iff.mpr ⟨valid, rfl⟩
      simp [predict?, read, replay?_complete d]

/-- The whole-capture oracle succeeds exactly on the serial streams
reconstructed by successful complete predictions, with identical output. -/
theorem oracle_iff_predict {input output} : oracle input = some output ↔
    ∃ hdr batches marker es u, predict? hdr batches marker = some ⟨input, output, es, u⟩ := by
  rw [oracle_iff]
  constructor
  · rintro ⟨h, rs, es, u, run⟩
    exact ⟨_, _, _, es, u, predict?_iff.mpr ⟨h, rs, rfl, rfl, rfl, run⟩⟩
  · rintro ⟨hdr, batches, marker, es, u, ok⟩
    obtain ⟨h, rs, _, _, _, run⟩ := predict?_iff.mp ok
    exact ⟨h, rs, es, u, run⟩

/-- Private predictor input, including each u16 prefix but no echoes. -/
def pipe (hdr : Bytes) (batches : List Bytes) (marker : Bytes) :=
  frame hdr ++ (batches ++ [marker]).flatMap frame

private theorem dialogue_sizes {h s input output rs es u}
    (d : Dialogue h s input output rs es u) :
    (∀ bs ∈ rs.map Batch.bytes ++ [[0,0]], bs.length ≤ batchLimit) ∧
    ((rs.map Batch.bytes ++ [[0,0]]).flatMap frame).length + 17 * es.length =
      input.length + 2 * (rs.length + 1) := by
  induction d with
  | stop => simp [batchLimit, frame_length]
  | @turn s b _ _ _ _ _ valid _ ih =>
    rw [List.map_cons, List.cons_append, List.forall_mem_cons]
    have read := step?_turn_iff.mpr ⟨_, valid, rfl, rfl⟩
    refine ⟨⟨step?_bounded read, ih.1⟩, ?_⟩
    have ack (e : Entry) := (e.length h.nonce).1
    have width : ((play s b).acks h.nonce).length = 17 * (play s b).entries.length := by
      simp [Turn.acks, List.length_flatMap, ack, List.map_const', List.sum_replicate_nat, Nat.mul_comm]
    simp only [List.flatMap_cons, List.length_append, frame_length, List.length_cons, width]
    omega

/-- The private pipe adds one length per message and omits one echo per
record. No accepted session exceeds the predictor's per-body limits. -/
theorem predict?_length {hdr batches marker x} (ok : predict? hdr batches marker = some x) :
    hdr.length ≤ headerLimit ∧ (∀ bs ∈ batches ++ [marker], bs.length ≤ batchLimit) ∧
    (pipe hdr batches marker).length + 17 * x.entries.length =
      x.input.length + 2 * (batches.length + 2) ∧
    x.output.length = 32 + 35 * x.entries.length + 12 * batches.length := by
  cases x
  obtain ⟨h, rs, rfl, rfl, rfl, run⟩ := predict?_iff.mp ok
  dsimp only at run ⊢
  rw [List.length_map]
  have output := run.output_length
  cases run with
  | run valid d =>
    obtain ⟨bound, width⟩ := dialogue_sizes d
    refine ⟨header?_bounded (header?_iff.mpr ⟨valid, rfl⟩), bound, ?_, output⟩
    rw [pipe, List.length_append, frame_length, List.length_append]
    omega

/-- Consecutive post-header reads. `tail` is deliberately left unread. -/
def Reads : List Bytes → Bytes → Bytes → Prop
  | [], wire, tail => wire = tail
  | bs::bodies, wire, tail =>
    ∃ rest, message? batchLimit wire = some (bs, rest) ∧ Reads bodies rest tail

private theorem reads_iff {bodies wire tail} : Reads bodies wire tail ↔
    (∀ bs ∈ bodies, bs.length ≤ batchLimit) ∧ wire = bodies.flatMap frame ++ tail := by
  induction bodies generalizing wire with
  | nil => simp [Reads]
  | cons bs bodies ih =>
    simp only [Reads, message?_iff (limit := batchLimit) (by decide), ih, List.forall_mem_cons,
      List.flatMap_cons, List.append_assoc]
    constructor
    · rintro ⟨_, ⟨one, rfl⟩, more, rfl⟩
      exact ⟨⟨one, more⟩, rfl⟩
    · rintro ⟨⟨one, more⟩, rfl⟩
      exact ⟨_, ⟨one, rfl⟩, more, rfl⟩

/-- The length guards and u16 boundaries admit precisely the encoding of
the successful prediction. This is not an EOF check on the private pipe. -/
theorem predict?_framed {hdr batches marker x} (ok : predict? hdr batches marker = some x)
    (wire tail : Bytes) :
    (∃ rest, message? headerLimit wire = some (hdr, rest) ∧ Reads (batches ++ [marker]) rest tail) ↔
      wire = pipe hdr batches marker ++ tail := by
  obtain ⟨header, bodies, _⟩ := predict?_length ok
  simp only [message?_iff (limit := headerLimit) (by decide), reads_iff, header, true_and,
    pipe, List.append_assoc]
  constructor
  · rintro ⟨_, rfl, _, rfl⟩; rfl
  · rintro rfl; exact ⟨_, rfl, bodies, rfl⟩

end FormLang.Sys.KResident.Stream
