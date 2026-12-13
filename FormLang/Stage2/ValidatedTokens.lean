import FormLang.Stage2.PrefixCheck

/-! Token-level simulation. `raw n k` and its intermediate states have
one current record and k further records. No iteration depends on the
claimed count unless the input actually contains the corresponding words. -/
namespace FormLang.Stage2.Validated
open Front PrefixCheck

inductive Q where
  | args (slots operands : Nat)
  | header (slots : Nat)
  | raw (slots k : Nat)
  | one (slots k op : Nat)
  | two (slots k op a : Nat)
  | three (slots k op a b : Nat)
  | bad

def startRaw (n : Nat) : Nat → Q
  | 0 => .args n 0
  | k+1 => .raw n k

def number (v : Nat) : Q → Q
  | .args n (m+1) => .args n m
  | .header n => startRaw n v
  | .raw n k => .one n k v
  | .one n k op => .two n k op v
  | .two n k op a => .three n k op a v
  | .three n k op a b => if canonical op a b v then startRaw n k else .bad
  | _ => .bad

def beginKw (n : Nat) : Kw → Q
  | .S => .args (n+2) 0
  | .I => .args (n+2) 1
  | .W => .args (n+1) 1
  | .A => .header n
  | k => .args n k.k

def key (k : Kw) : Q → Q
  | .args (n+1) 0 => beginKw n k
  | _ => .bad

def accept : Q → List Tok → Prop
  | q, [] => q = .args 0 0
  | q, .num v :: ts => accept (number v q) ts
  | q, .kw k :: ts => accept (key k q) ts

@[simp] theorem bad (ts : List Tok) : ¬ accept .bad ts := by
  induction ts with
  | nil => simp [accept]
  | cons t ts ih => cases t <;> simpa [accept,key,number] using ih

private theorem raw_eq (n k : Nat) (ts : List Tok) :
    accept (startRaw n k) ts ↔ ∃ ws rest,
      nums (4*k) ts = some (ws,rest) ∧ records ws ∧ accept (.args n 0) rest := by
  induction k generalizing ts with
  | zero => simp [startRaw,nums,and_assoc,records]
  | succ k ih =>
    rw [Nat.mul_succ]
    match ts with
    | [] | .kw _ :: _ | .num _ :: [] | .num _ :: .kw _ :: _
    | .num _ :: .num _ :: [] | .num _ :: .num _ :: .kw _ :: _
    | .num _ :: .num _ :: .num _ :: [] | .num _ :: .num _ :: .num _ :: .kw _ :: _ =>
      simp [startRaw,accept,number,key,nums]
    | .num op :: .num a :: .num b :: .num c :: ts =>
      rw [startRaw]; simp only [accept,number,nums]
      cases h : canonical op a b c <;> cases e : nums (4*k) ts <;> simp [ih,e,records,h,and_assoc]
      rename_i p; cases p; simp [and_assoc]

private theorem scan_raw (n k : Nat) (ts : List Tok) :
    scan (n+1) (.kw .A :: .num k :: ts) = some [] ↔
      ∃ ws rest, nums (4*k) ts = some (ws,rest) ∧ records ws ∧ scan n rest = some [] := by
  rw [scan]; split <;> rename_i h <;> simp [h,and_assoc]

theorem accept_scan (n : Nat) (ts : List Tok) : accept (.args n 0) ts ↔ scan n ts = some [] := by
  induction ts using (measure List.length).wf.induction generalizing n with
  | h ts ih =>
    have next (m : Nat) (r : List Tok) (lt : r.length < ts.length) := ih r lt m
    cases n with
    | zero =>
      cases ts with
      | nil => simp [accept,scan]
      | cons t _ => cases t <;> simp [accept,scan,key,number]
    | succ n =>
      match ts with
      | .kw .A :: .num k :: ts =>
        rw [scan_raw,accept,accept,show number k (key .A (.args (n+1) 0)) = startRaw n k from rfl,raw_eq]
        apply exists_congr; intro ws; apply exists_congr; intro r
        apply and_congr_right; intro h
        obtain ⟨e,_⟩ := nums_spec _ _ _ _ h
        rw [next n r (by rw [e]; simp; omega)]
      | .kw .S :: ts | .kw .I :: .num _ :: ts | .kw .W :: .num _ :: ts
      | .kw .L :: .num _ :: .num _ :: ts | .kw .R :: .num _ :: .num _ :: ts
      | .kw .T :: .num _ :: .num _ :: ts | .kw .P :: .num _ :: .num _ :: .num _ :: ts
      | .kw .M :: .num _ :: .num _ :: .num _ :: ts | .kw .F :: ts =>
        rw [scan]; exact next _ ts (by simp <;> omega)
      | [] | .num _ :: _
      | .kw .I :: [] | .kw .I :: .kw _ :: _ | .kw .W :: [] | .kw .W :: .kw _ :: _
      | .kw .A :: [] | .kw .A :: .kw _ :: _
      | .kw .L :: [] | .kw .L :: .kw _ :: _ | .kw .L :: .num _ :: [] | .kw .L :: .num _ :: .kw _ :: _
      | .kw .R :: [] | .kw .R :: .kw _ :: _ | .kw .R :: .num _ :: [] | .kw .R :: .num _ :: .kw _ :: _
      | .kw .T :: [] | .kw .T :: .kw _ :: _ | .kw .T :: .num _ :: [] | .kw .T :: .num _ :: .kw _ :: _
      | .kw .P :: [] | .kw .P :: .kw _ :: _ | .kw .P :: .num _ :: [] | .kw .P :: .num _ :: .kw _ :: _
      | .kw .P :: .num _ :: .num _ :: [] | .kw .P :: .num _ :: .num _ :: .kw _ :: _
      | .kw .M :: [] | .kw .M :: .kw _ :: _ | .kw .M :: .num _ :: [] | .kw .M :: .num _ :: .kw _ :: _
      | .kw .M :: .num _ :: .num _ :: [] | .kw .M :: .num _ :: .num _ :: .kw _ :: _ =>
        simp [accept,scan,key,beginKw,number,Kw.k]

theorem accept_parse (cs : List Nat) : accept (.args 1 0) (lex cs) ↔ (parse cs).isSome = true := by
  rw [accept_scan,scan_eq]
  unfold parse
  cases parseN (lex cs).length (lex cs) with
  | none => simp
  | some v => obtain ⟨s,r⟩ := v; cases r <;> simp
end FormLang.Stage2.Validated
