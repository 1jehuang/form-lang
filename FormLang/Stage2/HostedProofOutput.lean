import FormLang.Stage2.HostedProofFrame

/-! Observable reports from slot 21. A print request identifies both an
address *and* its exact contents. Its return preserves RAM. A service that
cannot complete the requested write is not a returning print. -/
namespace FormLang.Stage2.HostedProof
open SelfHost SelfHost.Stage1 ProofDriver ProofJobs

def parseFault (h : RAM) (io : Ports) (j : Job) : Fault :=
  ⟨2,j.kind,parsed h io j 524286,if j.kind = 3 then parsed h io j 524285 else 1⟩

def checkFault (h : RAM) (io : Ports) (j : Job) : Fault :=
  ⟨4,j.kind,0,if j.kind = 3 then checked h io j 524286 else 1⟩

def suffix (kind : Nat) : Cells :=
  if kind = 3 then [116,101,114,109,10]
  else if kind = 4 then [108,111,103,105,99,10]
  else [97,102,102,105,110,101,10]

structure Print (a : Nat) (w : Cells) (e : Event) : Prop where
  command : e.command = 2
  addr : e.before 9996 = a
  len : e.before 9997 = w.length
  data : At e.before a w
  after : e.after = e.before

/-- Print all three parts per name. Only the middle address advances
between declarations. The last part includes both ` by ` and the rule. -/
inductive Printed (kind : Nat) : Nat → List Cells → List Event → Prop where
  | nil {a} : Printed kind a [] []
  | cons {a name ns p q r es} : Print 12100 [99,104,101,99,107,101,100,32] p →
      Print a name q → Print 12108 ([32,98,121,32] ++ suffix kind) r →
      Printed kind (a + name.length + 1) ns es →
      Printed kind a (name :: ns) (p :: q :: r :: es)

def Reports (h : RAM) (j : Job) (a : Nat) (es : List Event) : Prop :=
  if h 79 = 1 then es = [] else Printed j.kind (a+1) j.names es

variable {h : RAM} {io : Ports} {j : Job}

theorem attempt_parse (err : precheck h io j = 2) :
    attempt h io j = some (parseFault h io j) := by simp only [attempt,err,ite_true,parseFault]

theorem attempt_frame (err : precheck h io j = 3) :
    attempt h io j = some (badFrame j) := by simp [attempt,err]

theorem attempt_check (ok : precheck h io j = 0) (err : checked h io j 524287 ≠ 1) :
    attempt h io j = some (checkFault h io j) := by simp [attempt,ok,err,checkFault]

end FormLang.Stage2.HostedProof
