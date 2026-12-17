import FormLang.Architecture.ServiceResidentReclaimDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
open Dispatch.Low (put)
open Scrub.Low (byte)

/-- Live caller in the same word and translation model as Reset.args,
Reset.reload and Reset.Scan. Displacements use the *next* PC. On the
checked domains the stack and readback addresses fit without wrapping. -/
def act (o : Op) (k : Nat) (s : S) : S :=
  let x := s.cpu
  let sp := x.r RSP
  let p := s.pc + k
  match o with
  | .pointer => ⟨p,(touch x (sp+24)).set 7 (x.m.mem (sp+24))⟩
  | .count => ⟨p,x.set 6 256⟩
  | .saveAX => ⟨p,put (touch x (sp+16)) (sp+16) (x.r 0)⟩
  | .saveDX => ⟨p,put (touch x (sp+8)) (sp+8) (x.r 2)⟩
  | .call => ⟨p-0x1e06c,BootCallSite.call x p⟩
  | .mode => ⟨p,(touch x (sp+39)).set 8 (byte x (sp+39))⟩
  | .index => ⟨p,(touch x (sp+40)).set 9 (x.m.mem (sp+40))⟩
  | .ax => ⟨p,(touch x (sp+16)).set 0 (x.m.mem (sp+16))⟩
  | .dx => ⟨p,(touch x (sp+8)).set 2 (x.m.mem (sp+8))⟩
  | .jump => ⟨p+46,x⟩
  | .inc =>
    let n := x.r 9 + 1
    ⟨p,{ x.set 9 n with cf := decide (2^64 ≤ n), zf := decide (n % 2^64 = 0) }⟩
  | .limit => ⟨p,{ x with cf := decide (x.r 9 < 256), zf := decide (x.r 9 = 256) }⟩
  | .done => ⟨if x.zf then p+0x290 else p,x⟩
  | .test =>
    let a := address (x.r 9)
    ⟨p,{ touch x a with cf := false, zf := decide (x.m.mem a = 0) }⟩
  | .back => ⟨if x.zf then p-28 else p,x⟩
  | .fail => ⟨p,x.set 1 (x.r 14 % 2^32)⟩
  | .stop => ⟨p-0x334,x⟩

#print axioms act

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
