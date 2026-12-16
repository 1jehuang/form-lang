import FormLang.Architecture.ServiceResidentPrimeDefs

/-! Fixed x86-64 encodings in resident_main, from the near CALL through MOV
EDI before the first port loop. Instructions are projected onto their live
outputs. Branch offsets are relative to the end of the instruction. RSP,
RAX, RCX and RDX address calculations use their actual input registers. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Prime

def add (x v bits : Nat) := (x+v) % 2^bits
def sub (x v : Nat) := (x + 2^64 - v) % 2^64

def act (op : Op) (len : Nat) (s : S) : S :=
  let t := {s with pc := s.pc + len}
  match op with
  | .call => {t with pc := t.pc+0x1dd86, sp := sub s.sp 8,
                      mem := X86.upd s.mem (sub s.sp 8) t.pc}
  | .base => {t with ax := 0x600000}
  | .nop => t
  | .first => {t with mem := X86.upd s.mem s.ax 0}
  | .bump => {t with ax := add s.ax 16 64, zf := add s.ax 16 64 == 0}
  | .second => {t with mem := X86.upd s.mem (sub s.ax 8) 0}
  | .cmpEnd => {t with zf := s.ax == 0x601000}
  | .again => {t with pc := if s.zf then t.pc else t.pc - 27}
  | .cursor => {t with mem := X86.upd s.mem 0x6001e0 124}
  | .target => {t with dx := 0x600218}
  | .zero => {t with ax := 0, zf := true}
  | .inc => {t with ax := add s.ax 1 32, zf := add s.ax 1 32 == 0}
  | .stride => {t with dx := add s.dx 32 64, zf := add s.dx 32 64 == 0}
  | .copy => {t with cx := s.ax % 2^32}
  | .mask => {t with cx := s.cx % 16, zf := s.cx % 16 == 0}
  | .lea => {t with cx := add (4*s.cx) 64 64}
  | .store => {t with mem := X86.upd s.mem (sub s.dx 32) s.cx}
  | .cmpCount => {t with zf := s.ax % 2^32 == 16}
  | .back => {t with pc := if s.zf then t.pc else t.pc - 29}
  | .greeting => {t with di := 0x1007c0}

/-- CALL stores the return word before either of the controller loops. -/
def called (s : S) := X86.upd s.mem 0x11b018 0x1003da

def clearing (s : S) (i : Nat) : S :=
  ⟨if i = 256 then 0x11e19b else 0x11e180, cleared (called s) i, 0x11b018,
   0x600000+16*i, s.cx, s.dx, s.di, if i = 0 then s.zf else i == 256⟩

def linking (s : S) (i : Nat) : S :=
  ⟨if i = 16 then 0x11e1dd else 0x11e1c0, linked (called s) i, 0x11b018,
   i, if i = 0 then s.cx else 64+4*(i%16), 0x600218+32*i, s.di, i == 0 || i == 16⟩

def finish (s : S) : S :=
  ⟨0x11e1e2, linked (called s) 16, 0x11b018, 16, 64, 0x600418, 0x1007c0, true⟩

end FormLang.Architecture.ServiceResidentWitnessElf.Prime
