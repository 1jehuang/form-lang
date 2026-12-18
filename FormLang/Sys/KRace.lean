import FormLang.Sys.KCarve
import FormLang.Sys.KMap
import FormLang.Sys.KReady
import FormLang.Sys.KPipe
import FormLang.Sys.Mmio

/-!
# Form-only kernel: transfer a page token between two runnable tasks

The monitor supplies zeroed registers and backs Sys words with RAM. Explicitly
initialize every shared input. All policy, checks and UART output run as Sys.
This is one serialized supervisor workload, not user context switching or a
change of the monitor's own Sv39 translation hardware. Here the carve arithmetic is instantiated in words, so a page is 512 units.
The separate native SysV interface takes bytes. No allocator payload is touched
by carve in either case. The consumer receives a mapped word index.
-/
namespace FormLang.Sys.KRace
open Isa

private def li (r n : Nat) : Stmt := .basic (.li r n)
private def seq (xs : List Stmt) : Stmt := xs.foldr .seq .skip
private def poke (a n : Nat) : Stmt := .seq (.seq (li 16 a) (li 17 n)) (.basic (.st 16 17))
private def getWord (r a : Nat) : Stmt := .seq (li 15 a) (.basic (.ld r 15))
private def put (c : Char) : Stmt := poke Mmio.UART.base c.toNat

/-- Both directions because Sys subtraction saturates. Print only failures.
Keep result registers intact until all assertions for that operation run. -/
private def expect (r n : Nat) : Stmt := seq [li 12 n,
  .basic (.sub 13 r 12), .basic (.sub 14 12 r), .basic (.add 13 13 14),
  .ifz 13 .skip (put '!')]
private def word (a n : Nat) := seq [getWord 11 a, expect 11 n]

private def reserve (n : Nat) := seq [li 0 100, li 1 101, li 2 n, li 3 102, li 4 103,
  KCarve.carve]
private def table (v : Nat) (op : Stmt) := seq [li 0 110, li 1 v, li 3 1024, li 4 1536,
  li 5 4, op]
private def pick := seq [li 0 3, li 1 12, KReady.schedule]
private def send := seq [li 0 120, li 1 2, KPipe.send]
private def receive := seq [li 0 120, li 1 2, KPipe.receive]

/-- Runtime connection: only a successful carve supplies the first page.
The next request must fail without moving the cursor or overwriting the token. -/
private def allocate := seq [poke 100 1024, poke 101 512, poke 102 0, poke 103 0,
  reserve 512, word 103 1, word 102 1024, reserve 1, word 103 0, word 102 1024,
  word 100 1536, word 101 0, put 'A']

private def mapPage := seq [getWord 2 102,
  poke 114 77, table 1 KMap.mapCode, expect 16 1, word 111 1024,
  table 4 KMap.mapCode, expect 16 0, word 114 77,
  li 2 1536, table 1 KMap.mapCode, expect 16 0, word 111 1024, put 'M']

private def produce := seq [poke 120 0, poke 121 0, poke 122 0,
  getWord 2 111, send, expect 3 1, li 2 42, send, expect 3 1,
  li 2 99, send, expect 3 0, word 120 2, put 'P']

/-- A -> blocked B -> C. Test an all-blocked pass separately after receipt. -/
private def dispatch := seq [poke 60 64, poke 67 68, poke 71 72, poke 75 64,
  poke 76 0, poke 80 0, getWord 6 120, li 7 84, .basic (.st 7 6), pick, expect 20 1, word 60 72, put 'S']

private def consume := seq [receive, expect 3 1, expect 4 1024,
  li 6 123, .basic (.st 4 6), word 1024 123,
  li 2 43, send, expect 3 1, receive, expect 3 1, expect 4 42,
  receive, expect 3 1, expect 4 43, receive, expect 3 0, word 120 0, put 'C',
  table 1 KMap.unmapCode, expect 16 1, word 111 0,
  poke 84 0, pick, expect 20 0, word 60 72, put 'I', put '\n']

def kernel : Stmt := seq [allocate,mapPage,produce,dispatch,
  .ifz 20 (put '!') consume]

end FormLang.Sys.KRace
