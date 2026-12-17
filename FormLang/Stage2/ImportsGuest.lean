import FormLang.Stage2.ImportsGuestInbox
import FormLang.Stage2.ImportsGuestPrefix

/-!
# Fetched large-arena imports guest (slot 9)

* `execute` runs the shipped named resolver on every admitted input.
* `verified_execute_of_safe` lifts that execution to a verified Linux
  entry given reachable operand safety. `Native.read` decodes returned RAM.
* `Input.of_cursor`, `Reply.done_iff` and `Reply.retry_iff` connect the
  two sides of one call to the ordinary inbox semantics.
* `empty_stem_counterexample` explains why the theorem assumes an
  admitted snapshot rather than merely a list with the indicated bytes.
-/
