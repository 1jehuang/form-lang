import FormLang.Architecture.ServiceResidentTransmitShape

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/- The same poll structure occurs at seven sites. Keep displacements and
register allocation parametric; some taken branches skip entire code blocks. -/
theorem Field.limit_at (w : Field) {m} (t : Text m) :
    fetch m (w.beginPC) = some (if w = .epoch then .limitDI else .limit, 5) := by
  cases w with
  | nonce => exact at_11e84d t
  | number => exact at_11e88b t
  | owner => exact at_11e8c6 t
  | tag => exact at_11e8ef t
  | value => exact at_11e91f t
  | epoch => exact at_11e965 t
  | fuel => exact at_11e9de t

theorem Field.skip_at (w : Field) {m} (t : Text m) :
    fetch m (w.beginPC+5) = some (.jmp false (w.poll-(w.beginPC+7)), 2) := by
  cases w with
  | nonce => exact at_11e852 t
  | number => exact at_11e890 t
  | owner => exact at_11e8cb t
  | tag => exact at_11e8f4 t
  | value => exact at_11e924 t
  | epoch => exact at_11e96a t
  | fuel => exact at_11e9e3 t

theorem Field.tx_at (w : Field) {m} (t : Text m) :
    fetch m (w.poll-13) = some (.testTx, 2) := by
  cases w with
  | nonce => exact at_11e858 t
  | number => exact at_11e898 t
  | owner => exact at_11e8d0 t
  | tag => exact at_11e900 t
  | value => exact at_11e930 t
  | epoch => exact at_11e970 t
  | fuel => exact at_11e9e8 t

theorem Field.emit_at (w : Field) {m} (t : Text m) :
    fetch m (w.poll-13+2) = some (.jne false (w.emit-(w.poll-9)), 2) := by
  cases w with
  | nonce => exact at_11e85a t
  | number => exact at_11e89a t
  | owner => exact at_11e8d2 t
  | tag => exact at_11e902 t
  | value => exact at_11e932 t
  | epoch => exact at_11e972 t
  | fuel => exact at_11e9ea t

theorem Field.dec_at (w : Field) {m} (t : Text m) :
    fetch m (w.poll-9) = some (if w = .epoch then .decDI else .dec, 3) := by
  cases w with
  | nonce => exact at_11e85c t
  | number => exact at_11e89c t
  | owner => exact at_11e8d4 t
  | tag => exact at_11e904 t
  | value => exact at_11e934 t
  | epoch => exact at_11e974 t
  | fuel => exact at_11e9ec t

theorem Field.empty_at (w : Field) {m} (t : Text m) :
    fetch m (w.poll-9+3) = some (.je true (w.poll-0x11e77c), 6) := by
  cases w with
  | nonce => exact at_11e85f t
  | number => exact at_11e89f t
  | owner => exact at_11e8d7 t
  | tag => exact at_11e907 t
  | value => exact at_11e937 t
  | epoch => exact at_11e977 t
  | fuel => exact at_11e9ef t

theorem Field.status_at (w : Field) {m} (t : Text m) :
    fetch m (w.poll) = some (.status, 2) := by
  cases w with
  | nonce => exact at_11e865 t
  | number => exact at_11e8a5 t
  | owner => exact at_11e8dd t
  | tag => exact at_11e90d t
  | value => exact at_11e93d t
  | epoch => exact at_11e97d t
  | fuel => exact at_11e9f5 t

theorem Field.input_at (w : Field) {m} (t : Text m) :
    fetch m (w.poll+2) = some (.input, 1) := by
  cases w with
  | nonce => exact at_11e867 t
  | number => exact at_11e8a7 t
  | owner => exact at_11e8df t
  | tag => exact at_11e90f t
  | value => exact at_11e93f t
  | epoch => exact at_11e97f t
  | fuel => exact at_11e9f7 t

theorem Field.test_at (w : Field) {m} (t : Text m) :
    fetch m (w.poll+3) = some (.testError, 2) := by
  cases w with
  | nonce => exact at_11e868 t
  | number => exact at_11e8a8 t
  | owner => exact at_11e8e0 t
  | tag => exact at_11e910 t
  | value => exact at_11e940 t
  | epoch => exact at_11e980 t
  | fuel => exact at_11e9f8 t

theorem Field.clean_at (w : Field) {m} (t : Text m) :
    fetch m (w.poll+5) = some (.je true 20, 2) := by
  cases w with
  | nonce => exact at_11e86a t
  | number => exact at_11e8aa t
  | owner => exact at_11e8e2 t
  | tag => exact at_11e912 t
  | value => exact at_11e942 t
  | epoch => exact at_11e982 t
  | fuel => exact at_11e9fa t

theorem Field.error_at (w : Field) {m} (t : Text m) :
    fetch m (w.poll+7) = some (.jmp true (w.poll+12-0x11e77c), 5) := by
  cases w with
  | nonce => exact at_11e86c t
  | number => exact at_11e8ac t
  | owner => exact at_11e8e4 t
  | tag => exact at_11e914 t
  | value => exact at_11e944 t
  | epoch => exact at_11e984 t
  | fuel => exact at_11e9fc t

#print axioms Field.limit_at
#print axioms Field.skip_at
#print axioms Field.tx_at
#print axioms Field.emit_at
#print axioms Field.dec_at
#print axioms Field.empty_at
#print axioms Field.status_at
#print axioms Field.input_at
#print axioms Field.test_at
#print axioms Field.clean_at
#print axioms Field.error_at

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
