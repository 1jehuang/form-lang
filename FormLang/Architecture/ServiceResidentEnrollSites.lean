import FormLang.Architecture.ServiceResidentEnrollDecode
import FormLang.Architecture.ServiceResidentScrubText

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

private theorem site {m pc a n xs op k} (block : ServiceLoader.block (Prime.image m) a n = xs)
    (lo : a ≤ pc) (hi : pc+k ≤ a+n) (width : k ≤ 12)
    (fixed : ∀ tail, decode (((xs.drop (pc-a)).take k) ++ tail) = some (op,k)) :
    fetch m pc = some (op,k) := by
  obtain ⟨tail, h⟩ := ServiceResidentWipe.Scrub.window block lo hi width
  unfold fetch
  rw [h]
  exact fixed tail

local macro "project_site " b:term : tactic =>
  `(tactic| exact site $b (by decide) (by decide) (by decide) (fun _ => rfl))


theorem at_11e265 {m} (t : Text m) : fetch m 0x11e265 = some (.reserve, 7) := by
  project_site t.first

theorem at_11e26c {m} (t : Text m) : fetch m 0x11e26c = some (.address, 5) := by
  project_site t.first

theorem at_11e271 {m} (t : Text m) : fetch m 0x11e271 = some (.limit, 5) := by
  project_site t.first

theorem at_11e276 {m} (t : Text m) : fetch m 0x11e276 = some (.jmp false 17, 2) := by
  project_site t.first

theorem at_11e278 {m} (t : Text m) : fetch m 0x11e278 = some (.nop, 8) := by
  project_site t.first

theorem at_11e280 {m} (t : Text m) : fetch m 0x11e280 = some (.testRx, 2) := by
  project_site t.first

theorem at_11e282 {m} (t : Text m) : fetch m 0x11e282 = some (.jne false 27, 2) := by
  project_site t.first

theorem at_11e284 {m} (t : Text m) : fetch m 0x11e284 = some (.dec, 3) := by
  project_site t.first

theorem at_11e287 {m} (t : Text m) : fetch m 0x11e287 = some (.je false 10, 2) := by
  project_site t.first

theorem at_11e289 {m} (t : Text m) : fetch m 0x11e289 = some (.statusPort, 5) := by
  project_site t.first

theorem at_11e28e {m} (t : Text m) : fetch m 0x11e28e = some (.input, 1) := by
  project_site t.first

theorem at_11e28f {m} (t : Text m) : fetch m 0x11e28f = some (.testError, 2) := by
  project_site t.first

theorem at_11e291 {m} (t : Text m) : fetch m 0x11e291 = some (.je true 19, 2) := by
  project_site t.first

theorem at_11e293 {m} (t : Text m) : fetch m 0x11e293 = some (.clear, 2) := by
  project_site t.first

theorem at_11e295 {m} (t : Text m) : fetch m 0x11e295 = some (.release, 7) := by
  project_site t.first

theorem at_11e29c {m} (t : Text m) : fetch m 0x11e29c = some (.result, 2) := by
  project_site t.first

theorem at_11e29e {m} (t : Text m) : fetch m 0x11e29e = some (.ret, 1) := by
  project_site t.first

theorem at_11e29f {m} (t : Text m) : fetch m 0x11e29f = some (.bumpDi, 4) := by
  project_site t.first

theorem at_11e2a3 {m} (t : Text m) : fetch m 0x11e2a3 = some (.dataPort, 5) := by
  project_site t.first

theorem at_11e2a8 {m} (t : Text m) : fetch m 0x11e2a8 = some (.input, 1) := by
  project_site t.first

theorem at_11e2a9 {m} (t : Text m) : fetch m 0x11e2a9 = some (.storeDi, 3) := by
  project_site t.first

theorem at_11e2ac {m} (t : Text m) : fetch m 0x11e2ac = some (.stopDi, 5) := by
  project_site t.first

theorem at_11e2b1 {m} (t : Text m) : fetch m 0x11e2b1 = some (.cmpDi, 3) := by
  project_site t.first

theorem at_11e2b4 {m} (t : Text m) : fetch m 0x11e2b4 = some (.jne true 69, 2) := by
  project_site t.first

theorem at_11e2b6 {m} (t : Text m) : fetch m 0x11e2b6 = some (.mask, 5) := by
  project_site t.first

theorem at_11e2bb {m} (t : Text m) : fetch m 0x11e2bb = some (.saveBP, 5) := by
  project_site t.first

theorem at_11e2c0 {m} (t : Text m) : fetch m 0x11e2c0 = some (.rows, 6) := by
  project_site t.first

theorem at_11e2c6 {m} (t : Text m) : fetch m 0x11e2c6 = some (.index, 3) := by
  project_site t.first

theorem at_11e2c9 {m} (t : Text m) : fetch m 0x11e2c9 = some (.testMask, 3) := by
  project_site t.first

theorem at_11e2cc {m} (t : Text m) : fetch m 0x11e2cc = some (.je false 37, 2) := by
  project_site t.first


theorem at_11e2ce {m} (t : Text m) : fetch m 0x11e2ce = some (.bit, 4) := by
  project_site t.bank

theorem at_11e2d2 {m} (t : Text m) : fetch m 0x11e2d2 = some (.jae 57, 2) := by
  project_site t.bank

theorem at_11e2d4 {m} (t : Text m) : fetch m 0x11e2d4 = some (.address8, 4) := by
  project_site t.bank

theorem at_11e2d8 {m} (t : Text m) : fetch m 0x11e2d8 = some (.limit, 5) := by
  project_site t.bank

theorem at_11e2dd {m} (t : Text m) : fetch m 0x11e2dd = some (.jmp false 10, 2) := by
  project_site t.bank

theorem at_11e2df {m} (t : Text m) : fetch m 0x11e2df = some (.nop, 1) := by
  project_site t.bank

theorem at_11e2e0 {m} (t : Text m) : fetch m 0x11e2e0 = some (.testRx, 2) := by
  project_site t.bank

theorem at_11e2e2 {m} (t : Text m) : fetch m 0x11e2e2 = some (.jne false 97, 2) := by
  project_site t.bank

theorem at_11e2e4 {m} (t : Text m) : fetch m 0x11e2e4 = some (.dec, 3) := by
  project_site t.bank

theorem at_11e2e7 {m} (t : Text m) : fetch m 0x11e2e7 = some (.je false 10, 2) := by
  project_site t.bank

theorem at_11e2e9 {m} (t : Text m) : fetch m 0x11e2e9 = some (.statusPort, 5) := by
  project_site t.bank

theorem at_11e2ee {m} (t : Text m) : fetch m 0x11e2ee = some (.input, 1) := by
  project_site t.bank

theorem at_11e2ef {m} (t : Text m) : fetch m 0x11e2ef = some (.testError, 2) := by
  project_site t.bank

theorem at_11e2f1 {m} (t : Text m) : fetch m 0x11e2f1 = some (.je true 19, 2) := by
  project_site t.bank

theorem at_11e2f3 {m} (t : Text m) : fetch m 0x11e2f3 = some (.loadBP, 5) := by
  project_site t.bank

theorem at_11e2f8 {m} (t : Text m) : fetch m 0x11e2f8 = some (.jmp true 103, 2) := by
  project_site t.bank

theorem at_11e2fa {m} (t : Text m) : fetch m 0x11e2fa = some (.bump11, 4) := by
  project_site t.bank

theorem at_11e2fe {m} (t : Text m) : fetch m 0x11e2fe = some (.dataPort, 5) := by
  project_site t.bank

theorem at_11e303 {m} (t : Text m) : fetch m 0x11e303 = some (.input, 1) := by
  project_site t.bank

theorem at_11e304 {m} (t : Text m) : fetch m 0x11e304 = some (.store11, 4) := by
  project_site t.bank

theorem at_11e308 {m} (t : Text m) : fetch m 0x11e308 = some (.cmp11, 3) := by
  project_site t.bank

theorem at_11e30b {m} (t : Text m) : fetch m 0x11e30b = some (.jne false 86, 2) := by
  project_site t.bank

theorem at_11e30d {m} (t : Text m) : fetch m 0x11e30d = some (.next, 4) := by
  project_site t.bank

theorem at_11e311 {m} (t : Text m) : fetch m 0x11e311 = some (.stride, 4) := by
  project_site t.bank

theorem at_11e315 {m} (t : Text m) : fetch m 0x11e315 = some (.endRows, 4) := by
  project_site t.bank

theorem at_11e319 {m} (t : Text m) : fetch m 0x11e319 = some (.jne true 77, 2) := by
  project_site t.bank

theorem at_11e31b {m} (t : Text m) : fetch m 0x11e31b = some (.ready, 6) := by
  project_site t.bank

theorem at_11e321 {m} (t : Text m) : fetch m 0x11e321 = some (.limit, 5) := by
  project_site t.bank

theorem at_11e326 {m} (t : Text m) : fetch m 0x11e326 = some (.jmp false 17, 2) := by
  project_site t.bank

theorem at_11e328 {m} (t : Text m) : fetch m 0x11e328 = some (.nop, 8) := by
  project_site t.bank

theorem at_11e330 {m} (t : Text m) : fetch m 0x11e330 = some (.testTx, 2) := by
  project_site t.bank

theorem at_11e332 {m} (t : Text m) : fetch m 0x11e332 = some (.jne false 93, 2) := by
  project_site t.bank

theorem at_11e334 {m} (t : Text m) : fetch m 0x11e334 = some (.dec, 3) := by
  project_site t.bank

theorem at_11e337 {m} (t : Text m) : fetch m 0x11e337 = some (.je true 70, 2) := by
  project_site t.bank

theorem at_11e339 {m} (t : Text m) : fetch m 0x11e339 = some (.statusPort, 5) := by
  project_site t.bank

theorem at_11e33e {m} (t : Text m) : fetch m 0x11e33e = some (.input, 1) := by
  project_site t.bank

theorem at_11e33f {m} (t : Text m) : fetch m 0x11e33f = some (.testError, 2) := by
  project_site t.bank

theorem at_11e341 {m} (t : Text m) : fetch m 0x11e341 = some (.je true 19, 2) := by
  project_site t.bank

theorem at_11e343 {m} (t : Text m) : fetch m 0x11e343 = some (.jmp true 82, 2) := by
  project_site t.bank


theorem at_11e345 {m} (t : Text m) : fetch m 0x11e345 = some (.bump8, 4) := by
  project_site t.word

theorem at_11e349 {m} (t : Text m) : fetch m 0x11e349 = some (.dataPort, 5) := by
  project_site t.word

theorem at_11e34e {m} (t : Text m) : fetch m 0x11e34e = some (.input, 1) := by
  project_site t.word

theorem at_11e34f {m} (t : Text m) : fetch m 0x11e34f = some (.store8, 4) := by
  project_site t.word

theorem at_11e353 {m} (t : Text m) : fetch m 0x11e353 = some (.copy, 3) := by
  project_site t.word

theorem at_11e356 {m} (t : Text m) : fetch m 0x11e356 = some (.cmp8, 3) := by
  project_site t.word

theorem at_11e359 {m} (t : Text m) : fetch m 0x11e359 = some (.jne true 135, 6) := by
  project_site t.word

theorem at_11e35f {m} (t : Text m) : fetch m 0x11e35f = some (.end11, 4) := by
  project_site t.word

theorem at_11e363 {m} (t : Text m) : fetch m 0x11e363 = some (.limit, 5) := by
  project_site t.word

theorem at_11e368 {m} (t : Text m) : fetch m 0x11e368 = some (.jmp false 19, 2) := by
  project_site t.word

theorem at_11e36a {m} (t : Text m) : fetch m 0x11e36a = some (.nop, 6) := by
  project_site t.word

theorem at_11e370 {m} (t : Text m) : fetch m 0x11e370 = some (.testRx, 2) := by
  project_site t.word

theorem at_11e372 {m} (t : Text m) : fetch m 0x11e372 = some (.jne true 122, 2) := by
  project_site t.word

theorem at_11e374 {m} (t : Text m) : fetch m 0x11e374 = some (.dec, 3) := by
  project_site t.word

theorem at_11e377 {m} (t : Text m) : fetch m 0x11e377 = some (.je true 138, 6) := by
  project_site t.word

theorem at_11e37d {m} (t : Text m) : fetch m 0x11e37d = some (.statusPort, 5) := by
  project_site t.word

theorem at_11e382 {m} (t : Text m) : fetch m 0x11e382 = some (.input, 1) := by
  project_site t.word

theorem at_11e383 {m} (t : Text m) : fetch m 0x11e383 = some (.testError, 2) := by
  project_site t.word

theorem at_11e385 {m} (t : Text m) : fetch m 0x11e385 = some (.je true 23, 2) := by
  project_site t.word

theorem at_11e387 {m} (t : Text m) : fetch m 0x11e387 = some (.loadBP, 5) := by
  project_site t.word

theorem at_11e38c {m} (t : Text m) : fetch m 0x11e38c = some (.jmp true 254, 5) := by
  project_site t.word


theorem at_11e391 {m} (t : Text m) : fetch m 0x11e391 = some (.bump8, 4) := by
  project_site t.send

theorem at_11e395 {m} (t : Text m) : fetch m 0x11e395 = some (.dataPort, 5) := by
  project_site t.send

theorem at_11e39a {m} (t : Text m) : fetch m 0x11e39a = some (.load, 5) := by
  project_site t.send

theorem at_11e39f {m} (t : Text m) : fetch m 0x11e39f = some (.output, 1) := by
  project_site t.send

theorem at_11e3a0 {m} (t : Text m) : fetch m 0x11e3a0 = some (.cmpReady, 7) := by
  project_site t.send

theorem at_11e3a7 {m} (t : Text m) : fetch m 0x11e3a7 = some (.jne true 140, 6) := by
  project_site t.send

theorem at_11e3ad {m} (t : Text m) : fetch m 0x11e3ad = some (.echo, 6) := by
  project_site t.send

theorem at_11e3b3 {m} (t : Text m) : fetch m 0x11e3b3 = some (.limit, 5) := by
  project_site t.send

theorem at_11e3b8 {m} (t : Text m) : fetch m 0x11e3b8 = some (.jmp false 19, 2) := by
  project_site t.send

theorem at_11e3ba {m} (t : Text m) : fetch m 0x11e3ba = some (.nop, 6) := by
  project_site t.send

theorem at_11e3c0 {m} (t : Text m) : fetch m 0x11e3c0 = some (.testTx, 2) := by
  project_site t.send

theorem at_11e3c2 {m} (t : Text m) : fetch m 0x11e3c2 = some (.jne false 24, 2) := by
  project_site t.send

theorem at_11e3c4 {m} (t : Text m) : fetch m 0x11e3c4 = some (.dec, 3) := by
  project_site t.send

theorem at_11e3c7 {m} (t : Text m) : fetch m 0x11e3c7 = some (.je true 218, 6) := by
  project_site t.send

theorem at_11e3cd {m} (t : Text m) : fetch m 0x11e3cd = some (.statusPort, 5) := by
  project_site t.send

theorem at_11e3d2 {m} (t : Text m) : fetch m 0x11e3d2 = some (.input, 1) := by
  project_site t.send

theorem at_11e3d3 {m} (t : Text m) : fetch m 0x11e3d3 = some (.testError, 2) := by
  project_site t.send

theorem at_11e3d5 {m} (t : Text m) : fetch m 0x11e3d5 = some (.je true 23, 2) := by
  project_site t.send

theorem at_11e3d7 {m} (t : Text m) : fetch m 0x11e3d7 = some (.jmp true 233, 5) := by
  project_site t.send

theorem at_11e3dc {m} (t : Text m) : fetch m 0x11e3dc = some (.bump8, 4) := by
  project_site t.send

theorem at_11e3e0 {m} (t : Text m) : fetch m 0x11e3e0 = some (.dataPort, 5) := by
  project_site t.send

theorem at_11e3e5 {m} (t : Text m) : fetch m 0x11e3e5 = some (.load, 5) := by
  project_site t.send

theorem at_11e3ea {m} (t : Text m) : fetch m 0x11e3ea = some (.output, 1) := by
  project_site t.send

theorem at_11e3eb {m} (t : Text m) : fetch m 0x11e3eb = some (.cmpEcho, 7) := by
  project_site t.send

theorem at_11e3f2 {m} (t : Text m) : fetch m 0x11e3f2 = some (.jne true 65, 2) := by
  project_site t.send


theorem at_11e3f4 {m} (t : Text m) : fetch m 0x11e3f4 = some (.save13, 5) := by
  project_site t.last

theorem at_11e3f9 {m} (t : Text m) : fetch m 0x11e3f9 = some (.save14, 5) := by
  project_site t.last

theorem at_11e3fe {m} (t : Text m) : fetch m 0x11e3fe = some (.save3, 5) := by
  project_site t.last

theorem at_11e403 {m} (t : Text m) : fetch m 0x11e403 = some (.status3, 5) := by
  project_site t.last

theorem at_11e408 {m} (t : Text m) : fetch m 0x11e408 = some (.save12, 5) := by
  project_site t.last

theorem at_11e40d {m} (t : Text m) : fetch m 0x11e40d = some (.data12, 6) := by
  project_site t.last

theorem at_11e413 {m} (t : Text m) : fetch m 0x11e413 = some (.save15, 8) := by
  project_site t.last

theorem at_11e41b {m} (t : Text m) : fetch m 0x11e41b = some (.pin, 3) := by
  project_site t.last

theorem at_11e41e {m} (t : Text m) : fetch m 0x11e41e = some (.addrBP, 5) := by
  project_site t.last

theorem at_11e423 {m} (t : Text m) : fetch m 0x11e423 = some (.flag, 5) := by
  project_site t.last

#print axioms at_11e265
#print axioms at_11e26c
#print axioms at_11e271
#print axioms at_11e276
#print axioms at_11e278
#print axioms at_11e280
#print axioms at_11e282
#print axioms at_11e284
#print axioms at_11e287
#print axioms at_11e289
#print axioms at_11e28e
#print axioms at_11e28f
#print axioms at_11e291
#print axioms at_11e293
#print axioms at_11e295
#print axioms at_11e29c
#print axioms at_11e29e
#print axioms at_11e29f
#print axioms at_11e2a3
#print axioms at_11e2a8
#print axioms at_11e2a9
#print axioms at_11e2ac
#print axioms at_11e2b1
#print axioms at_11e2b4
#print axioms at_11e2b6
#print axioms at_11e2bb
#print axioms at_11e2c0
#print axioms at_11e2c6
#print axioms at_11e2c9
#print axioms at_11e2cc
#print axioms at_11e2ce
#print axioms at_11e2d2
#print axioms at_11e2d4
#print axioms at_11e2d8
#print axioms at_11e2dd
#print axioms at_11e2df
#print axioms at_11e2e0
#print axioms at_11e2e2
#print axioms at_11e2e4
#print axioms at_11e2e7
#print axioms at_11e2e9
#print axioms at_11e2ee
#print axioms at_11e2ef
#print axioms at_11e2f1
#print axioms at_11e2f3
#print axioms at_11e2f8
#print axioms at_11e2fa
#print axioms at_11e2fe
#print axioms at_11e303
#print axioms at_11e304
#print axioms at_11e308
#print axioms at_11e30b
#print axioms at_11e30d
#print axioms at_11e311
#print axioms at_11e315
#print axioms at_11e319
#print axioms at_11e31b
#print axioms at_11e321
#print axioms at_11e326
#print axioms at_11e328
#print axioms at_11e330
#print axioms at_11e332
#print axioms at_11e334
#print axioms at_11e337
#print axioms at_11e339
#print axioms at_11e33e
#print axioms at_11e33f
#print axioms at_11e341
#print axioms at_11e343
#print axioms at_11e345
#print axioms at_11e349
#print axioms at_11e34e
#print axioms at_11e34f
#print axioms at_11e353
#print axioms at_11e356
#print axioms at_11e359
#print axioms at_11e35f
#print axioms at_11e363
#print axioms at_11e368
#print axioms at_11e36a
#print axioms at_11e370
#print axioms at_11e372
#print axioms at_11e374
#print axioms at_11e377
#print axioms at_11e37d
#print axioms at_11e382
#print axioms at_11e383
#print axioms at_11e385
#print axioms at_11e387
#print axioms at_11e38c
#print axioms at_11e391
#print axioms at_11e395
#print axioms at_11e39a
#print axioms at_11e39f
#print axioms at_11e3a0
#print axioms at_11e3a7
#print axioms at_11e3ad
#print axioms at_11e3b3
#print axioms at_11e3b8
#print axioms at_11e3ba
#print axioms at_11e3c0
#print axioms at_11e3c2
#print axioms at_11e3c4
#print axioms at_11e3c7
#print axioms at_11e3cd
#print axioms at_11e3d2
#print axioms at_11e3d3
#print axioms at_11e3d5
#print axioms at_11e3d7
#print axioms at_11e3dc
#print axioms at_11e3e0
#print axioms at_11e3e5
#print axioms at_11e3ea
#print axioms at_11e3eb
#print axioms at_11e3f2
#print axioms at_11e3f4
#print axioms at_11e3f9
#print axioms at_11e3fe
#print axioms at_11e403
#print axioms at_11e408
#print axioms at_11e40d
#print axioms at_11e413
#print axioms at_11e41b
#print axioms at_11e41e
#print axioms at_11e423
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
