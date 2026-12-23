module AppStage 7d39e3ff431e6420d7bc34889424178c209f1bc5f9d6a57561bf444fe8f4b8ec
proc runStage 1 -----/rwa-- fipHeld fipTake fipLength fipSelf fipSend fipPoke
flow runStage Plan_runStage
law confined_runStage : Admitted (Plan_runStage Vote Vote literal finish both both scalar scalar scalar scalar scalar scalar scalar scalar scalar deny deny deny deny deny deny forbid forbid forbid forbid gate0 gate0 gate1 gate0 gate2 gate3 no)
