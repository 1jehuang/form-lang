module AppStage 71810d21e34a82052bd551503ee77769f073ff2a32cb9e4a3b9df2b1bc8342a7
proc runStage 1 -----/rwa-- fipHeld fipTake fipLength fipGet fipSet fipPeek fipPoke fipSelf fipSend
flow runStage Plan_runStage
law confined_runStage : Admitted (Plan_runStage Vote Vote literal finish both both scalar scalar scalar scalar scalar scalar scalar scalar scalar deny deny deny deny deny deny forbid forbid forbid forbid gate0 gate0 gate1 gate1 gate2 gate2 gate3 gate0 gate2 no)
