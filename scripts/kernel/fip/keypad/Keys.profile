module AppKeys 3b99f7bc12bad58106a2aff7ff0ff67237e7cb7d8fce6ba29b4f88fd356bb5fe
proc runKeys 1 -----/rwa-- fipRecv fipHeld fipLength fipPeek fipPoke fipSelf fipPost
flow runKeys Plan_runKeys
law confined_runKeys : Admitted (Plan_runKeys Vote Vote literal finish both both scalar scalar scalar scalar scalar scalar scalar scalar scalar deny deny deny deny deny deny forbid forbid forbid forbid gate0 gate0 gate1 gate2 gate3 gate0 gate2 no)
