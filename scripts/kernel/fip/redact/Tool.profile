module AppTool 670017cb5daa759b3f574a09970d8efed5ff0a43947e7f4ad693ef6732821534
proc runTool 1 -----/rwa-- fipRecv fipHeld fipLength fipPeek fipPoke fipSelf fipPost
flow runTool Plan_runTool
law confined_runTool : Admitted (Plan_runTool Vote Vote literal finish both both scalar scalar scalar scalar scalar scalar scalar scalar scalar deny deny deny deny deny deny forbid forbid forbid forbid gate0 gate0 gate1 gate2 gate3 gate0 gate2 no)
