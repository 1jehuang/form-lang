module AppReply 6b55f4ea84db7ee30f590f1480d0c6c1c6dccb2e8bd706bbd658b2a8efaec6c6
proc runReply 1 -----/rwa-- fipHeld fipRecv fipLength fipPeek fipPoke fipDrop fipTrim fipPost
flow runReply Plan_runReply
law confined_runReply : Admitted (Plan_runReply Vote Vote literal finish both both scalar scalar scalar scalar scalar scalar scalar scalar scalar deny deny deny deny deny deny forbid forbid forbid forbid gate0 gate0 gate1 gate2 gate3 gate1 gate2 gate2 no)
