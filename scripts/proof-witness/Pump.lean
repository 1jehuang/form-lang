import FormLang.Sys.KServiceABI

open FormLang.Sys KService KServiceSession KServicePump

private def initial : State := ⟨9,5,4,⟨0,3⟩,⟨0,1⟩⟩
private def first := frame ⟨0,0,41,[1],false⟩
private def sample := drive initial [first, frame ⟨1,0,0,[2],false⟩, first,
  ⟨1,[]⟩, frame ⟨0,1,0,[255],false⟩, frame ⟨0,2,7,[2],false⟩,
  frame ⟨1,1,0,[],true⟩, frame ⟨0,3,31,[],false⟩, first, first]

#guard sample.1 == [(0,.result 42),(1,.result 255),(0,.rejected),(1,.rejected),
  (0,.invalid),(0,.result 6),(1,.cancelled),(0,.result 31)]
#guard sample.2.1 == (⟨1,0,1,⟨4,0⟩,⟨2,0⟩⟩ : State)
#guard sample.2.2.length == 2
#guard (poll sample.2.1 first).isNone
#guard (poll initial ⟨2,first.packet⟩).isNone
#guard (poll {initial with slots := 0} first).isNone
#guard (poll {initial with a := ⟨2^64-1,1⟩} (frame ⟨0,2^64-1,0,[1],false⟩)).map Prod.fst == some .rejected

open KServiceArbiter
private def busy : Mail := fun i => if i then some first.packet else some []
private def start := tick ⟨initial,false⟩ busy
#guard start.map (fun p => (p.1,p.2.1)) == some (false,.rejected)
#guard (start.bind fun p => tick p.2.2 busy).map (fun p => (p.1,p.2.1)) == some (true,.result 42)
#guard (tick ⟨{initial with aSlots := 0},false⟩ busy).map Prod.fst == some true
#guard (tick ⟨{initial with slots := 0},true⟩ busy).isNone

private def words : KServiceABI.Words := ⟨2,1,1,0,3,0,1,false⟩
private def boxes : KServiceABI.Inbox := fun i =>
  if i then some (.packet first.packet (by decide)) else some .overflow
private def over := KServiceABI.advance words boxes
#guard over == some (false,(0,0),⟨1,0,1,0,3,0,1,true⟩)
#guard (over.bind fun p => KServiceABI.advance p.2.2 boxes) ==
  some (true,(3,42),⟨0,0,0,0,3,1,0,false⟩)
#guard (KServiceABI.decode (2,42)).isNone
#guard (KServiceABI.decode (4,0)).isNone
