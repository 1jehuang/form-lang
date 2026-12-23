module FpDispatch 306caf02c2836ca2665a91a26919e2ac5c02ed90cf903543f78711c4b33bf70e
proc fpDispatch 2 -----/rwadm runBad runWitness runSpin runIntruder runPing runPong
flow fpDispatch Plan_fpDispatch
module FpMain c19785676e4efd4763b7802792752cc398623234d3043d4b0c42410fb1055c49
proc scenarioStopped 5 r----/r-a-- fpAt
flow scenarioStopped Plan_scenarioStopped
proc fpMain 2 -----/rwadm fpSpawn fpSchedule scenarioStopped
flow fpMain Plan_fpMain
module AppCase 4994b20b7cfed5cdcf20940520f2ebff0569b407505dddf7bc2ba221b178bc1d
proc mapUpper 1 -----/-----
flow mapUpper Plan_mapUpper
law AppUpperChecked : AppUpperCases
proc mapLower 1 -----/-----
flow mapLower Plan_mapLower
law AppLowerChecked : AppLowerCases
proc mapRot 1 -----/-----
flow mapRot Plan_mapRot
law AppRotChecked : AppRotCases
proc mapMask 1 -----/-----
flow mapMask Plan_mapMask
law AppMaskChecked : AppMaskCases
law confined_mapUpper : Admitted (Plan_mapUpper Vote Vote literal finish both both scalar scalar scalar scalar scalar scalar scalar scalar scalar deny deny deny deny deny deny forbid forbid forbid forbid no)
law confined_mapLower : Admitted (Plan_mapLower Vote Vote literal finish both both scalar scalar scalar scalar scalar scalar scalar scalar scalar deny deny deny deny deny deny forbid forbid forbid forbid no)
law confined_mapRot : Admitted (Plan_mapRot Vote Vote literal finish both both scalar scalar scalar scalar scalar scalar scalar scalar scalar deny deny deny deny deny deny forbid forbid forbid forbid no)
law confined_mapMask : Admitted (Plan_mapMask Vote Vote literal finish both both scalar scalar scalar scalar scalar scalar scalar scalar scalar deny deny deny deny deny deny forbid forbid forbid forbid no)
module AppMisuse 8db7a82da3f909d8d3d3495657ff2bd0ef2f30071a41b91c5d761e6baf7aef02
proc runBad 1 -----/rwa-- fipHeld fipNew fipSet fipPoke fipSend fipGet fipPeek
flow runBad Plan_runBad
proc runWitness 1 -----/rwadm fipTake fipSender fipPeek fipOutput fipDrop
flow runWitness Plan_runWitness
proc runSpin 1 -----/-----
flow runSpin Plan_runSpin
proc runIntruder 1 -----/rwadm fipNew fipPoke fipOutput
flow runIntruder Plan_runIntruder
law confined_runBad : Admitted (Plan_runBad Vote Vote literal finish both both scalar scalar scalar scalar scalar scalar scalar scalar scalar deny deny deny deny deny deny forbid forbid forbid forbid gate0 gate1 gate2 gate3 gate2 gate1 gate2 no)
law confined_runWitness : Admitted (Plan_runWitness Vote Vote literal finish both both scalar scalar scalar scalar scalar scalar scalar scalar scalar deny deny deny deny deny deny forbid forbid forbid forbid gate0 gate0 gate2 gate1 gate1 no)
law confined_runSpin : Admitted (Plan_runSpin Vote Vote literal finish both both scalar scalar scalar scalar scalar scalar scalar scalar scalar deny deny deny deny deny deny forbid forbid forbid forbid no)
law confined_runIntruder : Admitted (Plan_runIntruder Vote Vote literal finish both both scalar scalar scalar scalar scalar scalar scalar scalar scalar deny deny deny deny deny deny forbid forbid forbid forbid gate1 gate3 gate1 no)
module AppPing 7edcf3ce4930628476f5fd1500a73077c8ff549a7c44f3c8ac10f07cfc030c38
proc runPing 1 -----/rwa-- fipNew fipPoke fipTake fipLength fipPeek fipSend fipDrop
flow runPing Plan_runPing
proc runPong 1 -----/rwa-- fipTake fipSend fipDrop
flow runPong Plan_runPong
law confined_runPing : Admitted (Plan_runPing Vote Vote literal finish both both scalar scalar scalar scalar scalar scalar scalar scalar scalar deny deny deny deny deny deny forbid forbid forbid forbid gate1 gate3 gate0 gate1 gate2 gate2 gate1 no)
law confined_runPong : Admitted (Plan_runPong Vote Vote literal finish both both scalar scalar scalar scalar scalar scalar scalar scalar scalar deny deny deny deny deny deny forbid forbid forbid forbid gate0 gate2 gate1 no)
