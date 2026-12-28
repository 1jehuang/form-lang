#!/usr/bin/env bash
# Internal stage of kernel/build.sh, never a separate publisher. The caller
# authenticates this script, the manifest, Form and the machine checker both
# before and after the build. Never generate a new review pin here.
set -euo pipefail
export LC_ALL=C
umask 077
[[ $# == 1 && -f $1/form-kernel.elf ]] || exit 2
out=$(cd -- "$1" && pwd)
here=$(cd -- "$(dirname -- "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
work=$out/launcher
mkdir "$work" "$work/src" "$work/q" "$work/q/machine"
cd "$work"
fail() { echo "Form launcher: $*" >&2; exit 1; }
cp "$root/form" "$out/form-kernel.elf" "$here/launcher.sha256" .
cp "$here"/../machine/{*.form,*.awk,check.sh} q/machine/
# One closed, flat import namespace. No unlisted checkout file can shadow
# a proof, a layout, an executable root or a generated quotation.
while read -r digest path; do
    name=${path##*/}
    [[ $digest =~ ^[0-9a-f]{64}$ && ! -e src/$name ]] || fail "ambiguous input $path"
    cp -- "$root/$path" "src/$name"
    printf '%s  src/%s\n' "$digest" "$name"
done <launcher.sha256 >snapshot.sha256
check_inputs() {
    local host machine copy
    host=$(sha256sum -- form)
    if ! cmp -s "$root/bootstrap/form.sha256" <(printf '%s\n' "$host") &&
       ! cmp -s "$root/bootstrap/form.sha256" <(printf '%s\n' "${host%% *}"); then
        fail 'unreviewed compiler'
    fi
    cmp form "$root/form"
    cmp launcher.sha256 "$here/launcher.sha256"
    sha256sum --strict --check --status snapshot.sha256 || fail 'changed staged sources'
    (cd "$root" && sha256sum --strict --check --status "$work/launcher.sha256") || fail 'changed checkout'
    machine=$(cd "$here/../machine" && sha256sum -- *.form *.awk check.sh | sha256sum)
    copy=$(cd q/machine && sha256sum -- *.form *.awk check.sh | sha256sum)
    [[ $copy == "$machine" ]] || fail 'machine checker changed'
    cmp form-kernel.elf "$out/form-kernel.elf"
}
check_inputs

receipt() {
    grep -Fxq "checked $2 by term" "$1.log" || fail "missing $1: $2"
}
prove() {
    local module=$1 p
    shift
    if ! ./form --check "src/$module.form" >"$module.log" 2>&1; then
        tail -8 "$module.log" >&2
        fail "$module rejected"
    fi
    for p in "$@"; do receipt "$module" "$p"; done
}
# The model of the service premises is built from a quotient, so its roots may
# use Quot.sound and nothing else. No theorem about the launcher uses this gate.
prove_model() {
    local module=$1 p
    shift
    prove "$module"
    for p in "$@"; do
        grep -Fxq "checked $p by term axioms: Quot.sound" "$module.log" || fail "missing $module: $p"
    done
}
# Separate roots keep each job below the native parser's aggregate limit.
# The guest dependencies are the same pinned plans used by Architecture.
prove IngressRead IngressReadChecked
prove IngressLaw IngressIssueChecked IngressExcludeChecked IngressDescriptorChecked IngressHandleChecked IngressRouteChecked
# Dedicated worker: check the composed direct path on these same launcher
# plans. SoloBoot applies the independent peer proof at the SoloJoin cut.
# Unlike program and prepare, the parser's v2 cuts are inline, not imports.
# Quote their actual bodies with fixed positional headers, never a fixture.
startup() { awk -f src/solo-cuts.awk src/BanksProfile.form; }
(set -o noclobber; startup >src/SoloSelectCuts.form) || fail 'ambiguous or changed startup cuts'
prove SoloSelect ssMain ssParse ssFile ssPair ssSelect ssSingle ssWordDistinct ssReselect \
    ssStepChecked ssPreserved ssFirstChecked soloSelectChecked
prove SoloOption soFlow soRun soDispatch soTasks soCpus soVolume soFeed soloOptionChecked
prove SoloJoin srWordLiterals srOrdinary srDirect srProgramChecked srChildChecked srLaunchChecked \
    soloRouteChecked sjChild sjLaunch sjProgram soloBootCoreChecked soloJoinChecked
prove SoloBoot soloLayoutChecked soloSetupChecked soloBootCoreChecked soloPeerChecked soloBootChecked
prove SoloBootPolicy soloNoScratch soloBootPolicyChecked
prove SoloPipe spOpened spTaken spPolled spFed spRefused spRouted spHistory soloPipeChecked spAccepted spOne
# Concrete private grant stores, including unaligned bases and address wrap.
# This path uses no quotient, including in the guard against TCP fallthrough.
prove OctetStoreCheck osLittleEndian osOffsets osW64Hit osWritten osShared osSpare osW64Apart osW64Back \
    osCross osShifted osWrap
prove OctetPipe osRawCollision ogReadBack ogWidth ogOutside ogPublished ogSeparate ogKeep \
    ofStartAt ofCollision ofAway ogFrameRead ogStable ogDistinct ogSites ogStored ogOpened ogReadResult \
    ogTaken ogFed ogIssued ogSuccess ogRefused ogRouted ogHistory octetPipeChecked ogOne ogInstall
printf 'Form: checked dedicated KVM selector, options, route, boot, policy and byte-backed private pipe histories\n'
prove LaunchCutScratch lcScratchChecked
prove HandoffContextSave HCPublishChecked HCSaveChecked
prove HandoffContext HCQueueChecked HCRestoreChecked HCActiveChecked HCContextChecked
prove BankFrame bfMount bfMounted bfInstall bfSeparate bfPrivateMapped bfNoPeer bfNoImage \
    bfArchiveReadOnly bfTraces bfLowReadOnly bfBootMapped bfNoCode bfCodeTrace
prove BankSwap bswExchangeChecked
prove BankSwapTrace bswExactTrace
prove BankDataTrace bdtMailbox bdtTwoRun
prove BankService bankService bsGuardedCut
prove BankServiceData bdtTwoRun bsMailboxLeaf
prove BankServicePump bsPumpTwoRun bsPumpLeaf
prove BankServiceQuantum BQQuantumChecked BQRequiredChecked bqRearm bqStay bsQuantumLeaf
prove BankServiceRotate brNextPair brRetirePair bankRotatePair bankTurnPair
prove BankServiceDrain bdUnrolls bankDrainPair bankTurnDrained
prove BankServiceSwitch bankResetPair bankExchangePair bankTurnSwitched
prove BankServiceTurned bankTurnFits
prove BankServiceJoin bankBurstTurn
prove BankServiceWords bxRead bxKnown bxStore bxAgree bxOther bxHere bxField bxOwner
prove BankServiceState byRead byArmed byOwner byStore byTurn
prove BankServiceFlat bxFlat
prove BankSeen bwRead bwSure bwSeed bwTurn bwPort
prove BankBurstState bankBurstState
prove BankBaseHold bbStoreWords bbStore bbField bbCall bbFrame bbLeft bbRight
prove BankBaseRest bbMounted bbRest
prove BankTurnState BZOffsets bvRelease bankClosePair bankReleasePair bankRecordKeeps btStatus bankInfoPair bankStatusPair bankPublicWords bzPump bzFinish bzPublic bzTurn bankTurnState
prove BankBurstRuns bankBurstRuns bankBurstWorld
prove BankStep bankFlushStep bankCloseStep bankTakeStep bankBytesStep
prove BankSidePump bankSidePump bankSidePumpRoot
prove BankSideRuns bgStreamSlot bgPlainStore bgSends bgCloses bgSidePrivate bankSidePort
prove BankDataPrivate bhLoop bhCopy bankDataPrivate bankMail
prove BankVolumePrivate bvcServe bankVolumePrivate
prove BankDiskRuns bdkKeep bdkWeak bdkOpen bdkUse bankDiskPrivate bankDiskRoot bankDiskVolume
prove BankStart bkoThen bkoLift bankStartFlow bankStartStay bankStartPrivate bankStartRoot
prove BankPublish bkoCall bankPublishFlow bankPublishStay bankPublishPrivate bankPublishRoot
prove BankEngineRuns bankSumPrivate bankSumDigest bankEngineWorld bankEnginePrivate bankEngineVolume
prove BankRequestRuns bhRoute bhRequestPrivate bankRequestPort
prove BankAnswer baBind baCopy baMailbox
prove BankAnswerRequest bankAnswerRoot
prove BankAnswerPeer baEqual bankPeerRoot
# A well-formed request is answered, and a running account keeps its queues open.
prove BankAcceptCopyRoot apCopyRoot
prove BankAcceptMailboxRoot apMailboxRoot
prove BankAcceptPortRoot apTakeRoot apBytesRoot
prove BankAcceptPump apPump apPumpRoot
prove BankAcceptPutRoot apPutRoot
prove BankAcceptVolumeRoot apVolumeRoot
prove BankAcceptRoot apKeep bankAcceptRoot
prove BankAcceptPeer bankAcceptPeerRoot
prove BankAcceptInitA alStartA alInitA
prove BankAcceptInitB alStartB alInitB
prove BankAcceptKeep alPut alPolled alGot alAsk alTake
prove BankAcceptKeepCount alBytes
prove BankAcceptPin alCycleOpen
prove BankAcceptOther alPeerHolds
prove BankAcceptBoth alPumpAHolds alPumpBHolds
prove BankAcceptPeerRun alPeerRunRoot
prove BankAcceptPeerDead alPeerDeadRoot
prove BankAcceptOwn alOwnRoot
prove BankAcceptMemoryA alPumpAOpen
prove BankAcceptMemoryB alPumpBOpen
prove ModelAccept mdAsk
# The guest's own plans keep each request inside the bounds asked for above.
prove GuestVolumeLaw guestVolumeRequest guestVolumeBounded
prove GuestRecordLaw guestFieldsRecord guestRecordSent
prove GuestOpLaw guestMapOp guestMountOp guestFinishOp guestSyncOp
prove GuestRouteRecord guestRouteRecord
prove GuestBytesRecord guestBytesRecord
prove_model ModelVolumeRoute mdRouteRecord
prove GuestMessageLaw guestMessageSent
prove GuestRowLaw guestRowBounded
prove GuestOutputLaw guestOutputBounded
prove GuestPipeLaw guestPipeBounded guestPipeClip
prove GuestTagLaw guestTagAllowed
prove GuestSendLaw guestTagValid guestSendAccepted
prove_model ModelTag mdProbe mdTag
receipt ModelTag mdPassOne
receipt ModelTag mdPassTwo
prove_model ModelSend mdSend
prove GuestPipeAccepted guestPipeAccepted
prove GuestOutputAccepted guestOutputAccepted
prove BankSeedState bsdArm bsdHalt bsdFilled bsdChecked bankSeedPair
prove BankTurnService bsWorldLift bsExitLift baKnown bgRestLift bankTurnService
# One concrete world meets every premise of bankTurnService at once.
prove ModelAny mdRunHead mdAny
prove_model ModelExit mdRootQuiet mdDiagQuiet mdClockInputs mdDebugInputs mdExitLoads mdExitFits
receipt ModelExit mdPreIn
receipt ModelExit mdPreOut
receipt ModelExit mdOwnLoad
receipt ModelExit mdArmedKnown
prove_model ModelBurstFits mdBurstFits
prove_model ModelSeedFits mdSeedFits
prove_model ModelPumpFits mdPumpFits mdSideFits
prove_model ModelPumpOpen mdPumpOpen
prove_model ModelAskFits mdAskFits
prove_model ModelLeftFits mdLeftFits
prove_model ModelRightFits mdRightFits
prove_model ModelKeepFits mdKeepFits
prove_model ModelRefuseFits mdRefuseFits
prove ModelRest mdKnownA mdKnownB mdRest
prove ModelService mdServiceWorld
prove_model ModelFacts mdFacts
prove_model ModelStart mdStarted mdHidden
prove ModelApply mdApply
# Another meets the premises of bankEngineVolume, with different descriptors.
prove_model ModelDiskVolume mdkStart mdkFinish mdkWorld mdkVolume
prove_model ModelDiskFacts mdkPairs mdkFacts
prove BankEndState beClose beEnd bankInputPair beSelectPair bankEndPair
prove BankPumpState bpFlush bpFinish bpCycle bpPump bankFlushPair bpQueuePair bankCyclePair bankAccountPair bankPumpPair bankEndPumpPair
prove BankLive blFrozenStep blNoRestore blInduct bankLiveRuns bankLiveSuffix
prove BankLiveReset bankLiveReset
prove BankNeutral bnPost bnNoCarry
prove BankLiveSwap bankLiveExchange
prove BankLiveQuantum blqStops blqLift bankQuantumRuns blqSpent blqNoDouble blqPair
prove BankConfined bankConfinedRuns
prove BankPlaced bankMappedParts bankPlacedRuns
prove BankMountHold bmPublish bmMountPlan bankMountHeld
prove VaultOpening OpenResumeChecked VaultOpeningChecked
prove BankCold bcVia bcStop bcWindow bcLedger bankColdChecked
prove LaunchCheckPeerBoot smpPrefixChecked smpCreateChecked
prove PeerReceipt PeerBirthChildChecked PeerBirthParentChecked
prove PeerLaw PeerSelectionChecked
prove LaunchRamLaw lrExtraChecked
prove LaunchRamDispatch lrPolicyChecked
# The two-tenant service and launcher keep the serving state, including the time-slice check before each switch.
# These roots meet through named premises. No single checked term joins them.
prove BankAcceptBootedDone apBootedDone
prove BankAcceptCalmServedMet apCalmServedMet
prove BankAcceptCalmService apCalmService
prove BankAcceptCountMet apCountMet
prove BankAcceptDiskReal apDiskAt apDiskReal
prove BankAcceptEmitServe apEmitServe
prove BankAcceptEnteredDone apEnteredDone
prove BankAcceptEntryServe apEntryServe
prove BankAcceptEntryServeMet apEntryServeMet
prove BankAcceptForkedDone apForkedDone
prove BankAcceptFrameServe apFramedHolds apLoopCalls
prove BankAcceptHandlerLasts apHandlerLasts
prove BankAcceptHandlerOnce apHandlerOnce
prove BankAcceptHoldRelease apHoldRelease
prove BankAcceptHostFactsDone apHostFactsMet
prove BankAcceptHostLoopMet apHostLoopMet
prove BankAcceptHostRunMet apHostRunMet
prove BankAcceptHostServed apHostServed
prove BankAcceptHostServedMet apHostServedMet
prove BankAcceptIntoPump apIntoPump
prove BankAcceptJointTurn apJointTurn
prove BankAcceptKeptPumpMet apKeptPumpMet
prove BankAcceptLauncherPlain apLauncherPlain
prove BankAcceptLauncherWithMet apLauncherWithMet
prove BankAcceptLeafSegAMet apLeafSegAMet
prove BankAcceptLeafSegBMet apLeafSegBMet
prove BankAcceptLeafServe apKeepsSays apDebugServe apClockServe
prove BankAcceptLeafStopMet apLeafStopMet
prove BankAcceptLeafToAMet apLeafToAMet
prove BankAcceptLeafToBMet apLeafToBMet
prove BankAcceptLoopRealHost apLoopRealHost
prove BankAcceptLoopRealHostMet apLoopRealHostMet
prove BankAcceptLoopSixClocked apLoopSixClocked
prove BankAcceptLoopSixCount apLoopSixCount
prove BankAcceptLoopSixDebug apLoopSixDebug
prove BankAcceptLoopSixEmit apLoopSixEmit
prove BankAcceptLoopSixStatus apLoopSixStatus
prove BankAcceptLoopSixTake apLoopSixTake
prove BankAcceptLoopWordsMet apLoopWordsMet
prove BankAcceptMappedDone apMappedDone
prove BankAcceptMarkBitsMet apMarkBitsMet
prove BankAcceptMetClockServe apClockServeMet
prove BankAcceptMetCountServe apCountServeMet
prove BankAcceptMetDebugServe apDebugServeMet
prove BankAcceptMetEmitServe apEmitServeMet
prove BankAcceptMetFramedHolds apFramedHoldsMet
prove BankAcceptMetFramedSays apFramedSaysMet
prove BankAcceptMetLoopCalm apLoopCalmMet
prove BankAcceptMetReadServe apReadServeMet
prove BankAcceptMetSpareServe apSpareServeMet
prove BankAcceptMetStatusServe apStatusServeMet
prove BankAcceptOpenedDone apOpenedDone
prove BankAcceptOutMet apOutMet
prove BankAcceptOwnWith alOwnWith
prove BankAcceptPairPump apPairPump
prove BankAcceptPlainClosesDAMet apPlainClosesDAMet
prove BankAcceptPlainClosesDBMet apPlainClosesDBMet
prove BankAcceptPlainHostDone apPlainHostMet
prove BankAcceptPlainPumpMet apPlainPumpMet
prove BankAcceptPlainWritesDAMet apPlainWritesDAMet
prove BankAcceptPlainWritesDBMet apPlainWritesDBMet
prove BankAcceptPlainWritesRAMet apPlainWritesRAMet
prove BankAcceptPlainWritesRBMet apPlainWritesRBMet
prove BankAcceptPumpClosesDAMet apPumpClosesDAMet
prove BankAcceptPumpClosesDBMet apPumpClosesDBMet
prove BankAcceptPumpWritesDAMet apPumpWritesDAMet
prove BankAcceptPumpWritesDBMet apPumpWritesDBMet
prove BankAcceptPumpWritesRAMet apPumpWritesRAMet
prove BankAcceptPumpWritesRBMet apPumpWritesRBMet
prove BankAcceptReadServe apReadServe
prove BankAcceptRealWhole apRealWhole
prove BankAcceptRealWholeDone apRealWholeMet
prove BankAcceptRefuseMet apRefuseMet
prove BankAcceptRestPumpMet apRestPumpMet
prove BankAcceptRetireHeldMet apRetireHeldMet
prove BankAcceptRetirePairMet apRetirePairMet
prove BankAcceptRotateJointMet apRotateJointMet
prove BankAcceptRotatePairMet apRotatePairMet
prove BankAcceptRoundFactsDone apRoundFactsMet
prove BankAcceptSealMet apPairSealMet
prove BankAcceptServeDriveMet apServeDriveMet
prove BankAcceptServeFacts apServeFacts
prove BankAcceptServeHost apServeHost
prove BankAcceptServeKept apServeKept
prove BankAcceptServeLoop apServeLoop
prove BankAcceptServeMoveMet apServeMoveMet
prove BankAcceptServePlain apServePlain
prove BankAcceptServeReal apServeReal
prove BankAcceptServeRealMet apServeRealMet
prove BankAcceptServeRound apServeRound
prove BankAcceptServeRoundMet apServeRoundMet
prove BankAcceptServeSeedMet apServeSeedMet
prove BankAcceptServeStart apServeStart
prove BankAcceptServeTurn apServeTurn
prove BankAcceptServeWithMet apServeWithMet
prove BankAcceptServedPlain apServedPlain
prove BankAcceptServedWholeMet apServedWholeMet
prove BankAcceptServedWithDone apServedWithMet
prove BankAcceptServiceMet apServiceMet
prove BankAcceptSliceFacts apTurnFacts
prove BankAcceptStartOpened apStartOpened
prove BankAcceptStatusServe apStatusServe apCountServe
prove BankAcceptSwapCalmMet apSwapCalmMet
prove BankAcceptTapeServe apTapeServe
prove BankAcceptTurnCleanMet apTurnCleanMet
prove BankAcceptTurnDrainMet apTurnDrainMet
prove BankAcceptTurnFactsDone apTurnFactsMet
prove BankAcceptTurnPumpMet apTurnPumpMet
prove BankAcceptTurnRealMet apTurnRealMet
prove BankAcceptTurnReleaseMet apTurnReleaseMet
prove BankAcceptTurnResetMet apTurnResetMet
prove BankAcceptTurnSealMet apTurnSealMet
prove BankAcceptTurnStatusMet apTurnStatusMet
prove BankAcceptTurnStoresMet apTurnStoresMet
prove BankAcceptTurnSwapMet apTurnSwapMet
prove BankAcceptTurnSwitchMet apTurnSwitchMet
prove BankAcceptWholeMet apWholeMet
prove BankOnceAct bkBdtAction
prove BankOnceActBytes bkActBytes
prove BankOnceActClose bkActClose
prove BankOnceActCycle bkActCycle
prove BankOnceActFinish bkActFinish
prove BankOnceActFlush bkActFlush
prove BankOnceActInfo bkActInfo
prove BankOnceActPut bkActPut
prove BankOnceActTake bkActTake
prove BankOnceBankBurst bkBankBurst
prove BankOnceBankClock bkBankClock
prove BankOnceBankCommand bkBankCommand
prove BankOnceBankData bkBankData
prove BankOnceBankDebug bkBankDebug
prove BankOnceBankDrain bkBankDrain
prove BankOnceBankDrain_again bkBankDrain_again
prove BankOnceBankExchange bkBankExchange
prove BankOnceBankExit bkBankExit
prove BankOnceBankNext bkBankNext
prove BankOnceBankQuantum bkBankQuantum
prove BankOnceBankRequest bkBankRequest
prove BankOnceBankReset bkBankReset
prove BankOnceBankRetire bkBankRetire
prove BankOnceBankRotate bkBankRotate
prove BankOnceBankSeed bkBankSeed
prove BankOnceBankVolume bkBankVolume
prove BankOnceBankVolumeClose bkBankVolumeClose
prove BankOnceBase bkPure bkThen
prove BankOnceBdDrain bkBdDrain
prove BankOnceBdStart bkBdStart
prove BankOnceBdStep bkBdStep
prove BankOnceBdtCopy bkBdtCopy
prove BankOnceBdtDispatch bkBdtDispatch
prove BankOnceBdtLoad bkBdtLoad
prove BankOnceBdtWrite bkBdtWrite
prove BankOnceBeClose bkBeClose
prove BankOnceBeEnd bkBeEnd
prove BankOnceBhRequest bkBhRequest
prove BankOnceBpAccount bkBpAccount
prove BankOnceBpCycle bkBpCycle
prove BankOnceBpFinish bkBpFinish
prove BankOnceBpFlush bkBpFlush
prove BankOnceBpPump bkBpPump
prove BankOnceBqAction bkBqAction
prove BankOnceBrNext bkBrNext
prove BankOnceBrRetire bkBrRetire
prove BankOnceBrRotate bkBrRotate
prove BankOnceBsBurst bkBsBurst
prove BankOnceBsClock bkBsClock
prove BankOnceBsDebug bkBsDebug
prove BankOnceBsExit bkBsExit
prove BankOnceBsGet bkBsGet
prove BankOnceBsPut bkBsPut
prove BankOnceBsdSeed bkBsdSeed
prove BankOnceBtInfo bkBtInfo
prove BankOnceBtStatus bkBtStatus
prove BankOnceBvClose bkBvClose
prove BankOnceBvRelease bkBvRelease
prove BankOnceBvcRun bkBvcRun
prove BankOnceBwExchange bkBwExchange
prove BankOnceBwReset bkBwReset
prove BankOnceBzFinish bkBzFinish
prove BankOnceBzPump bkBzPump
prove BankOnceBzTurn bkBzTurn
prove BankOnceCell bkBxGet bkBxPut
prove BankOncePortBytes bkPortBytes
prove BankOncePortClose bkPortClose
prove BankOncePortCopy bkPortCopy
prove BankOncePortCopy_again bkPortCopy_again
prove BankOncePortCount bkPortCount
prove BankOncePortCycle bkPortCycle
prove BankOncePortEmit bkPortEmit
prove BankOncePortEnd bkPortEnd
prove BankOncePortFinish bkPortFinish
prove BankOncePortFlush bkPortFlush
prove BankOncePortInfo bkPortInfo
prove BankOncePortPump bkPortPump
prove BankOncePortPut bkPortPut
prove BankOncePortRead bkPortRead
prove BankOncePortSelect bkPortSelect
prove BankOncePortStatus bkPortStatus
prove BankOncePortTake bkPortTake
prove BankOnceReqCopy bkReqCopy
prove BankOnceSame bkSamePure bkSameThen bkSameTest bkUnrolls
prove BankOnceTurnDrain bkTurnDrain
prove BankOnceVolClose bkVolClose
prove BankPairPortClose bkPairPortClose
prove BankPairPortCycle bkPairPortCycle
prove BankPairPortFinish bkPairPortFinish
prove BankPairPortFlush bkPairPortFlush
prove_model ModelOnceAction mdOnceAction
prove_model ModelOnceBytes mdOnceBytes
prove_model ModelOnceClose mdOnceClose
prove_model ModelOnceCopy2 mdOnceCopy2
prove_model ModelOnceCycle mdOnceCycle
prove_model ModelOnceDrain mdOnceDrain
prove_model ModelOnceEnded mdOnceEnded
prove_model ModelOnceExit mdOnceExit
prove_model ModelOnceFinish mdOnceFinish
prove_model ModelOnceFlush mdOnceFlush
prove_model ModelOnceInfo mdOnceInfo
prove_model ModelOncePrim mdOnceEq mdOnceLt
receipt ModelOncePrim mdOnceLoad
receipt ModelOncePrim mdOnceSave
receipt ModelOncePrim mdOnceCall
receipt ModelOncePrim mdOnceDisk
receipt ModelOncePrim mdOnceStop
receipt ModelOncePrim mdOnceCopy
receipt ModelOncePrim mdOnceMap
receipt ModelOncePrim mdOnceSegs
receipt ModelOncePrim mdOncePoint
receipt ModelOncePrim mdOnceOne
receipt ModelOncePrim mdOnceControl
# Why the switch may not assume alike reads at every state offset.
prove BankWordsAll bankWordsAll
# The failed-word premises hold together where addition wraps.
prove_model ModelFailedMask mwStore mwStart mwRead mwHidden
prove ModelFailedMask mwMaskNext mwOnesWrap mwOnesNoMask
prove_model ModelOncePump mdOncePump
prove_model ModelOncePut mdOncePut
prove_model ModelOnceRequest mdOnceRequest
prove_model ModelOnceSeed mdOnceSeed
prove_model ModelOnceTake mdOnceTake
prove_model ModelOnceTurn mdOnceTurn
prove ModelOnceWhole mdOnceWhole
# Malformed requests may differ between the runs, and overlapping words are
# neither the same nor apart.
prove BankBadEnv bmEnv
prove BankBadOld bmOldLeft
prove BankBadServed bmServed
prove BankBadServe bmServe
prove BankBadService bmService
prove BankBadPoint bmPoint
prove BankBadWhole bmWhole
prove BankBadPrim bmPrim
prove BankLapWrap bqWrapSwap bqWrapOff bqWrapWord bqWrapPlace
prove BankLapRing bqRingAll
prove ModelBadShape mbShape mbOldFails mbApart
prove_model ModelLapBytes lpBytes lpBytesFar
receipt ModelLapBytes lpBytesOld
prove_model ModelLapPlace rgLays rgLaid rgKeptA rgKeptB
prove ModelLapWide mlCover mlWord mlSum mlPlace
# Four altered ring statements, each shown to be false.
prove ModelLapFalse mzBase mzWide mzHead
prove ModelLapPast myFalse
prove ModelLapAbove kyAbove
# Six altered service premises, none of which implies the original.
prove ModelCalmApart kzOneState kzNoServe kzWrongBase kzClosed kzSwapped kzWindow

# The independently pinned manifest, not the file being compiled, supplies
# the profile digest. Module order is identical for compilation and link.
contract=970b681d0da2cbb64ed8efd6a24484750f84bbfe1a1ef6f26d49f2b9436f2700
profile=$(awk '$2=="src/BanksProfile.form" {print $1}' snapshot.sha256)
mapfile -t modules < <(awk '$1=="module" {print $2}' src/BanksProfile.form)
[[ $profile =~ ^[0-9a-f]{64}$ && ${#modules[@]} == 48 ]] || fail 'bad profile'
[[ ${modules[0]} == RunHost && -f src/RunHost.form ]] || fail 'missing launcher root'
mkdir assembly
if ! ./form --assembly-set --architecture "2:$profile:$contract ${modules[*]}" src/RunHost.form assembly >Banks.log 2>&1; then
    tail -8 Banks.log >&2
    fail 'launcher profile rejected'
fi
sed -n '/^target=x86-64-system /,$p' Banks.log >form-kernel.host.work
[[ -s form-kernel.host.work ]] || fail 'missing host work report'
objects=()
for m in "${modules[@]}"; do
    mv -T "assembly/$m.s" "$m.s"
    as --64 -o "$m.o" "$m.s"
    case $m in
        SealHost|PackHost)
            label=${m%Host}
            objcopy --redefine-sym "_start=${label,,}Start" "$m.o" "${m}Lib.o"
            objects+=("${m}Lib.o") ;;
        *) objects+=("$m.o") ;;
    esac
done
rmdir assembly
awk '$1=="module" {m=$2}
     $1=="proc" {print m,"ArchProc_"$2; print m,"ArchLocal_"$2}
     $1=="law" {print m,"ArchLaw_"$2}
     $1=="flow" {print m,"ArchFlow_"$2}
     $1=="cut" {print m,"ArchFlow_"$2"_"$3}' src/BanksProfile.form >required
# Consume each receipt once. Three hosts prove launchStatLayout separately.
awk 'NR==FNR {available[$0]++; next}
     --available["checked " $2 " by term"] < 0 {print "missing",$1,$2; exit 1}' \
    Banks.log required >&2 || fail 'missing profile receipt'
ld --fatal-warnings -z noexecstack -o seal SealHost.o Seal.o PeerSites.o
ld --fatal-warnings -z noexecstack -o pack PackHost.o Pack.o ImageSource.o
# Inert, immutable guest reference. No second supervisor or executable mapping.
ld -r -b binary -o reference.o form-kernel.elf
objcopy --rename-section .data=.rodata,alloc,load,readonly,data,contents \
    --redefine-sym _binary_form_kernel_elf_start=bankReferenceBytes \
    --redefine-sym _binary_form_kernel_elf_end=bankReferenceEnd \
    --redefine-sym _binary_form_kernel_elf_size=bankReferenceSize reference.o reviewed.o
ld --fatal-warnings -z noexecstack -o form-kernel "${objects[@]}" reviewed.o
sha256sum -- form-kernel form-kernel.elf seal pack form-kernel.host.work >products.sha256

bash src/quote-launcher.sh
TMPDIR=$work bash q/machine/check.sh "$work/form" linux "$work/seal" Seal,PeerSites "$work/pack" Pack,ImageSource \
    "$work/form-kernel" "$(<roots)" 2>&1 | tee coverage
grep -Fxq "$work/seal: 9 procedures, 304 rows, 4559 generated bytes, 46 assembly bytes" coverage
grep -Fxq "$work/pack: 14 procedures, 325 rows, 4489 generated bytes, 103 assembly bytes" coverage
grep -Fxq "$work/form-kernel: 182 procedures, 5091 rows, 73698 generated bytes, 345 assembly bytes" coverage
grep -Fxq 'Form: checked 5720 linked machine propositions' coverage

for file in form-kernel form-kernel.elf seal pack; do
    od -An -v -tx1 "$file" >"$file.hex"
    nm -n "$file" >"$file.nm"
done
sources=("${modules[@]/%/.form}")
awk '$1=="space" {print}' "${sources[@]/#/src/}" >spaces
awk -v layout=src/BankStorage.form -f src/bank-quote.awk \
    {form-kernel,form-kernel.elf,seal,pack}.{hex,nm} spaces >src/BankLinked.form
prove BankLinked biRun biBind biMap biBank biFork biSeal biPack biStandaloneSeal biStandalonePack \
    biOrigins biRegions biSyscall biTrap biNeutral biChain biReturns biLinks biPolicy biSizes{0..10}
prove BankStorage bcSound bqStore bound{1..94} room{1..94} ringFits{1..4} ringHeld{1..4}
# Check the byte-backed input history at the actual monitor addresses.
# The same profile supplies the bindings and the machine-checked plans.
solo_sites() { awk -f src/solo-sites.awk src/BanksProfile.form -; }
(set -o noclobber; solo_sites <form-kernel.nm >src/OctetLinked.form) || fail 'ambiguous private input sites'
prove OctetLinked ogLinked
nm -n form-kernel | solo_sites | cmp -s - src/OctetLinked.form || fail 'changed private input sites'
check_inputs
startup | cmp -s - src/SoloSelectCuts.form || fail 'changed startup quotation'
sha256sum --check --strict --status products.sha256 || fail 'changed products'
chmod 755 form-kernel seal pack
for file in form-kernel seal pack form-kernel.host.work; do
    [[ ! -e $out/$file ]] || fail 'expected a private empty stage'
    mv -T "$file" "$out/$file"
done
printf 'Form: checked paired launcher, guest handoff, embedded ELF, raw instructions and 94 aligned capacities\n'
