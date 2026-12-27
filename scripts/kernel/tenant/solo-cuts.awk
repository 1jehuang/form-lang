# Quote the six runMain plans and runOption, with live operands in v2 order.
# Reject changes to the numbering of calls, jumps, globals or live slots.
BEGIN {
    a = "count slot ticks trace memory accel envc bindings"
    b = "seen wall report cap"
    h[1] = "proc runMain 2 rwa--/rwadm sameName complain bindDir decimalArg runOption runPutEnv portInit wireSet runNumber runLaunch"
    h[2] = "flow runMain runHelp runUsage runDefault runZero runEnvironment runPath runLang runHome runEnd runReport runInput runTrace runTcg runKvm runPair runTicks runWall runMemory runOutput runEnv runDir runTree runElf runFile runBindings runOne packStdin runPack runNumbers runBad runPolicy"
    h[3] = "cut runMain parse " a " " b
    h[4] = "cut runMain file " a " elf " b
    h[5] = "cut runMain pair " a " " b
    h[6] = "cut runMain select " a " mode " b
    h[7] = "cut runMain single " a " " b
    h[8] = "cut runMain program lcProgram " a " " b
    h[9] = "cut runMain prepare lcPrepare " a " wall"
    h[10] = "cut runMain copyArgs lcCopyArgs slot memory accel envc bindings argsLeft table base wall"
    h[11] = "cut runMain copyEnv lcCopyEnv slot memory accel envc bindings table base wall"
    h[12] = "cut runMain bad lcBad"
    option = "proc runOption 4 rwa--/rwa-- sameName decimalArg inputRoot inputSelect ngAdd validPath ngPipe"
    flow = "flow runOption runPolicy runRoot runTasks runCpus runVolume runTcp runInitramfs runScratch runScratchDir runFeed : "
    readop = "V -> V -> (V -> R) -> R"
    writeop = "V -> V -> V -> R -> R"
    branch = "V -> V -> R -> R -> R"
    op = "V -> V -> V"
    cut = "SSCut V R"
    wide = "V -> SSCut V R"
    print "import Words\n\ndef SSCut (V : Type1) (R : Type{u}) : Type{max(1,u)} := V -> V -> V -> V -> V -> V -> V -> V -> V -> V -> V -> V -> R"
}
function bind(names, type) { printf "\n    (%s : %s)", names, type }
function emit(name, arity,    i,x) {
    printf "\n\ndef ss%s (V : Type1) (R : Type{u}) (n : W64 -> V)", name
    if (name == "Main") {
        bind("ret", "V -> R"); bind("eq", branch); bind("plus sat", op)
        bind("read64", readop); bind("write64", writeop); bind("c1", readop); bind("c2", "V -> (V -> R) -> R")
        bind("j1", cut); bind("j10", "R"); bind("g1 g2 g3 g4 g5 g6 g7 g8 g31", "V")
    } else if (name == "Parse") {
        bind("eq lt", branch); bind("plus sat band bor", op); bind("read8 read64", readop); bind("write64", writeop)
        bind("c1 c3", readop); bind("c4", "V -> (V -> R) -> R"); bind("c5", "V -> V -> V -> V -> (V -> R) -> R"); bind("c6", readop)
        bind("j1", cut); bind("j2", wide); bind("j3", cut); bind("j4", wide); bind("j5 j6", cut); bind("j10", "R")
        bind("g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g26 g27 g31", "V")
    } else if (name == "File") {
        bind("lt", branch); bind("plus mul", op); bind("write64", writeop); bind("j3", cut); bind("j10", "R"); bind("g25", "V")
    } else if (name == "Select") {
        bind("eq", branch); bind("j1", cut); bind("j10", "R")
    } else {
        bind("plus sat", op); bind(name == "Pair" ? "j5" : "j1", cut)
    }
    x = "x1"
    for (i = 2; i <= arity; i++) x = x " x" i
    bind(x, "V")
    printf " : R :=\n  %s\n", substr($0, length(h[k])+4)
}
$2 == "runMain" && $1 ~ /^(proc|flow|cut)$/ {
    k++
    if (k < 2 || k > 7) { if ($0 != h[k]) exit 1; next }
    if (index($0,h[k] " : ") != 1) exit 1
    if (k == 2) emit("Main", 2)
    if (k == 3) emit("Parse", 12)
    if (k == 4) emit("File", 13)
    if (k == 5) emit("Pair", 12)
    if (k == 6) emit("Select", 13)
    if (k == 7) emit("Single", 12)
}
$2 == "runOption" && $1 ~ /^(proc|flow|cut)$/ {
    if (++opts == 1) { if ($0 != option) exit 1; next }
    if (opts != 2 || index($0,flow) != 1) exit 1
    printf "\n\ndef soFlow (V R : Type1) (n : W64 -> V)"
    bind("ret", "V -> R"); bind("eq lt", branch)
    bind("plus sat wrap mul band bor bxor shl shr", op)
    bind("quot rem read8 read16 read32 read64", readop)
    bind("write8 write16 write32 write64", writeop)
    bind("c1", readop); bind("c2", "V -> (V -> R) -> R"); bind("c3", "(V -> R) -> R")
    bind("c4 c5 c6 c7", "V -> (V -> R) -> R")
    bind("g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 x1 x2 x3 x4", "V")
    printf " : R :=\n  %s\n", substr($0, length(flow)+1)
}
END { if (k != 12 || opts != 2) exit 1 }
