# Transcribe the four Form-checked selector applications, never a second
# hand-maintained Python policy. State ordinal = selector argument position.
BEGIN {
    split("sbOpen sbMatched sbReady sbDurable sbDead", states)
    split("sbReply sbExit sbSync sbAbort", events)
    for (i = 1; i <= 5; i++) id[states[i]] = i - 1
    table = "GATE = ("
}
$1 == "def" && $8 == "sbRow" {
    if (++row > 4 || NF != 13 || $2 != events[row] ||
        $0 !~ /^def sb[A-Za-z]+ : SBPhase -> SBPhase := sbRow( sb[A-Za-z]+){5}$/) exit 1
    table = table "("
    for (i = 9; i <= 13; i++) {
        if (!($i in id)) exit 1
        table = table id[$i] (i == 13 ? ")" : ", ")
    }
    table = table (row == 4 ? ")" : ", ")
}
END {
    if (row != 4) exit 1
    print table
}
