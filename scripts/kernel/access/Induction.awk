# Required stock policy, separate from the architecture digest and approval.
# No proof is accepted by this check alone. The normal builder must have
# checked these declarations for the exact plan before publishing its work.
function requireRow(m, text, term) {
    key=m SUBSEP text
    rows[key]=1
    need[term]=1
}
function fail(m) { print "Form: invariant admission: " m > "/dev/stderr"; failed=1; exit 1 }
BEGIN {
    # The clock frame is a conditional theorem, not a proof of the raw body.
    requireRow("Entry", "trust kClock 0 assume ArchReady ArchNone ArchNone ArchAny ArchAny", "ArchReturn_kClock")
    requireRow("Entry", "law clockFrame : PreservesData ArchReturn_kClock", "ArchLaw_clockFrame")
    # Tie downstream semantic proofs to these exact in-profile flow names.
    requireRow("Pages", "result pgEntry Spec_pgEntry Result_pgEntry", "ArchResult_pgEntry")
    requireRow("Pages", "flow pgLimit P_pgLimit", "ArchFlow_pgLimit")
    requireRow("Pages", "flow pgTake P_pgTake pgPool", "ArchFlow_pgTake")
    requireRow("Pages", "flow pgWalk P_pgWalk", "ArchFlow_pgWalk")
    requireRow("Pages", "cut pgWalk step JPWs va create phys shift restricted", "ArchFlow_pgWalk_step")
    requireRow("Pages", "flow pgPermitted P_pgPermitted", "ArchFlow_pgPermitted")
    requireRow("Pages", "flow pgFill P_pgFill", "ArchFlow_pgFill")
    requireRow("Pages", "flow pgBytes P_pgBytes", "ArchFlow_pgBytes")
    requireRow("Pages", "cut pgBytes scan JPBs va src count mode limit mask pos", "ArchFlow_pgBytes_scan")
    requireRow("Pages", "cut pgBytes rights JPBr va src count mode limit mask pos bits", "ArchFlow_pgBytes_rights")
    requireRow("Pages", "cut pgBytes transfer JPBt va src count mode", "ArchFlow_pgBytes_transfer")
    requireRow("Pages", "flow userOk P_userOk", "ArchFlow_userOk")
    requireRow("Platform", "flow platformUname PPU platformSys platformNode platformRelease platformVersion platformArch platformDomain", "ArchFlow_platformUname")
    requireRow("Futex", "flow fxTime PFT2", "ArchFlow_fxTime")
    requireRow("Futex", "flow fxCheck PFC6", "ArchFlow_fxCheck")
    requireRow("Local", "flow localPair PLP localPool", "ArchFlow_localPair")
    requireRow("Local", "cut localPair scan JLPs slot n a b style flags out", "ArchFlow_localPair_scan")
    requireRow("Local", "cut localPair init JLPi p a b style flags out", "ArchFlow_localPair_init")
    requireRow("Local", "flow localStop PLS", "ArchFlow_localStop")
    requireRow("Local", "flow localShutdown PLS2", "ArchFlow_localShutdown")
    requireRow("PairLoan", "flow loanAllow LoanAllow", "ArchFlow_loanAllow")
    requireRow("PairLoan", "flow loanTake LoanTake", "ArchFlow_loanTake")
    requireRow("PairLoan", "flow loanDrop LoanDrop", "ArchFlow_loanDrop")
    requireRow("PairLoan", "flow loanCarrier LoanCarrier", "ArchFlow_loanCarrier")
    requireRow("Platform", "resource platformUname 1 write 0x186 kCopy copy kZero clear userOk probe", "ArchResource_platformUname")
    requireRow("Futex", "resource fxTime 1 read 0x10 userOk probe", "ArchResource_fxTime")
    requireRow("Futex", "resource fxCheck 1 read 0x4 userOk probe", "ArchResource_fxCheck")
    requireRow("PairLoan", "invariant Loans LqState LqBoot LqGood lqInit", "ArchStart_Loans")
    requireRow("PairLoan", "step loanAllow LqAllow lqAllow", "ArchStep_loanAllow")
    requireRow("PairLoan", "step loanTake LqTake lqTake", "ArchStep_loanTake")
    requireRow("PairLoan", "step loanDrop LqDrop lqDrop", "ArchStep_loanDrop")
    requireRow("PairLoan", "step loanCarrier LqCarrier lqCarrier", "ArchStep_loanCarrier")
    requireRow("PairLoan", "external localShutdown LqShutdown lqShutdown", "ArchStep_localShutdown")
    need["ArchInvariant_Loans"]=1
}
FILENAME==ARGV[1] {
    if ($1=="module") owner=$2
    if ($1=="trust") {
        if (owner!="Entry" || NF!=9 || $4!="assume") fail("invalid external contract " $2)
        need["ArchReturn_" $2]=1
        need["ArchFail_" $2]=1
        notice[++n]="assume " $2 " " $3 " " $5 " " $6 " " $7 " " $8 " " $9
    }
    key=owner SUBSEP $0
    if (key in rows) seen[key]++
    next
}
receipt && $1=="assume" {
    if ($0!=notice[++m]) fail("unexpected external assumption " $2)
    next
}
$1=="checked" && $3=="by" && $4=="term" && NF==4 && ($2 in need) { got[$2]++ }
END {
    if (failed) exit 1
    for (r in rows) if (seen[r]!=1) {
        split(r,f,SUBSEP)
        fail("missing or repeated " f[1] " " f[2])
    }
    if (receipt && m!=n) fail("missing external assumption")
    if (receipt) for (t in need) if (got[t]!=1) fail("missing or repeated term " t)
}
