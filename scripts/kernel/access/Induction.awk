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
    # Tie downstream semantic proofs to these exact in-profile flow names.
    requireRow("Platform", "flow platformUname PPU platformSys platformNode platformRelease platformVersion platformArch platformDomain", "ArchFlow_platformUname")
    requireRow("Futex", "flow fxTime PFT2", "ArchFlow_fxTime")
    requireRow("Futex", "flow fxCheck PFC6", "ArchFlow_fxCheck")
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
    key=owner SUBSEP $0
    if (key in rows) seen[key]++
    next
}
$1=="checked" && $3=="by" && $4=="term" && NF==4 && ($2 in need) { got[$2]++ }
END {
    if (failed) exit 1
    for (r in rows) if (seen[r]!=1) {
        split(r,f,SUBSEP)
        fail("missing or repeated " f[1] " " f[2])
    }
    if (receipt) for (t in need) if (got[t]!=1) fail("missing or repeated term " t)
}
