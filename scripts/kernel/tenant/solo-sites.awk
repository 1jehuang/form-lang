# Bind private input plans to their actual globals and linked BSS addresses.
# Only bounded hex digits may enter the theorem. Form, not this transport,
# checks alignment and proves the two frame conditions.
BEGIN {
    role["ngRead"] = role["ngPipe"] = role["ngAdd"] = role["ngFeed"] = role["ngRoute"] = "ngGrants"
    role["ngOpen"] = "ngPool"
    role["ngReady"] = "ngPoll"
    for (p in role) need[role[p]] = 1
}
function fail() { bad = 1; exit 1 }
FILENAME == ARGV[1] {
    if ($1 == "module") module = $2
    if ($1 == "flow" && $2 in role) {
        if (module != "Egress" || ++bound[$2] != 1 || $0 != "flow " $2 " Plan_" $2 " " role[$2]) fail()
    }
    next
}
$NF in need {
    if (NF != 3 || $2 != "B" || length($1) != 16 || $1 !~ /^00000000[0-9a-f]+$/ || $3 in address) fail()
    address[$3] = " 0x" substr($1, 9)
}
END {
    if (bad) exit 1
    for (p in role) if (!bound[p] || !(role[p] in address)) exit 1
    sites = address["ngGrants"] address["ngPool"] address["ngPoll"]
    print "import OctetPipe"
    print "theorem ogLinked : OGSandbox" sites " := ogInstall" sites
    print "  (refl OSByte osZero8) (refl OSByte osZero8) (refl OSByte osZero8)"
    print "  (refl Bit no) (refl Bit no)"
}
