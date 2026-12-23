# After machine/check.sh linux, on the same static ELF. Trust GNU nm -n
# text symbols and od -An -v -tx1. Consume the whole pipe even on failure.
function fail() { bad = 1; exit 1 }
function address(s,    i,n) {
    if (length(s) != 16 || s !~ /^00000000[0-9a-f]+$/) fail()
    for (i = 9; i <= 16; i++) n = 16*n + index(hex,substr(s,i,1))-1
    return n
}
BEGIN {
    hex = "0123456789abcdef"
    base = 4198400
    anchor["_start"] = 0
    anchor["fk_3_fpOnStack"] = 26
    anchor["fk_2_fpRawRead"] = 55
    anchor["fk_2_fpRawWrite"] = 68
    anchor["fk_1_fpAt"] = 87
    split("0 8 10 14 22 30 38 45 49 57 65 73 81 87", cut)
}
{
    if (n < 4183) for (i = 1; i <= NF; i++) {
        if ($i !~ /^[0-9a-f][0-9a-f]$/) bad = 1
        if (n+i <= 32) header = header $i
        if (n+i > 4096) byte[n+i-4097] = $i
    }
    n += NF
}
END {
    if (bad || n < 4183 || header != "7f454c4602010100000000000000000002003e00010000000010400000000000") fail()
    while ((rc = getline < names) > 0) {
        key = $NF
        if (key in anchor || key == "fk_2_fpMain" || key == "fk_2_fpDispatch") {
            if (NF != 3 || $2 != "T" || key in sym) fail()
            sym[key] = address($1) - base
        }
    }
    if (rc < 0) fail()
    for (key in anchor) if (!(key in sym) || sym[key] != anchor[key]) fail()
    main = sym["fk_2_fpMain"]
    dispatch = sym["fk_2_fpDispatch"]
    if (main < 87 || dispatch < 87 || main-14 > 2147483647 || dispatch-49 > 2147483647) fail()
    print "import FpVeneer"
    printf "theorem linkedVeneer : fpVeneer 0x%x 0x%x", main-14, dispatch-49
    for (i = 1; i <= 13; i++) {
        actual = actual " 0x"
        for (j = cut[i+1]-1; j >= cut[i]; j--) actual = actual byte[j]
    }
    print actual " := fun (P : W64 -> W64 -> W64 -> W64 -> W64 -> W64 -> W64 -> W64 -> W64 -> W64 -> W64 -> W64 -> W64 -> Prop) (witness : P" actual ") => witness"
}
