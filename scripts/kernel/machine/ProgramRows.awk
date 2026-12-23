# Build closed terms from validated ScalarRows input. Both target
# witnesses use these same source operands, never a numeric u64 cast.
function srNat(n,    s) {
    s = "zero"
    if (n < 0 || n > 26 || n != int(n)) reject("invalid register index")
    for (; n; n--) s = "(succ " s ")"
    return s
}
# The wire is little endian. Do not round a u64 through an awk number.
function srBits(i,    j,k,n,s,b) {
    s = "nz"
    for (j = 7; j >= 0; j--) {
        n = S[32*i+16+j]
        for (k = 128; k >= 1; k /= 2) {
            b = int(n/k)%2
            if (b || s != "nz") s = "(n" b " " s ")"
        }
    }
    return s
}

# Prove every fetch, including past the end. The induction branches are
# checked against prStep; srNeed only introduces memory permissions for
# the address actually read at a reachable PC. Never assume a path.
function srTable(file,source,key,domain,safe,rule,at,rowsType,finish,    i,lambdas,rights,prefix) {
    print "def " source " : Program := prDecode @image" > file
    print "def leafIndex0 : Nat := zero" > file
    for (i=0; i<rows; i++) {
        print "def leafIndex" (i+1) " : Nat := succ leafIndex" i > file
        if (i in srNeed) {
            rights = rights "\n    (" srNeed[i] ") ->"
            lambdas = lambdas "\n    (allow" i " : " srNeed[i] ")"
        }
    }
    prefix=" (" key " : " domain ") (start : ProgState) (Z : Prop)"
    print "def " safe prefix " : Prop :=" rights " Z" > file
    print "theorem " rule prefix > file
    print "    (use : " rowsType " (leafReach " source " start) -> Z) :" > file
    print "    " safe " " key " start Z :=" > file
    if (lambdas) print "  fun" lambdas " =>" > file
    print "  let goal0 := " at " " source " " key " start;" > file
    for (i=1; i<rows; i++) print "  let goal" i " := fun (i : Nat) => goal" (i-1) " (succ i);" > file
    print "  let tail" rows " := fun (i : Nat) => " finish ";" > file
    for (i=rows-1; i>=0; i--) {
        print "  let tail" i " := leafCases goal" i > file
        print "    " srProof[i] " tail" (i+1) ";" > file
    }
    print "  use tail0" > file
}
