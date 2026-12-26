# Check the equations independently used for the library proofs against
# the compiler's actual inserted text. Only fold inter-token whitespace.
function fail(m) { print "Form: invariant calculus " m > "/dev/stderr"; failed=1; exit 1 }
function flush(    field, want) {
    if (!line) return
    if (kind==2) {
        field=874+ni++
        if (field>880) { line=""; return }
        want=host[field]
    } else {
        field=(nc==0 ? 859 : 311+nc)
        want=(nc==0 ? host[859] " " host[827] : host[field])
        nc++
    }
    if (!want || line!=want) fail("differs at template " field)
    line=""
}
FILENAME==ARGV[1] {
    n=$1+0
    if (n==827 || n==859 || (312<=n && n<=382) || (874<=n && n<=880)) {
        if (n in host) fail("duplicate template " n)
        for (i=2;i<=NF;i++) host[n]=(i==2 ? "" : host[n] " ") $i
    }
    next
}
NF && $1 !~ /^#/ {
    if ($1=="def" || $1=="theorem") {
        flush()
        kind=(FILENAME==ARGV[2] ? 2 : 3)
    }
    for (i=1;i<=NF;i++) line=(line ? line " " : "") $i
}
END {
    if (failed) exit 1
    flush()
    if (ni<7 || nc!=72) fail("incomplete")
}
