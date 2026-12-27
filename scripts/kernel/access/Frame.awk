# Checked log followed by od -An -v -w16 -j8 -tu8 on stdin.
# Caller checks header and length, and must discard output on failure.
function fail() {
    failed=1
    print "invalid frame at " FILENAME ":" FNR > "/dev/stderr"
    exit 1
}
BEGIN {
    if (count !~ /^[1-9][0-9]*$/ || count+0>524288 || job !~ /^[A-Za-z_][A-Za-z0-9_]*$/) fail()
}
FILENAME != "-" {
    if (summary) fail()
    if ($1=="checked") {
        if ($2 !~ /^[A-Za-z_][A-Za-z0-9_]*$/ || $0 != "checked " $2 " by term" || seen[$2]++ || n>=count/3) fail()
        name[++n]=$2
    } else {
        src=$1; dst=$3
        sub(/^.*\//,"",src); sub(/^.*\//,"",dst)
        if (!n || src!=job ".form" || dst!=job ".terms" || $0!=$1 " -> " $3 " (" (16*count+8) " term action frame bytes)") fail()
        summary=1
    }
    next
}
{
    if (!summary || ++actions>count || NF!=2 || $1 !~ /^([0-8]|1[012])$/ || $2 !~ /^(0|[1-9][0-9]*)$/) fail()
    t=$1+0
    if ((t>=3 && $2!=0) || (marker && t!=7)) fail()
    if (t==0) {
        if ($2>31) fail()
        tok[++k]="s" $2; h++
    } else if (t==1) {
        if (!$2 || $2>d) fail()
        tok[++k]="v" $2; h++
    } else if (t==2) {
        if (!$2 || $2>done) fail()
        tok[++k]="@" name[$2]; h++
    } else if (t==3) {
        if (!h) fail()
        base[++d]=h-1; h=0; tok[++k]="["
    } else if (t==4 || t==5) {
        if (!d || h!=1) fail()
        h=base[d--]+1; tok[++k]=(t==4?"]":"}")
    } else if (t==6) {
        if (h<2) fail()
        h--; tok[++k]="*"
    } else if (t>=10) {
        if (d || h!=1) fail()
        marker=1; h++; tok[++k]="%" t
    } else {
        if (d || h!=2 || ++done>n) fail()
        printf "%s %s", name[done], (t==7?"D":"T")
        for (i=1;i<=k;i++) printf "%s%s", (i==cut+1?" : ":" "), tok[i]
        print ""
        marker=h=k=cut=0
    }
    # Last singleton at outer scope is the complete type.
    if (!d && h==1) cut=k
}
END {
    if (failed || !summary || actions!=count || done!=n || k) exit 1
}
