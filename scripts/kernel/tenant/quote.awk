# Input is od -An -v -tx8 -j4096 -N64 (native x86-64) then nm -n.
# The independent image hash binds the ELF headers, load map and tail.
BEGIN {
    split("_start fk_3_tenantRead fk_3_tenantWrite fk_1_tenantClose fk_0_tenantIdle fk_3_tenantStop fk_2_tenantMain tenantAIn tenantAOut tenantBIn tenantBOut _end", key)
    for (i=1; i<=12; i++) slot[key[i]]=i
}
function witness(name, ty, arity, data,    i, bind) {
    for (i=1; i<=arity; i++) bind=bind "W64 -> "
    print "theorem " name " : " ty data " := fun (P : " bind "Prop) (h : P" data ") => h"
}
FILENAME == ARGV[1] {
    for (i=1; i<=NF; i++) {
        if (length($i)!=16 || $i !~ /^[0-9a-f]+$/) bad=1
        raw=raw " 0x" $i; n++
    }
    next
}
$NF in slot {
    i=slot[$NF]
    if (NF!=3 || $2!=(i<=7 ? "T" : "B") || i in seen || length($1)!=16 || $1 !~ /^[0-9a-f]+$/) bad=1
    seen[i]=" 0x" $1
}
END {
    if (bad || n!=8) exit 1
    for (i=1;i<=12;i++) {
        if (!(i in seen)) exit 1
        layout=layout seen[i]
    }
    print "import TenantImage"
    witness("tenantVeneer", "TenantVector8", 8, raw)
    witness("tenantPages", "TenantLayout", 12, layout)
}
