# Run after the same checked source-to-ELF quotation used by machine/check.sh.
# Use its instruction intervals, not a scan for prologues or guessed symbols.
BEGIN {
    for (i=1; i<=rows; ++i) {
        if (statement[i] ~ /^enter /) offset=0
        print address[i],limit[i],procName[i],offset++,16*int((extent[i]+1)/2) > intervals
    }
}
