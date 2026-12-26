# Run after the same checked source-to-ELF quotation used by machine/check.sh.
# Use its instruction intervals, not a scan for prologues or guessed symbols.
BEGIN {
    for (i=1; i<=rows; ++i) {
        if (statement[i] ~ /^enter /) offset=0
        # Machine proofs treat the post-call store as a separate landing
        # site. It must be part of the calling statement on the source
        # tape; never permit a free-standing return-value writeback.
        if (statement[i] ~ /^capture /) {
            if (statement[i-1] !~ /^call / || procName[i-1]!=procName[i] ||
                limit[i-1]!=address[i]) reject("detached capture")
            offset--
        }
        print address[i],limit[i],procName[i],offset++,16*int((extent[i]+1)/2) > intervals
    }
}
