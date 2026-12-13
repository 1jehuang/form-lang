import std.simd
import std.time

// Fixed capacities for the pinned 72-word fixture, sorted shortest first.
Scalar(words: []str, out: mut []int) {
    var row := [0; 751]
    var n := 0
    for j in 1..words.Len() {
        b := words[j]
        for i in 0..j {
            a := words[i]
            for k in 0..a.Len()+1 { row[k] = k }
            for r in 0..b.Len() {
                var diag := r
                var left := r+1
                for k in 0..a.Len() {
                    above := row[k+1]
                    if a.Byte(k) != b.Byte(r) { diag += 1 }
                    if above < left { left = above }
                    left += 1
                    if diag < left { left = diag }
                    row[k+1] = left
                    diag = above
                }
            }
            out[n] = row[a.Len()]
            n += 1
        }
    }
}

type V = simd.Vec[u16, 16]

// Each lane computes one pattern against the current text. Read the lane
// at its true column, so padding and inactive lanes never affect an answer.
Packed(words: []str, out: mut []int) {
    zero := V.Splat(0)
    one := V.Splat(1)
    var row := [zero; 751]
    var pat := [zero; 750]
    var i := 0
    for i+1 < words.Len() {
        var end := i+16
        if end >= words.Len() { end = words.Len()-1 }
        width := words[end-1].Len()
        for k in 0..width {
            var chars: [16]u16 = [0; 16]
            for p in i..end {
                if k < words[p].Len() { chars[p-i] = u16(words[p].Byte(k)) }
            }
            pat[k] = V.FromArray(chars)
        }
        for j in i+1..words.Len() {
            b := words[j]
            for k in 0..width+1 { row[k] = V.Splat(Cast[u16](k)) }
            for r in 0..b.Len() {
                ch := V.Splat(u16(b.Byte(r)))
                var diag := V.Splat(Cast[u16](r))
                var left := diag +% one
                for k in 0..width {
                    above := row[k+1]
                    cost := (pat[k] == ch).Select(zero, one)
                    left = (left.Min(above) +% one).Min(diag +% cost)
                    row[k+1] = left
                    diag = above
                }
            }
            for p in i..end {
                if p < j {
                    out[j*(j-1)/2+p] = int(row[words[p].Len()].ToArray()[p-i])
                }
            }
        }
        i += 16
    }
}

export Main(sys: &System): WriteError!void {
    words := sys.args[2..]
    packed := sys.args[1] == "packed"
    for _ in 0..4 {
        start := time.Now(sys.io)
        var out := [0; 2556]
        if packed { Packed(words, mut out) } else { Scalar(words, mut out) }
        took := time.Now(sys.io).Since(start).Nanos()
        var sum := 0
        for x in out { sum += x }
        try sys.Print("{ns} {s}\n", (ns: took, s: sum))
    }
}
