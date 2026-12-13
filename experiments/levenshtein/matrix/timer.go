func main() {
    words := os.Args[1:]
    for run := 0; run < 4; run++ {
        start := time.Now()
        out := make([]int,0,len(words)*(len(words)-1)/2)
        for i,a := range words {
            for _,b := range words[i+1:] {
                out = append(out,levenshtein(a,b))
            }
        }
        elapsed := time.Since(start)
        sum := 0
        for _,v := range out { sum += v }
        fmt.Println(float64(elapsed.Nanoseconds())/1e6,sum)
    }
}
