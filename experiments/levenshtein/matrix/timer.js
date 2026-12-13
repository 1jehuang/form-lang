const words = process.argv.slice(2);
for (let run = 0; run < 4; run++) {
  const start = performance.now();
  const out = [];
  for (let i=0; i<words.length; ++i)
    for (let j=i+1; j<words.length; ++j)
      out.push(levenshteinDistance(words[i],words[j]));
  const elapsed = performance.now()-start;
  console.log(elapsed, out.reduce((x,y)=>x+y,0));
}
