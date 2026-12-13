$words = array_slice($argv,1);
for ($run=0; $run<4; ++$run) {
    $start = hrtime(true);
    $out = [];
    foreach ($words as $i=>$a)
        for ($j=$i+1; $j<count($words); ++$j)
            $out[] = levenshtein_distance($a,$words[$j]);
    $elapsed = hrtime(true)-$start;
    echo ($elapsed/1e6).' '.array_sum($out).PHP_EOL;
}
