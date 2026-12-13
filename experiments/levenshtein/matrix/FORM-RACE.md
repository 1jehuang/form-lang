# Form AVX2 ball race

`python3 bounce.py output.mp4 --group both` renders at real time. `regular`
and `super` isolate one group with the same competitors. `--speed 24` slows
playback for readability. At 60 fps several round trips fit into one exposure
at real time, so read the labels rather than inferring rank from ball position.

`form-solids.png` is a cropped transparent derivative of the Form page's
`data-ink-subject="solids"` fallback, `public/posters/solids.png` in
`jcode-website` (3834e4d). The optional `--icons` frame supplies non-Form icons.

The three Super entries and the non-Form competitors are read from `ALL-RUNS.md`.
The standard lanes use only the three original-mask entries in `form-avx2.txt`.
The updated Super kernel interleaves up to four streams versus two in the
archived controls. The Super driver also counts repeated bytes. This comparison
reflects the whole implementation, not mask tuning alone.

For the earlier two-stream control experiment, Form was
retested on CPU 3 using revision 0a1cfa5, the same 72 words and planned AVX2
batches. The control substitutes the original (0,0) mask chains for (4,4)
in each surface's emitted assembly, leaving all other instructions unchanged.
The six kernels ran in rotating order for 102 calls each after warmup, checking
every result against scalar DP. The recorded median is the harness's upper
middle sample. Super refers to the mask rewrite, not a switch from scalar DP.

## Automatic record videos

`all.sh` checks the full leaderboard after each completed session. A new
lowest main Form AVX2 median across the three surfaces for the same CPU model,
CPU affinity and input earns a new 16-second, 60 fps combined race in
`~/Videos/Form-Levenshtein/`. Names include the runtime and session ID.
The archived standard lanes predate adaptive stream and repeated-byte shortcuts.
A record is a measured low, not a significance test. Individual sweep trials
never trigger a video. The comparison uses the history selected by `LEV_HISTORY`,
so keep using the same history between runs. Rendering needs Pillow, fontconfig,
FFmpeg with libx264, and ffprobe. Retry safely with `python3 archive_race.py RUN_ID`.

When an absolute record is not reached, `all.sh` also supplies a separate
`--slide` control session on the same CPU, core and input. A `paired-…pct`
movie requires a lower median of eight medians and a win in all four ABBA
blocks. Its footer gives the percentage saved in the controlled test. The
race lanes still use the full leaderboard, not the control timings. Retry
with `python3 archive_race.py RUN_ID --comparison CONTROL_ID`. The archive
never replaces an earlier movie. Use `python3 test_archive_race.py` to test
the record, pairing and retry rules. Older `--stagger`, `--frontier`, `--alphabet`, `--corridor`, `--windows` and `--fusion` controls keep four blocks, and `--quads` sessions retain their
three-block comparison protocol.
