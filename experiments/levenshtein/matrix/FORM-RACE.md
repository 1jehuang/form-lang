# Form AVX2 ball race

`python3 bounce.py output.mp4 --group both` renders at real time. `regular`
and `super` isolate one group with the same competitors. `--speed 24` slows
playback for readability. At 60 fps several round trips fit into one exposure
at real time, so read the labels rather than inferring rank from ball position.

`form-solids.png` is a cropped transparent derivative of the Form page's
`data-ink-subject="solids"` fallback, `public/posters/solids.png` in
`jcode-website` (3834e4d). The optional `--icons` frame supplies non-Form icons.

The three Super entries and 20 competitors are read from `ALL-RUNS.md`.
The standard lanes use only the three original-mask entries in `form-avx2.txt`.
The updated Super kernel interleaves up to three streams versus two in the
archived controls. This comparison reflects both changes, not mask tuning alone.

For the earlier two-stream control experiment, Form was
retested on CPU 3 using revision 0a1cfa5, the same 72 words and planned AVX2
batches. The control substitutes the original (0,0) mask chains for (4,4)
in each surface's emitted assembly, leaving all other instructions unchanged.
The six kernels ran in rotating order for 102 calls each after warmup, checking
every result against scalar DP. The recorded median is the harness's upper
middle sample. Super refers to the mask rewrite, not a switch from scalar DP.
