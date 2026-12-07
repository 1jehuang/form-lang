"""Run with the pinned Image as the sole argument."""
import sys
from pathlib import Path
from check import check

image = Path(sys.argv[1]).read_bytes()
listing = Path(__file__).with_name('blocks.tsv').read_text()
if check(image, listing) != (62, 44):
    raise SystemExit('unexpected positive result')
for label, blob, rows in [
    ('image', image[:-1], listing),
    ('instruction bytes', image, listing.replace('73120214', '73120215')),
    ('branch target', image, listing.replace('tp, 154', 'tp, 152')),
    ('skipped instruction', image, listing.replace(listing.splitlines(True)[3], '')),
]:
    try:
        check(blob, rows)
    except (ValueError, KeyError):
        continue
    raise SystemExit('accepted corrupt ' + label)
print('passed positive and four rejection tests')
