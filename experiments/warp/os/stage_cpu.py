"""Stage a fixed-input benchmark, never a general replacement for warp-reference."""

import shutil
import struct
import sys
from pathlib import Path

import compare

# The hosted CPU guest does not allow a private /proc mount. Don't expose the
# guest's process tree or alter jr-gpu's current_exe gate. Give this private
# test entry to the same batch routine only four embedded, public inputs.
DRIVER = r"""
pub fn fixture() -> Result<()> {
    let mut input = Vec::new();
    io::stdin().take((9 + JOBS * REQUEST) as u64).read_to_end(&mut input)?;
    let width = if input == include_bytes!("1.bin").as_slice() {
        262144
    } else if input == include_bytes!("256.bin").as_slice()
           || input == include_bytes!("1024.bin").as_slice() {
        1024
    } else if input == include_bytes!("bad.bin").as_slice() {
        65
    } else {
        std::process::exit(64);
    };
    let start = Instant::now();
    let objects = batch(&input[8..], width, 4)?;
    let ns = start.elapsed().as_nanos() as u64;
    let mut pipe = io::stdout().lock();
    pipe.write_all(&ns.to_le_bytes())?;
    pipe.write_all(&objects)?;
    Ok(())
}
"""


def stage(root, gpu):
    root.mkdir(mode=0o700)
    src = root / "src"
    src.mkdir()
    for name in ("front.rs", "ir.rs", "const_eval.rs", "warp.rs"):
        shutil.copyfile(gpu / "src" / name, src / name)
    shutil.copytree(gpu / "src/front", src / "front")
    with (src / "warp.rs").open("a") as dst:
        dst.write(DRIVER)
    (src / "main.rs").write_text(
        "#![forbid(unsafe_code)]\n#![allow(dead_code)]\n"
        "mod const_eval;\nmod front;\nmod ir;\nmod warp;\n"
        "fn main() -> anyhow::Result<()> { warp::fixture() }\n"
    )
    (root / "Cargo.toml").write_text(
        '[package]\nname = "warp-fixture"\nversion = "0.1.0"\nedition = "2024"\n'
        'publish = false\n[workspace]\n[dependencies]\nanyhow = "=1.0.105"\n'
    )
    (root / "examples").mkdir()
    example = (gpu / "examples/palette.rs").read_bytes()
    (root / "examples/palette.rs").write_bytes(example)
    for jobs in compare.ANSWERS:
        width, raw = compare.fixture(example, jobs)
        (src / f"{jobs}.bin").write_bytes(struct.pack("<II", width, 4) + raw)
    (src / "bad.bin").write_bytes(compare.underflow())


if __name__ == "__main__":
    stage(Path(sys.argv[1]), Path.home() / "justrust-clean-room/experiments/gpu")
