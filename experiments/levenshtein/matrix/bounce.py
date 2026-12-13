"""Render a 4:5, 60 fps bouncing leaderboard. Optional icon source: a 1080x1350
frame of the supplied 19-row race, one second in. No timings are read from it.
"""

import argparse
import math
import re
import subprocess
from functools import cache
from pathlib import Path

from PIL import Image, ImageDraw, ImageFilter, ImageFont

W, H, FPS = 1080, 1350, 60
LEFT, RIGHT, R = 465, 1017, 28
TOP = 182
BG = "#fafafa"
FIELD = "#ededed"
# Icon row in the reference, ball color, short fallback monogram.
STYLE = {
    "Form Sys AVX2": (None, "#0078df", None),
    "Form x86! AVX2": (None, "#ff1a85", None),
    "Form asm! AVX2": (None, "#803df4", None),
    "C++ vectors": (6, "#21b9ea", "C++"),
    "LLVM IR": (None, "#2257d3", "IR"),
    "Mk SIMD": (2, "#00b49d", "Mk"),
    "ObjC": (8, "#fc803c", "O"),
    "Rust": (7, "#351307", "R"),
    "Rust (edlib)": (7, "#351307", "R"),
    "Rust AVX2": (7, "#351307", "R"),
    "ASM x86-64": (1, "#8144ea", "64"),
    "C++ scalar": (6, "#0962a3", "C++"),
    "Swift": (9, "#ea861d", "S"),
    "Mk scalar": (3, "#5c62e6", "Mk"),
    "C": (6, "#62a0d0", "C"),
    "Go": (10, "#63d3e8", "Go"),
    "Form x86!": (None, "#e28924", None),
    "Form Sys": (None, "#1c91a8", None),
    "Form asm!": (None, "#a94fc5", None),
    "Zig AVX2": (5, "#f58c23", "Z"),
    "Zig": (5, "#ffad00", "Z"),
    "Deno": (11, "#060509", "D"),
    "Bun compiled": (13, "#f6d8c4", "B"),
    "Bun": (14, "#deabb7", "B"),
    "Node": (12, "#20b84f", "N"),
    "PHP JIT": (15, "#a2a8da", "PHP"),
    "PHP": (16, "#7e80b1", "PHP"),
    "Ruby": (18, "#db300f", "Rb"),
    "Python": (17, "#ffe572", "Py"),
}


def optimized(name):
    return name.startswith("Form ") and name.endswith(" AVX2")


def entries(group, report=None):
    s = (
        (report if report is not None else Path(__file__).with_name("ALL-RUNS.md").read_text())
        .split("## Main leaderboard", 1)[1]
        .split("## ", 1)[0]
    )
    rows = []
    for name, ms in re.findall(r"^\| \d+ \| (.+?) \| ([\d.]+) \|", s, re.MULTILINE):
        if name.startswith("Form "):
            # Current tuned entries come from the main run, never the archived controls.
            match = re.fullmatch(
                r"(Form (?:Sys|asm!|x86!) AVX2) Myers(?: \(Super Optimization\))?", name
            )
            if match:
                rows.append((match[1], float(ms)))
            continue
        name = (
            name.replace(" Myers", "")
            .replace("C++ AVX2", "C++ vectors")
            .replace("scalar x86-64", "ASM x86-64")
        )
        rows.append((name, float(ms)))
    # All six Form entries are AVX2 Myers. Do not compare scalar DP to Myers.
    paired = Path(__file__).with_name("form-avx2.txt").read_text()
    for surface, ms in re.findall(
        r"^(Sys|asm!|x86!) median ([\d.]+) ms", paired, re.MULTILINE
    ):
        rows.append(("Form " + surface, float(ms)))
    rows.sort(key=lambda row: row[1])
    # Preserve historical reports but require exactly one Rust implementation.
    rust_aliases = {"Rust AVX2", "Rust (edlib)"}
    names = {"Rust" if n in rust_aliases else n for n, _ in rows}
    if len(rows) != len(names) or set(STYLE) - rust_aliases - {"Zig AVX2"} != names - {"Zig AVX2"}:
        raise ValueError("unexpected leaderboard")
    return [
        (n, ms)
        for n, ms in rows
        if not n.startswith("Form ")
        or group == "both"
        or optimized(n) == (group == "super")
    ]


def lane(i, rows):
    return TOP + round(i * 1056 / (len(rows) - 1))


@cache
def mono(size, bold=True):
    face = "Liberation Mono" + (":bold" if bold else ":regular")
    file = subprocess.check_output(["fc-match", "-f", "%{file}", face], text=True)
    return ImageFont.truetype(file, size)


def label(d, xy, s, size, color, bold=True, anchor="mm"):
    d.text(xy, s, font=mono(size, bold), fill=color, anchor=anchor)


def backdrop(rows, icons, speed, group, footer=None):
    im = Image.new("RGB", (W, H), BG)
    d = ImageDraw.Draw(im)
    d.rectangle((34, 151, 1046, 1270), fill=FIELD)
    label(d, (540, 75), "Levenshtein Distance", 51, "#1a191d")
    title = {
        "regular": "FORM · STANDARD",
        "super": "FORM · SUPER OPTIMIZATION",
        "both": "FORM · STANDARD vs SUPER OPTIMIZATION",
    }[group]
    label(
        d,
        (540, 123),
        title if speed == 1 else f"{title}   /   1/{speed} SPEED",
        24,
        "#0971b4",
    )
    logo = Image.open(Path(__file__).with_name("form-solids.png"))
    logo.thumbnail((40, 40), Image.Resampling.LANCZOS)
    for i, (name, ms) in enumerate(rows):
        icon, color, mark = STYLE[name]
        y = lane(i, rows)
        if name.startswith("Form "):
            im.paste(logo, (69 - logo.width // 2, y - logo.height // 2), logo)
        elif icons and icon is not None:
            cy = 195 + 57 * icon
            crop = icons.crop((42, cy - 27, 96, cy + 27)).resize(
                (42, 42), Image.Resampling.LANCZOS
            )
            im.paste(crop, (48, y - 21))
            if mark == "C++":
                label(d, (78, y + 1), "++", 10, "white")
        else:
            if mark == "IR":
                for j in range(-12, 13, 6):
                    d.line((69 + j, y - 20, 69 + j, y + 20), fill=color, width=3)
                    d.line((49, y + j, 89, y + j), fill=color, width=3)
            d.rounded_rectangle(
                (52, y - 17, 86, y + 17), 6, fill=color if mark == "IR" else "#17171f"
            )
            label(d, (69, y), mark, 17, "white")
        is_form = name.startswith("Form ")
        bg = "#112954" if optimized(name) else "#164141" if is_form else "#414043"
        d.rectangle((106, y - 19, 433, y + 18), fill=bg)
        if is_form:
            d.rectangle((106, y - 19, 110, y + 18), fill=color)
        time = (
            f"{ms:.4f}ms"
            if ms < 1
            else f"{ms:.2f}ms"
            if ms < 100
            else f"{ms:.1f}ms"
            if ms < 1000
            else f"{ms / 1000:.2f}s"
        )
        display = name.replace(" AVX2", " Super") if optimized(name) else name
        if is_form and not optimized(name):
            display += " AVX2"
        s = f"{display} ({time})"
        size = min(23, math.floor(306 / (len(s) * 0.601)))
        label(d, (119, y), s, size, "#ffffff", is_form, "lm")
    label(
        d,
        (540, 1311),
        footer or {
            "both": "72 words · Standard: archived AVX2 · Super: current run",
            "regular": "72 words · Standard AVX2 · 2 streams",
            "super": "72 words · Super-optimized AVX2 · 2,556 pairs",
        }[group],
        22,
        "#5f5e64",
        False,
    )
    return im


def position(t, ms, speed):
    # One benchmark execution is a round trip. Mirror at both walls.
    phase = (max(0, t - 0.5) * 1000 / (speed * ms)) % 1
    return round(LEFT + (RIGHT - LEFT) * (1 - abs(2 * phase - 1)))


@cache
def bead(color):
    im = Image.new("RGBA", (224, 224))
    ImageDraw.Draw(im).ellipse((0, 0, 223, 223), fill=color)
    return im.resize((2 * R, 2 * R), Image.Resampling.LANCZOS)


@cache
def shadow():
    im = Image.new("L", (84, 84))
    ImageDraw.Draw(im).ellipse((14, 14, 69, 69), fill=43)
    return im.filter(ImageFilter.GaussianBlur(5))


def draw_ball(im, y, t, ms, speed, color):
    x = position(t, ms, speed)
    travel = 2 * (RIGHT - LEFT) * 1000 / (FPS * speed * ms)
    strength = min(1, travel / 300) if t > 0.5 else 0
    if strength > 0.02:
        # Integrate the shutter across reflected positions, including turnarounds.
        xs = [position(t + (j / 30 - 0.5) * 0.58 / FPS, ms, speed) for j in range(31)]
        lo, hi = min(xs), max(xs)
        if travel * 0.58 >= 2 * (RIGHT - LEFT):
            lo, hi = LEFT, RIGHT
        blur = Image.new("L", (hi - lo + 2 * R, 2 * R))
        d = ImageDraw.Draw(blur)
        d.rounded_rectangle(
            (1, 1, blur.width - 2, blur.height - 2),
            R - 1,
            fill=round(115 - 59 * strength),
        )
        blur = blur.filter(ImageFilter.GaussianBlur(4))
        im.paste(color, (lo - R, y - R, hi + R, y + R), blur)
    if strength < 0.7:
        im.paste("#000000", (x - 41, y - 37, x + 43, y + 47), shadow())
    ball = bead(color)
    alpha = ball.getchannel("A")
    if strength > 0:
        alpha = alpha.point(lambda a: a * (1 - 0.52 * strength))
    im.paste(ball, (x - R, y - R), alpha)


def render(output, speed, icons, group, report=None, footer=None):
    rows = entries(group, report)
    base = backdrop(rows, icons, speed, group, footer)
    cmd = [
        "ffmpeg",
        "-v",
        "error",
        "-n",
        "-f",
        "rawvideo",
        "-pix_fmt",
        "rgb24",
        "-s",
        f"{W}x{H}",
        "-r",
        str(FPS),
        "-i",
        "-",
        "-an",
        "-c:v",
        "libx264",
        "-preset",
        "veryfast",
        "-threads",
        "6",
        "-crf",
        "16",
        "-pix_fmt",
        "yuv420p",
        "-movflags",
        "+faststart",
        output,
    ]
    with subprocess.Popen(cmd, stdin=subprocess.PIPE) as proc:
        for n in range(16 * FPS):
            frame = base.copy()
            for i, (name, ms) in enumerate(rows):
                draw_ball(frame, lane(i, rows), n / FPS, ms, speed, STYLE[name][1])
            proc.stdin.write(frame.tobytes())
        proc.stdin.close()
        if proc.wait():
            raise RuntimeError("encode failed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("output")
    parser.add_argument("--icons")
    parser.add_argument("--speed", type=int, choices=[1, 24], default=1)
    parser.add_argument("--group", choices=["regular", "super", "both"], default="both")
    args = parser.parse_args()
    render(
        args.output,
        args.speed,
        Image.open(args.icons) if args.icons else None,
        args.group,
    )
