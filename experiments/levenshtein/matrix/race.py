"""Render the measured main leaderboard as a portrait H.264 ball race."""

import math
import re
import subprocess
import sys
from functools import cache
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

W, H, FPS = 1080, 1620, 30
START, FINISH, TOP, GAP = 516, 1016, 300, 44
INK, WHITE, MUTED, LIME = "#09121f", "#f4f9ff", "#9bb1c7", "#c6ff56"
COLORS = [
    "#c6ff56",
    "#79faaa",
    "#47e7d4",
    "#61afff",
    "#b497ff",
    "#ffb452",
    "#ff8697",
    "#ff915b",
    "#ffa444",
    "#ff655c",
    "#c2c9de",
    "#61afff",
    "#9fc7f5",
    "#4bd5ed",
    "#ffa444",
    "#47e7d4",
    "#c6ff56",
    "#ffd5ac",
    "#f4bf88",
    "#d4e8f8",
    "#85e978",
    "#aeabff",
    "#8fa3ee",
    "#ff5976",
    "#ffd95a",
    "#ffac45",
]


def load_rows():
    data = Path(__file__).with_name("ALL-RUNS.md").read_text()
    main = data.split("## Main leaderboard", 1)[1].split("## ", 1)[0]
    rows = [
        (name, float(ms))
        for name, ms in re.findall(
            r"^\| \d+ \| (.+?) \| ([\d.]+) \|", main, re.MULTILINE
        )
    ]
    if len(rows) not in (25, 26) or rows != sorted(rows, key=lambda row: row[1]):
        raise ValueError("Expected 25 or 26 measured, sorted entries")
    return rows


@cache
def font(size, kind="bold"):
    face = "Noto Sans Mono:bold" if kind == "mono" else "Inter:" + kind
    path, index = subprocess.check_output(
        ["fc-match", "-f", "%{file}|%{index}", face], text=True
    ).split("|")
    return ImageFont.truetype(path, size, index=int(index))


def text(d, x, y, s, size, color=WHITE, kind="bold", anchor="lm"):
    d.text((x, y), s, font=font(size, kind), fill=color, anchor=anchor)


def ball(color):
    # Oversampled, shaded bead with a small specular highlight.
    im = Image.new("RGBA", (144, 144))
    d = ImageDraw.Draw(im)
    rgb = tuple(bytes.fromhex(color[1:]))
    for r in range(70, 0, -1):
        c = 72 - (70 - r) * 0.32
        light = 1 - (r / 70) ** 5 * 0.42
        d.ellipse(
            (c - r, c - r, c + r, c + r), fill=tuple(round(x * light) for x in rgb)
        )
    d.ellipse((35, 29, 61, 48), fill="#ffffff")
    return im.resize((36, 36), Image.Resampling.LANCZOS)


def static(rows):
    im = Image.new("RGB", (W, H), INK)
    d = ImageDraw.Draw(im)
    for i in range(3):
        d.rounded_rectangle((44 + i * 15, 47 - i * 7, 53 + i * 15, 64), 3, fill=LIME)
    text(d, 103, 51, "FORM   /   BENCHMARKS", 22, LIME, "mono")
    text(d, 1038, 51, "01   /   EDIT DISTANCE", 20, MUTED, "mono", "rm")
    text(d, 40, 125, "Levenshtein", 78)
    text(
        d,
        44,
        193,
        "72 words    /    2,556 pairs    /    Single core",
        26,
        MUTED,
        "semibold",
    )
    d.line((42, 224, 1038, 224), fill="#2a3c50", width=2)
    for x, label, align in [
        (44, "#", "lm"),
        (104, "IMPLEMENTATION", "lm"),
        (473, "MEDIAN · ms", "rm"),
        (502, "START", "lm"),
        (1036, "FINISH", "rm"),
    ]:
        text(d, x, 252, label, 19, MUTED, "mono", align)
    for i, (name, ms) in enumerate(rows):
        y = TOP + i * GAP
        col = COLORS[i]
        bg = "#193334" if i < 3 else ("#101e30" if i % 2 else "#142337")
        d.rounded_rectangle((30, y - 21, 1050, y + 21), 9, fill=bg)
        d.rounded_rectangle((31, y - 15, 36, y + 15), 2, fill=col)
        text(d, 51, y, f"{i + 1:02}", 21, col, "mono")
        name, annotation, _ = name.partition(" (Super Optimization)")
        label = name.replace(" AVX2 Myers", "  AVX2")
        if name in ("Form Sys", "Form asm!"):
            label += "  scalar"
        if font(25).getlength(label) > 241:
            raise ValueError(label)
        if annotation:
            text(d, 101, y - 9, label, 20, col)
            text(d, 101, y + 10, annotation.strip(), 15, WHITE)
        else:
            text(d, 101, y, label, 25, col if name.startswith("Form") else WHITE)
        value = f"{ms:.4f}" if ms < 10 else f"{ms:.2f}"
        text(d, 473, y, value, 24, WHITE, "mono", "rm")
        d.line((START, y, FINISH, y), fill="#30455b", width=3)
        for x in range(START + 100, FINISH, 100):
            d.line((x, y - 5, x, y + 5), fill="#40536a", width=2)
    for i in range(143):
        for j in range(2):
            x = FINISH + 8 * j - 8
            y = TOP - 20 + i * 8
            d.rectangle(
                (x, y, x + 7, y + 7), fill="#9fb5cb" if (i + j) % 2 else "#26384a"
            )
    d.line((42, 1448, 1038, 1448), fill="#31445b", width=2)
    text(
        d,
        44,
        1544,
        "Intel Core Ultra X9 388H   /   CPU 3   /   Local medians",
        23,
        MUTED,
        "semibold",
    )
    text(
        d,
        44,
        1581,
        "Mixed algorithms   ·   Accelerating clock   ·   Lower time wins",
        21,
        MUTED,
        "regular",
    )
    return im


def clock(t, last):
    # Start linearly so the leaders' near-tie is visible. Match the derivative
    # at the transition, then smoothly accelerate through four orders of magnitude.
    race = max(0, t - 0.9)
    if race < 4:
        return race * 0.4
    return min(last, 1.6 * math.exp((race - 4) * 0.25 + (race - 4) ** 2 * 0.031))


def render(path):
    rows = load_rows()
    base = static(rows)
    balls = list(map(ball, COLORS))
    end = rows[-1][1]
    args = [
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
        "-threads",
        "6",
        "-preset",
        "veryfast",
        "-crf",
        "16",
        "-pix_fmt",
        "yuv420p",
        "-movflags",
        "+faststart",
        str(path),
    ]
    with subprocess.Popen(args, stdin=subprocess.PIPE) as proc:
        for frame in range(21 * FPS):
            elapsed = clock(frame / FPS, end)
            im = base.copy()
            d = ImageDraw.Draw(im)
            done = sum(elapsed >= ms for _, ms in rows)
            text(d, 1037, 124, f"{elapsed:.3f} ms", 44, LIME, "mono", "rm")
            text(d, 1037, 192, f"{done:02} / {len(rows)} FINISHED", 23, WHITE, "mono", "rm")
            for i, (_, ms) in enumerate(rows):
                y = TOP + i * GAP
                x = round(START + (FINISH - START) * min(1, elapsed / ms))
                color = COLORS[i]
                if elapsed >= ms:
                    d.line((START, y, FINISH, y), fill=color, width=3)
                    d.ellipse((x - 15, y - 15, x + 15, y + 15), fill=color)
                    d.line(
                        [(x - 8, y), (x - 2, y + 6), (x + 9, y - 6)], fill=INK, width=4
                    )
                else:
                    d.line((START, y, x, y), fill=color, width=5)
                    im.paste(balls[i], (x - 18, y - 18), balls[i])
            if done == 0:
                note = f"{len(rows)} implementations  /  One shared race clock"
            elif done < 3:
                note = "Photo finish  /  Form AVX2"
            elif done < 5:
                note = "Form AVX2 uses three byte-identical loops"
            elif done < len(rows):
                note = f"Just finished   /   {rows[done - 1][0]}   ·   #{done}"
            else:
                note = "Form AVX2   /   Three surfaces, identical machine code"
            text(d, 44, 1490, note, 29, LIME)
            proc.stdin.write(im.tobytes())
        proc.stdin.close()
        if proc.wait():
            raise RuntimeError("ffmpeg encoding failed")


if __name__ == "__main__":
    render(Path(sys.argv[1]))
