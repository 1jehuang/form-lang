// Offline bar charts from jcode-website public/drafted.js at ddea800341750538e733db5a0c3ac351afa57d9a.
// Keep the stroke, hatch and race functions in sync with the site. The guide
// only needs .ram-race, not the other chart types or dynamic page observer.
(function () {
  "use strict";

  const INK = "17, 17, 17";
  const reducedQuery = window.matchMedia("(prefers-reduced-motion: reduce)");
  const reduced = () => reducedQuery.matches;

  // Deterministic pseudo-random in [-1, 1] so strokes never flicker.
  function hash(n) {
    const x = Math.sin(n * 127.1 + 311.7) * 43758.5453123;
    return (x - Math.floor(x)) * 2 - 1;
  }

  // One organic wobbly ink stroke. `upto` (0..1) draws only the first part,
  // for draw-in animation.
  function strokeWobbly(ctx, x0, y0, x1, y1, width, alpha, amp, seed, upto) {
    const dx = x1 - x0, dy = y1 - y0;
    const len = Math.hypot(dx, dy);
    if (len < 0.8) return;
    const end = upto === undefined ? 1 : Math.max(0, Math.min(1, upto));
    if (end <= 0) return;
    const nx = -dy / len, ny = dx / len;
    const steps = Math.max(3, Math.min(40, Math.round(len / 9)));
    ctx.lineCap = "round";
    ctx.lineJoin = "round";
    ctx.strokeStyle = "rgba(" + INK + ", " + alpha.toFixed(3) + ")";
    ctx.lineWidth = width;
    ctx.beginPath();
    ctx.moveTo(x0 + nx * hash(seed) * amp * 0.4, y0 + ny * hash(seed + 3.1) * amp * 0.4);
    for (let i = 1; i <= steps; i++) {
      let t = i / steps;
      const last = t >= end;
      if (last) t = end;
      const w = hash(seed + i * 13.7) * amp * (0.45 + 0.55 * Math.sin(t * Math.PI));
      ctx.lineTo(x0 + dx * t + nx * w, y0 + dy * t + ny * w);
      if (last) break;
    }
    ctx.stroke();
  }

  const PASSES = {
    bold: [
      { lw: 1.45, a: 0.92, amp: 0.72, ox: 0.0, oy: 0.0, s: 0 },
      { lw: 0.85, a: 0.42, amp: 1.05, ox: 0.65, oy: -0.55, s: 41 },
      { lw: 0.65, a: 0.26, amp: 1.25, ox: -0.6, oy: 0.55, s: 97 },
    ],
    normal: [
      { lw: 1.15, a: 0.72, amp: 0.7, ox: 0.0, oy: 0.0, s: 0 },
      { lw: 0.72, a: 0.3, amp: 1.0, ox: 0.55, oy: -0.5, s: 41 },
      { lw: 0.55, a: 0.18, amp: 1.2, ox: -0.55, oy: 0.5, s: 97 },
    ],
    light: [
      { lw: 0.9, a: 0.38, amp: 0.9, ox: 0.0, oy: 0.0, s: 0 },
      { lw: 0.6, a: 0.16, amp: 1.3, ox: 0.6, oy: -0.6, s: 41 },
      { lw: 0.5, a: 0.1, amp: 1.5, ox: -0.6, oy: 0.6, s: 97 },
    ],
  };

  // Triple-stroke drafted rectangle. `progress` (0..1) draws it in around
  // the perimeter, clockwise from the top-left corner.
  function drawTripleRect(ctx, x, y, w, h, seed, weight, progress) {
    if (w < 1.5 || h < 1.5) return;
    const p = progress === undefined ? 1 : progress;
    const passes = PASSES[weight === true ? "bold" : weight || "normal"];
    const total = 2 * (w + h);
    const sides = [w, h, w, h];
    for (const pass of passes) {
      const x0 = x + pass.ox, y0 = y + pass.oy, x1 = x0 + w, y1 = y0 + h;
      const pts = [[x0, y0, x1, y0], [x1, y0, x1, y1], [x1, y1, x0, y1], [x0, y1, x0, y0]];
      let walked = 0;
      for (let i = 0; i < 4; i++) {
        const sideFrac = (p * total - walked) / sides[i];
        walked += sides[i];
        if (sideFrac <= 0) break;
        const [ax, ay, bx, by] = pts[i];
        strokeWobbly(ctx, ax, ay, bx, by, pass.lw, pass.a, pass.amp, seed + pass.s + 1 + i * 6, sideFrac);
      }
    }
  }

  // Graphite wash + double-stroke wobbly 45-degree hatching inside a rect,
  // cross-hatched when `winner`. Clipped to the rect.
  function hatchRect(ctx, x, y, w, h, seed, winner) {
    if (w < 1 || h < 1) return;
    ctx.save();
    ctx.beginPath();
    ctx.rect(x, y, w, h);
    ctx.clip();
    ctx.fillStyle = winner ? "rgba(" + INK + ", 0.14)" : "rgba(" + INK + ", 0.05)";
    ctx.fillRect(x, y, w, h);
    const step = winner ? 4.8 : 6.2;
    const count = Math.ceil((w + h) / step) + 1;
    const a1 = winner ? 0.56 : 0.28;
    for (let i = -1; i < count; i++) {
      const sx = x - h + i * step;
      strokeWobbly(ctx, sx, y + h + 1, sx + h + 2, y - 1, winner ? 0.95 : 0.75, a1, 0.55, seed + 300 + i * 3);
      strokeWobbly(ctx, sx + 1.1, y + h + 1, sx + h + 2.9, y - 1, 0.65, a1 * 0.48, 0.75, seed + 600 + i * 5);
      if (winner) {
        strokeWobbly(ctx, sx, y - 1, sx + h + 2, y + h + 1, 0.85, 0.44, 0.55, seed + 900 + i * 7);
      }
    }
    ctx.restore();
  }

  // HiDPI canvas sized to cssW x cssH, cleared, transform set.
  function prepare(canvas, cssW, cssH) {
    const dpr = Math.min(window.devicePixelRatio || 1, 2);
    const pw = Math.max(1, Math.round(cssW * dpr));
    const ph = Math.max(1, Math.round(cssH * dpr));
    if (canvas.width !== pw || canvas.height !== ph) {
      canvas.width = pw;
      canvas.height = ph;
      canvas.style.width = cssW + "px";
      canvas.style.height = cssH + "px";
    }
    const ctx = canvas.getContext("2d");
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, cssW, cssH);
    return ctx;
  }

  function makeCanvas(className) {
    const canvas = document.createElement("canvas");
    canvas.className = className;
    canvas.setAttribute("aria-hidden", "true");
    canvas.tabIndex = -1;
    return canvas;
  }

  // Run `cb` once when `el` is substantially visible (immediately when the
  // observer is unavailable).
  function onVisible(el, cb, threshold) {
    if (!("IntersectionObserver" in window)) return cb();
    const io = new IntersectionObserver(
      (entries) => {
        if (entries.some((e) => e.isIntersecting)) {
          io.disconnect();
          cb();
        }
      },
      { threshold: threshold === undefined ? 0.35 : threshold },
    );
    io.observe(el);
  }

  // Ease-out tween calling `frame(t)` with t 0..1.
  function tween(duration, frame, delay) {
    if (reduced()) return frame(1);
    const begin = performance.now() + (delay || 0);
    const tick = (now) => {
      const raw = Math.max(0, Math.min(1, (now - begin) / duration));
      frame(1 - Math.pow(1 - raw, 3));
      if (raw < 1) requestAnimationFrame(tick);
    };
    requestAnimationFrame(tick);
  }

  const redraws = new Set();
  let resizeQueued = false;
  window.addEventListener("resize", () => {
    if (resizeQueued) return;
    resizeQueued = true;
    requestAnimationFrame(() => {
      resizeQueued = false;
      redraws.forEach((fn) => fn());
    });
  });

  // ---------------------------------------------------------------------
  // Horizontal bars (shared by races, progress, score bars)

  function paintHBar(item) {
    const rect = item.host.getBoundingClientRect();
    const cssW = Math.max(40, Math.round(rect.width));
    const barH = item.barH;
    const cssH = barH + 8;
    const ctx = prepare(item.canvas, cssW, cssH);
    const padX = 2;
    const barY = 4;
    const fullW = cssW - padX * 2;
    const seed = item.seed;

    // Faint wobbly track guide.
    strokeWobbly(ctx, padX, barY, padX + fullW, barY, 0.7, 0.1, 0.45, seed + 201);
    strokeWobbly(ctx, padX, barY + barH, padX + fullW, barY + barH, 0.7, 0.1, 0.45, seed + 217);
    strokeWobbly(ctx, padX + fullW, barY, padX + fullW, barY + barH, 0.7, 0.12, 0.4, seed + 233);

    const progress = item.progress;
    const barW = Math.max(progress > 0.001 ? 6 : 0, fullW * item.targetPct * progress);
    if (barW < 1.5) return;
    hatchRect(ctx, padX, barY, barW, barH, seed, item.winner);
    drawTripleRect(ctx, padX, barY, barW, barH, seed + 1000, item.winner);
  }

  // Races: .ram-race rows, with value text counting up.

  function parseValue(el) {
    const text = el.textContent.trim();
    const m = text.match(/^([^\d]*)([\d.,]+)(.*)$/);
    const raw = el.dataset.ramValue || (m ? m[2].replace(/,/g, "") : "0");
    const num = m ? m[2] : raw;
    const dot = num.indexOf(".");
    return {
      value: parseFloat(raw),
      prefix: m ? m[1] : "",
      suffix: m ? m[3] : "",
      decimals: dot < 0 ? 0 : num.length - dot - 1,
    };
  }

  const RACE_DURATION = 1400;

  function upgradeRace(root) {
    const rows = [...root.querySelectorAll(".ram-race-row")];
    const items = rows
      .map((row, idx) => {
        const track = row.querySelector(".ram-race-track");
        const bar = row.querySelector(".ram-race-bar");
        const val = row.querySelector("[data-ram-value]") || row.querySelector(".ram-race-value");
        if (!track || !bar || !val) return null;
        const pctStr = bar.style.getPropertyValue("--ram-width") || "0%";
        const parsed = parseValue(val);
        const canvas = makeCanvas("ram-race-canvas");
        track.classList.add("ram-race-drafted");
        track.appendChild(canvas);
        return Object.assign(
          {
            host: track,
            canvas,
            val,
            group: row.parentElement,
            targetPct: Math.max(0.01, Math.min(1, parseFloat(pctStr) / 100)),
            winner: row.classList.contains("winner"),
            seed: 17 + idx * 131,
            barH: 14,
            progress: reduced() ? 1 : 0,
          },
          { target: parsed },
        );
      })
      .filter(Boolean);
    if (!items.length) return;

    // Within each comparison the largest bar takes the full duration.
    const groupMax = new Map();
    for (const it of items) {
      groupMax.set(it.group, Math.max(groupMax.get(it.group) || 0, it.target.value));
    }
    const redraw = () => items.forEach(paintHBar);
    redraws.add(redraw);
    redraw();
    if (reduced()) return;

    // The guide can be printed before the reader reaches the chart.
    let printed = false;
    window.addEventListener("beforeprint", () => {
      printed = true;
      for (const it of items) {
        const t = it.target;
        it.progress = 1;
        it.val.textContent = t.prefix + t.value.toFixed(t.decimals) + t.suffix;
      }
      redraw();
    }, { once: true });

    onVisible(root, () => {
      if (printed) return;
      for (const it of items) {
        const t = it.target;
        const dur = Math.max(250, RACE_DURATION * (t.value / (groupMax.get(it.group) || 1)));
        tween(dur, (e) => {
          if (printed) return;
          it.progress = e;
          it.val.textContent = t.prefix + (t.value * e).toFixed(t.decimals) + t.suffix;
          paintHBar(it);
        });
      }
    }, 0.4);
  }

  // Load after the guide has laid out the label and number columns.
  document.fonts.ready.then(() => {
    document.querySelectorAll(".ram-race").forEach(upgradeRace);
  });
})();
