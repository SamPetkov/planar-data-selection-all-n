"""Run python make_motion.py with Pillow installed to rebuild motion.gif.

Enumerate the noncollinear equality example at n = 3 from the planar
data-selection paper. Integer arithmetic suffices for all ten means.
"""

from fractions import Fraction
from itertools import combinations_with_replacement
from functools import lru_cache
from math import cos, pi, sin
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

W, H, S = 840, 420, 2
NAVY = "#0B192B"
PAPER, MUTED = "#FFF6E5", "#AFBDD0"
MINT, GOLD, CORAL = "#4EE2C2", "#FFC85C", "#FF8071"
LINE, SLATE = "#35506A", "#172E45"


@lru_cache(None)
def font(size, bold):
    names = (("segoeuib.ttf", "DejaVuSans-Bold.ttf") if bold else
             ("segoeui.ttf", "DejaVuSans.ttf"))
    for name in names:
        try:
            return ImageFont.truetype(name, size * S)
        except OSError:
            pass
    return ImageFont.load_default(size=size * S)


def label(d, x, y, value, size=20, color=PAPER, bold=False, anchor="mm"):
    d.text((round(S*x), round(S*y)), str(value), font=font(size, bold),
           fill=color, anchor=anchor)


def line(d, points, color=LINE, width=2):
    d.line([(round(S*x), round(S*y)) for x, y in points],
           fill=color, width=round(S*width), joint="curve")


def dot(d, x, y, r, color, outline=None, width=2):
    d.ellipse(tuple(round(S*v) for v in (x-r, y-r, x+r, y+r)),
              fill=color, outline=outline, width=round(S*width))


def smooth(t):
    t = min(1., max(0., t))
    return t*t*(3 - 2*t)


POINTS = ((1, -1), (1, 5), (-5, -1))
DATA = (0, 0, 0, 0, 1, 2)
COLORS = (PAPER, CORAL, GOLD)
STEP = 16


def mean(indices):
    sums = [sum(POINTS[i][axis] for i in indices) for axis in (0, 1)]
    assert all(v % len(indices) == 0 for v in sums)
    return tuple(v//len(indices) for v in sums)


def loss(p):
    x, y = p
    return Fraction(sum((x-POINTS[i][0])**2 + (y-POINTS[i][1])**2
                        for i in DATA), len(DATA))


def radius2(p):
    return p[0]**2 + p[1]**2


ORIGIN = mean(DATA)
BASE = loss(ORIGIN)
CHOICES = sorted(combinations_with_replacement(range(3), 3),
                 key=lambda c: radius2(mean(c)), reverse=True)
MEANS = [mean(c) for c in CHOICES]
assert ORIGIN == (0, 0) and BASE == 10
assert len(set(MEANS)) == 10
assert all(x % 2 and y % 2 for x, y in MEANS)
assert all(loss(p) == BASE + radius2(p) for p in MEANS)
assert sum(loss(p) == 12 for p in MEANS) == 4
assert min(map(loss, MEANS)) / BASE == Fraction(6, 5)
FRAMES = len(CHOICES) * STEP + 32


def plot(point):
    x, y = point
    return 298 + x*44, 304 - y*44


def render(frame):
    im = Image.new("RGB", (W*S, H*S), NAVY)
    d = ImageDraw.Draw(im)
    label(d, 36, 34, "Ten possible averages", 26, PAPER, True, "lm")
    label(d, 800, 34, "Choose 3 with repetition", 19, MUTED, True, "rm")
    line(d, [(419, 69), (419, 385)])

    # Trace the grid of possible means, then bring the selected copies together.
    index = min(frame//STEP, len(CHOICES)-1)
    elapsed = frame - index*STEP
    t = smooth(elapsed/10)
    choice = CHOICES[index]
    p = MEANS[index]
    center = plot(ORIGIN)
    for i, u in enumerate(MEANS):
        for v in MEANS[:i]:
            if abs(u[0]-v[0])+abs(u[1]-v[1]) == 2 or (
                    sum(u) == sum(v) and abs(u[0]-v[0]) == 2):
                line(d, [plot(u), plot(v)], LINE, 1.5)
    for i, u in enumerate(MEANS):
        dot(d, *plot(u), 6, MINT if i < index else LINE)
    for i, point in enumerate(POINTS):
        x, y = plot(point)
        offset = -30 if i == 2 else 31
        label(d, x+offset, y, "ABC"[i], 22, COLORS[i], True)

    # Circle through the four closest means, centered on the full-data mean.
    if frame >= len(CHOICES)*STEP:
        radius = 44*2**0.5
        dot(d, *center, radius, None, MINT, 2.5)
        for u in MEANS:
            if loss(u) == 12:
                dot(d, *plot(u), 9, MINT, NAVY, 2)
    else:
        x, y = plot(p)
        if t < 1:
            for j, k in enumerate(choice):
                a, b = plot(POINTS[k])
                # Offset coincident copies so all three are visible at release.
                theta = 2*pi*j/3
                a += 11*cos(theta)
                b += 11*sin(theta)
                start = (a+(x-a)*t, b+(y-b)*t)
                line(d, [start, (x, y)], COLORS[k], 1)
                dot(d, *start, 7, COLORS[k], NAVY, 1)
        else:
            line(d, [center, (x, y)], MINT, 3)
            dot(d, x, y, 10, MINT, NAVY, 2)
    dot(d, *center, 9, NAVY, PAPER, 3)
    dot(d, 62, 391, 7, NAVY, PAPER, 2)
    label(d, 80, 391, "Full mean", 17, MUTED, False, "lm")
    dot(d, 214, 391, 7, MINT)
    label(d, 232, 391, "Sample means", 17, MUTED, False, "lm")

    final = frame >= len(CHOICES)*STEP
    label(d, 455, 85, "Point", 19, MUTED, True, "lm")
    label(d, 635, 85, "In data", 19, MUTED, True)
    label(d, 753, 85, "Chosen", 19, MUTED, True)
    for i, point in enumerate(POINTS):
        y = 131 + 46*i
        label(d, 455, y, "ABC"[i], 22, COLORS[i], True, "lm")
        label(d, 490, y, point, 20, PAPER, False, "lm")
        label(d, 635, y, DATA.count(i), 22, PAPER, True)
        label(d, 753, y, choice.count(i), 22, MINT, True)
    line(d, [(455, 256), (801, 256)])
    label(d, 455, 287, "Sample mean", 19, MUTED, False, "lm")
    label(d, 801, 287, p, 22, MINT, True, "rm")
    label(d, 455, 328, "Squared distance", 19, MUTED, False, "lm")
    label(d, 801, 328, radius2(p), 22, PAPER, True, "rm")
    label(d, 455, 374, "Best loss" if final else "Loss", 22, PAPER, True, "lm")
    label(d, 801, 374, f"{BASE} + {radius2(p)} = {loss(p)}", 23, MINT, True, "rm")
    return im.resize((W, H), Image.Resampling.LANCZOS)

def main():
    # A shared palette keeps type and antialiased edges stable between frames.
    sample = Image.new("RGB", (W, H * 3 + 16), NAVY)
    for j, index in enumerate((0, FRAMES // 2, FRAMES - 1)):
        sample.paste(render(index), (0, H * j))
    # Each support color needs to survive even in frames with few tokens.
    for i, color in enumerate(COLORS):
        sample.paste(color, (i*280, 3*H, (i+1)*280, 3*H+16))
    palette = sample.quantize(192)
    frames = [render(i).quantize(palette=palette, dither=Image.Dither.NONE)
              for i in range(FRAMES)]
    # Pillow may assign the background to a nearby antialiasing color.
    colors = frames[0].getpalette()
    offset = 3 * frames[0].getpixel((0, 0))
    colors[offset:offset+3] = bytes.fromhex(NAVY[1:])
    for frame in frames:
        frame.putpalette(colors)
    frames[0].save(Path(__file__).with_name("motion.gif"), save_all=True,
                   append_images=frames[1:], loop=0, duration=60,
                   optimize=True, disposal=1)


if __name__ == "__main__":
    main()
