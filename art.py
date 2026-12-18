"""Inline vector figures. The cover is illustrative. Cards use the fixed examples."""
from math import exp, sin, pi


def wave():
    # A family of phase-shifted wave packets on a light graticule.
    parts = ['<svg viewBox="0 0 560 260" xmlns="http://www.w3.org/2000/svg" fill="none">',
             '<defs><linearGradient id="ink"><stop stop-color="#5dbb93" stop-opacity=".15"/>'
             '<stop offset=".26" stop-color="#139c83"/><stop offset=".60" stop-color="#006458"/>'
             '<stop offset=".84" stop-color="#61b892"/><stop offset="1" stop-color="#acd854" stop-opacity=".24"/>'
             '</linearGradient><pattern id="dots" width="16" height="16" patternUnits="userSpaceOnUse">'
             '<circle cx="2" cy="2" r=".9" fill="#b6cfc1"/></pattern></defs>'
             '<path d="M16 14h528v232H16z" fill="url(#dots)"/>']
    for x in (66, 274, 482):
        parts.append(f'<path d="M{x} 15v228" stroke="#acc6b8" stroke-dasharray="3 5"/>')
        for y in (34, 226):
            parts.append(f'<path d="M{x-4} {y}h8m-4-4v8" stroke="#73a99b"/>')
    parts.append('<path d="M4 130h552" stroke="#95b5a6" stroke-dasharray="4 4"/>')
    for i in range(38):
        z = (i-18.5)/18.5
        pts = []
        for x in range(0, 561, 5):
            u = x/560
            env = exp(-((u-.53-z*.075)/.247)**2)
            y = 130 + (106*env+8)*sin(2*pi*(3.22*u+.34*z+.19*u*u)) + 13*z
            pts.append(f"{x},{y:.1f}")
        parts.append(f'<polyline points="{" ".join(pts)}" stroke="url(#ink)" stroke-width="1.05" opacity=".78"/>')
    parts.append('</svg>')
    return "".join(parts)


def figure(field, x):
    parts = ['<svg viewBox="0 0 320 100" fill="none" aria-hidden="true">']
    if field == "marks":
        p = [16+k*288/251 for k in x]
        for i in range(4, 18):
            a, b = p[i], p[26-i//2]
            h = min(82, (b-a)*.51)
            parts.append(f'<path d="M{a:.1f} 79 Q{(a+b)/2:.1f} {79-1.7*h:.1f} {b:.1f} 79" stroke="currentColor" opacity=".48" stroke-width="1.15"/>')
        parts.append('<path d="M10 79h300" stroke="currentColor"/>')
        for a in p:
            parts.append(f'<circle cx="{a:.1f}" cy="79" r="3.1" fill="currentColor"/>')
    elif field == "sequence":
        s = [2*int(b)-1 for b in x]
        parts.append('<path d="M6 50h308" stroke="currentColor" opacity=".36"/>')
        for i, k in enumerate(range(2, 451, 2)):
            c = sum(a*b for a, b in zip(s, s[k:]))
            parts.append(f'<path d="M{10+1.34*i:.1f} 50v{-1.92*c:.1f}" stroke="currentColor" stroke-width="1.05"/>')
    elif field == "words":
        bits = f"{x[81]:016b}"
        gone = [4, 11]
        for i, b in enumerate(bits):
            x1 = 25+18*i
            if i not in gone:
                x2 = 43+18*(i-sum(i>k for k in gone))
                parts.append(f'<path d="M{x1} 31L{x2} 69" stroke="currentColor" opacity=".45"/>')
                parts.append(bit(x2, 76, b))
            parts.append(bit(x1, 24, b, i in gone))
    else:
        for i in range(-26, 27):
            h = 64 if i in x else 13
            opacity = 1 if i in x else .25
            parts.append(f'<path d="M{160+5.7*i:.1f} 87v-{h}" stroke="currentColor" stroke-width="3.6" opacity="{opacity}"/>')
    return "".join(parts) + "</svg>"


def bit(x, y, b, lost=False):
    fill = 'currentColor' if b == '1' and not lost else 'none'
    if lost:
        return f'<path d="M{x-5} {y-5}l10 10m0-10l-10 10" stroke="currentColor" stroke-width="2"/>'
    return f'<rect x="{x-6}" y="{y-6}" width="12" height="12" rx="2" stroke="currentColor" fill="{fill}"/>'
