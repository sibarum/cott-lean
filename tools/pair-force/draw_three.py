"""Draws three-map.png from three-map.csv. Run: python draw_three.py"""
import csv, os
import numpy as np, matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt, matplotlib.tri as tri
from matplotlib.colors import LinearSegmentedColormap
os.chdir(os.path.dirname(os.path.abspath(__file__)))
INK, GREY = '#191919', '#666666'
plt.rcParams.update({'font.family': 'Segoe UI', 'font.size': 10, 'text.color': INK})
cm = LinearSegmentedColormap.from_list('o', ['#ffffff', '#fbc7a8', '#f47230', '#7a2f08'])
rows = [{k: float(v) for k, v in r.items()} for r in csv.DictReader(open('three-map.csv'))]
fig, axs = plt.subplots(2, 3, figsize=(11, 8.4), dpi=130); fig.subplots_adjust(left=.03, right=.97, top=.83, bottom=.1, wspace=.06, hspace=.2)
for i, (a, side) in enumerate(((3, '0.76 fm'), (4, '1.02 fm'))):
    d = [r for r in rows if r['a'] == a and r['ticks'] == 3]; x, y, z = (np.array([r[k] for r in d]) for k in 'xyz'); u, v = (x-y)/2**.5, (2*z-x-y)/6**.5
    three, pairs, corner = (np.array([r[k] for r in d]) for k in ('three', 'pairs', 'corner')); both = (three+corner)/2; q = np.maximum(np.maximum(x, y), z) == a; q &= (abs(x)+abs(y)+abs(z) == a)
    t = tri.Triangulation(u, v); gu, gv = np.meshgrid(np.linspace(-4.4, 4.4, 260), np.linspace(-3.4, 4.6, 240))
    for j, (f, top, name) in enumerate(((both, .25, 'Three quarks, measured'), (pairs, .25, 'If they pulled in pairs'), (both-pairs, .05, 'The difference (color x 5)'))):
        g = f.copy(); g[q] = top if j < 2 else np.nan
        if j == 2: k = ~q; w = tri.CubicTriInterpolator(tri.Triangulation(u[k], v[k]), g[k])(gu, gv)
        else: w = tri.CubicTriInterpolator(t, np.minimum(g, 1.5*top))(gu, gv)
        ax = axs[i, j]; ax.imshow(w, origin='lower', extent=(-4.4, 4.4, -3.4, 4.6), cmap=cm, vmin=0, vmax=top, interpolation='bilinear'); ax.plot(u[q], v[q], 'o', ms=9, mfc='white', mec=INK, mew=1.5)
        ax.set_xticks([]); ax.set_yticks([])
        for s in ax.spines.values(): s.set_color('#dddddd')
        if i == 0: ax.set_title(name, fontsize=12, fontweight='bold', pad=8)
        if j == 0: ax.text(.03, .04, f'{side} to a side', transform=ax.transAxes, color=GREY)
fig.text(.03, .945, 'Three quarks hold more field in the middle than three pairs would', fontsize=15, fontweight='bold')
fig.text(.03, .91, 'The plane through three quarks held still (white dots). Darker is a stronger field.', color=GREY, fontsize=11)
fig.text(.03, .035, 'Field: squares along time, b = 5.7, loops 3 ticks long, mean of two starts. Left and middle share one scale. The difference beside a quark is not reliable,\nand faint patches far from the quarks are noise.', color=GREY, linespacing=1.4)
fig.savefig('three-map.png')
