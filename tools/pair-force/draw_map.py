"""Draws map.png from map-strong.csv, map-electric.csv and map-results.txt. Run: python draw_map.py"""
import csv, re, os
import numpy as np, matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
os.chdir(os.path.dirname(os.path.abspath(__file__)))
INK, GREY, BLUE, ORANGE = '#191919', '#666666', '#257de0', '#f47230'
plt.rcParams.update({'font.family': 'Segoe UI', 'font.size': 10, 'text.color': INK, 'axes.edgecolor': '#cccccc', 'xtick.color': GREY, 'ytick.color': GREY})
blues = LinearSegmentedColormap.from_list('b', ['#ffffff', '#a8ccf4', '#257de0', '#0b3a73']); oranges = LinearSegmentedColormap.from_list('o', ['#ffffff', '#fbc7a8', '#f47230', '#7a2f08'])
text = open('map-results.txt').read(); part = {'strong': text.split('######## ')[1], 'electric': text.split('######## ')[2]}
fig = plt.figure(figsize=(11, 8.6), dpi=130); gs = fig.add_gridspec(3, 3, height_ratios=[1, 1, .95], hspace=.42, wspace=.08, left=.07, right=.97, top=.88, bottom=.08)
for i, (name, cm, title) in enumerate((('strong', oranges, 'Strong force, turns on triples'), ('electric', blues, 'Electric force, turns on single numbers'))):
    rows = [(int(r['R']), int(r['x']), int(r['y']), float(r['energy'])) for r in csv.DictReader(open(f'map-{name}.csv'))]; mid = [e for R, x, y, e in rows if (R, x, y) == (2, 1, 0)][0]
    for j, R in enumerate((2, 4, 6)):
        ax = fig.add_subplot(gs[i, j]); g = np.zeros((9, 13))
        for r, x, y, e in rows:
            k = x-R//2+6
            if r == R and abs(y) <= 4 and 0 <= k < 13: g[y+4, k] = e/mid
        ax.imshow(g, cmap=cm, vmin=0, vmax=.5, extent=(-6.5, 6.5, -4.5, 4.5), interpolation='bicubic', origin='lower'); ax.plot([-R/2, R/2], [0, 0], 'o', ms=7, mfc='white', mec=INK, mew=1.4, ls='')
        ax.set_xticks([]); ax.set_yticks([]); ax.set_title(f'{R} steps apart', fontsize=10, color=GREY, pad=4)
        for s in ax.spines.values(): s.set_color('#dddddd')
        if j == 0: ax.text(0, 1.2, title, transform=ax.transAxes, fontsize=12, fontweight='bold')
ax = fig.add_subplot(gs[2, :2])
for name, col, lab in (('strong', ORANGE, 'strong'), ('electric', BLUE, 'electric')):
    v = [tuple(map(float, m)) for m in re.findall(r'out to 4: energy per step half way.*?part along the line\s+(-?[\d.]+) \+- ([\d.]+)', part[name])][:3]
    y = np.array([a for a, _ in v])/v[0][0]; e = np.array([b for _, b in v])/v[0][0]; ax.errorbar([2, 4, 6], y, e, color=col, lw=2, marker='o', ms=8, mec='white', mew=1.5, capsize=0, label=lab); ax.annotate(f'{lab}: {y[2]:.2f}', (6, y[2]), xytext=(12, 0), textcoords='offset points', va='center')
ax.set_xlim(1.7, 7.1); ax.set_ylim(0, 1.3); ax.set_xticks([2, 4, 6]); ax.set_xlabel('steps apart', color=GREY); ax.grid(axis='y', color='#eeeeee'); ax.set_axisbelow(True); ax.tick_params(length=0); ax.legend(frameon=False, loc='lower left', ncol=2)
for s in ('top', 'right', 'left'): ax.spines[s].set_visible(False)
ax.set_title('Strength of the field half way, over that at 2 steps', loc='left', fontsize=12, fontweight='bold')
fig.text(.70, .295, 'How to read it', fontweight='bold', fontsize=12, va='top')
fig.text(.70, .262, 'White dots are the two charges, held still.\nDarker is more energy. Each force has its\nown scale: full color is half of the energy\nmidway at 2 steps, or more.\n\nLeft: squares along time and the line,\nsummed over the plane halfway, out to\n4 steps. Measured, b = 5.7 and 1.1.', fontsize=10, color=GREY, va='top', linespacing=1.45)
fig.text(.07, .955, 'Pulled apart, the strong field keeps its line. The electric one thins out.', fontsize=15, fontweight='bold')
fig.savefig('map.png')
