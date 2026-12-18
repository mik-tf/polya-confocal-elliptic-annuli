#!/usr/bin/env python3
"""Figure 1: geometry of the confocal elliptic annulus and the proved coverage.

Left: Omega(0.5, 1.5) in Cartesian coordinates, foci (+-1, 0).
Right: the (mu1, mu2) parameter plane with the proved set: the segment
mu1 = 0.5, mu2 = 0.5 + h, h in (0, 1], split by method, and the 2D box
around (0.5, 1.5).

Run: python3 make_confocal_annulus_coverage.py  (writes .pdf and .png here)
"""
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

HERE = os.path.dirname(os.path.abspath(__file__))
plt.rcParams.update({"font.family": "serif", "font.size": 9, "mathtext.fontset": "cm"})

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.2, 3.1),
                               gridspec_kw={"width_ratios": [1.25, 1.0]})

# Left panel: geometry.
mu1, mu2 = 0.5, 1.5
t = np.linspace(0, 2 * np.pi, 400)
xo, yo = np.cosh(mu2) * np.cos(t), np.sinh(mu2) * np.sin(t)
xi, yi = np.cosh(mu1) * np.cos(t), np.sinh(mu1) * np.sin(t)
# Annulus fill as one translucent ring (outer path, then inner path reversed).
ax1.fill(np.concatenate([xo, xi[::-1]]), np.concatenate([yo, yi[::-1]]),
         color="#4a7fc1", alpha=0.25, ec="none", zorder=1)
ax1.plot(xo, yo, color="#1f4e8c", lw=1.4, zorder=3, label=r"outer ellipse $\mu=\mu_2=1.5$")
ax1.plot(xi, yi, color="#b2432f", lw=1.4, zorder=3, label=r"inner ellipse $\mu=\mu_1=0.5$")
for mu in (0.75, 1.0, 1.25):
    ax1.plot(np.cosh(mu) * np.cos(t), np.sinh(mu) * np.sin(t),
             color="#1f4e8c", lw=0.5, ls=":", zorder=3)
ax1.plot([-1, 1], [0, 0], "k.", ms=6, zorder=4)
ax1.text(-0.86, 0, r"$(-1,0)$", ha="left", va="center", fontsize=7, zorder=4)
ax1.text(0.86, 0, r"$(1,0)$", ha="right", va="center", fontsize=7, zorder=4)
ax1.text(0, 2.48, r"$\Omega(0.5,1.5)$", ha="center", va="center", fontsize=9, zorder=4)
ax1.set_aspect("equal")
ax1.set_xlim(-2.6, 2.6)
ax1.set_ylim(-3.3, 2.8)
ax1.set_xlabel(r"$x$")
ax1.set_ylabel(r"$y$")
ax1.legend(loc="lower center", fontsize=7, frameon=False, ncol=1)
ax1.set_title("Geometry, foci $(\\pm1,0)$", fontsize=9)

# Right panel: coverage in (mu1, mu2).
m0 = 0.5
segs = [
    (0.0, 0.0305, "#2a9d8f", "thin limit, $h\\to0^+$ to $0.0305$"),
    (0.0305, 0.25, "#e9c46a", "finite windows plus tail, $h\\leq0.25$"),
    (0.25, 1.0, "#e76f51", "finite windows plus Langer tail, $h\\geq0.25$"),
]
ax2.plot([0.3, 1.25], [0.3, 1.25], color="0.6", lw=0.8, ls="--")
ax2.text(1.06, 0.98, r"$h=0$", color="0.4", fontsize=7)
for a, b, c, lab in segs:
    ax2.plot([m0, m0], [m0 + a, m0 + b], color=c, lw=4.5, solid_capstyle="butt", label=lab)
ax2.plot([m0], [m0], marker="o", mfc="white", mec="#2a9d8f", ms=5, zorder=5)
ax2.annotate("thin limit,\n" + r"$0<h\leq0.0305$", (m0, m0 + 0.015), xytext=(0.6, 0.36),
             fontsize=7, arrowprops=dict(arrowstyle="->", lw=0.6))
# 2D box, drawn enlarged so it is visible; true size 1e-4 by 2e-5.
ax2.add_patch(Rectangle((m0 - 0.03, 1.5 - 0.03), 0.06, 0.06, fill=False,
                        ec="#6a3d9a", lw=1.4, label="2D box around $(0.5,1.5)$ (enlarged)"))
ax2.plot([m0], [1.5], "k.", ms=4)
ax2.set_xlim(0.3, 1.25)
ax2.set_ylim(0.3, 1.75)
ax2.set_xlabel(r"$\mu_1$")
ax2.set_ylabel(r"$\mu_2=\mu_1+h$")
ax2.set_title(r"Proved set, all $k\geq0$", fontsize=9)
ax2.legend(loc="upper right", fontsize=6.5, frameon=False)

fig.tight_layout()
for ext in ("pdf", "png"):
    fig.savefig(os.path.join(HERE, "confocal_annulus_coverage." + ext), dpi=200,
                metadata={"Title": "Confocal elliptic annulus and coverage"} if ext == "pdf" else None)
