# Dirichlet Pólya's Conjecture for Continuous Families of Confocal Elliptic Annuli

A computer-assisted proof of Pólya's inequality for the Dirichlet Laplacian on confocal elliptic annuli, for every frequency, along the whole family with inner ellipse $\mu_1 = 1/2$ and thickness $h \in (0, 1]$, including the thin limit, and on a two-dimensional box of shapes around $(\mu_1, \mu_2) = (0.5, 1.5)$. The Laplacian separates into Mathieu equations; a thin-ring theorem, a large-frequency tail and a finite window certifier cover all frequencies, and a standalone Lean 4 assembly checks the case split and the covering arithmetic.

Version 1.0.1, 2026-12-18. A DOI will be assigned on archival release.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25392296.svg)](https://doi.org/10.5281/zenodo.25392296)

## Main Result

In elliptic coordinates with foci $(\pm 1, 0)$ let $\Omega(\mu_1, \mu_2) = \{\mu_1 < \mu < \mu_2\}$ and let $N(k)$ count the Dirichlet eigenvalues $\lambda_j \le k^2$.

**Theorem (fixed inner ellipse).** For every $h \in (0, 1]$ and every $k \ge 0$,

$$N(k) \le \frac{|\Omega|}{4\pi}\,k^2, \qquad \Omega = \Omega\left(\tfrac12, \tfrac12 + h\right).$$

**Theorem (two-dimensional box).** The same inequality holds for every $\mu_1 \in [0.49995, 0.50005]$, every $\mu_2 \in [1.49999, 1.50001]$ and every $k \ge 0$.

- **Thin limit:** a row-by-row WKB count and a Langer turning-point bound, on cells in $h$ with constants taken at the worst end of each cell, cover $h \in (0, 0.030499999]$.
- **Finite windows and tail:** a window certifier walks the counting jumps below explicit tail thresholds; the smallest certified slack is $0.000106$. The certificate outputs are byte-identical at `-O0` and `-O2` with no fused multiply-add.
- **Lean 4:** 100 theorems, no Mathlib, no `sorry`, no `native_decide`; the masters `fixed_mu1_master` and `box2d_master` depend on no axioms, and `lake env leanchecker PolyaConfocal` replays the development in the kernel.

## Repository Contents

- `paper.md`, `polya-confocal-elliptic-annuli.pdf`: the research manuscript.
- `intro/intro.md`, `intro/can-an-elliptic-ring-outrun-its-area.pdf`: a plain-language introduction.
- `figures/`, `intro/figures/`: the figure, its PDF and PNG output and the script that draws it.
- `code/`: the C99 certificates (thin limit, large-frequency tail, finite windows), the Python window drivers and the coverage script.
- `code/data/`: the window plans, the tail box tables and the certificate outputs, with the SHA-256 digests listed in Section 6 of the paper.
- `lean/`: a standalone Lean 4 (`v4.36.0`) development with no Mathlib (`PolyaConfocal`, 100 theorems).
- `lean-comparator/`: the comparator challenge for 14 headline theorems, the run script and the build and comparator logs.

## Verification

Requires a C99 compiler (gcc 13.3.0 was used), Python 3, and Lean 4 `v4.36.0` (via `elan`).

```bash
FLAGS="-std=c99 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -Wall -Wno-unused-function"
gcc $FLAGS -O2 -o thin_limit code/pass18_thin_limit_fixed_mu1_cert.c -lm
./thin_limit
gcc $FLAGS -O2 -o window code/pass16_finite_window_cert.c -lm
# rerun the 191 recorded window marches on [0.03025, 0.25] (8 workers, a long run)
python3 code/pass17_goal1_driver.py replay ./window code/data/pass17_goal1_plan.tsv out
sha256sum code/*.c code/*.py code/data/*
cd lean && lake build && lake env leanchecker PolyaConfocal
```

## License

- Research manuscripts and figures: CC BY 4.0 (`LICENSE-paper.md`).
- Code and Lean 4 sources: MIT (`LICENSE`).
