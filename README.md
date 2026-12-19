# Dirichlet Pólya's Conjecture on a Fixed-Inner-Ellipse Slice and an Open Box of Confocal Elliptic Annuli

A computer-assisted proof of Pólya's inequality $N(k) \le |\Omega| k^2 / (4\pi)$ for the Dirichlet Laplacian on confocal elliptic annuli, for every frequency $k \ge 0$, along the one-parameter fixed-inner-ellipse slice $\mu_1 = 1/2$, $h = \mu_2 - \mu_1 \in (0, 1]$ (including the thin limit $h \to 0^+$), and on the open two-dimensional box $[0.49995, 0.50005] \times [1.49999, 1.50001]$ around $(\mu_1, \mu_2) = (0.5, 1.5)$. Every numerical certificate is a standalone C99 program using zero-`libm` hardware IEEE-754 directed-rounding interval arithmetic (`code/iv_zerolibm.h`, zero `libm.so.6` linkage, `FMA=0`, byte-identical output at `-O0` and `-O2`), and a standalone Lean 4 assembly checks the case split and covering arithmetic.

Version 2.0, 2026-12-19. DOI: 10.5281/zenodo.25392296.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25392296.svg)](https://doi.org/10.5281/zenodo.25392296)

## Main Result

In elliptic coordinates with foci $(\pm 1, 0)$ let $\Omega(\mu_1, \mu_2) = \{\mu_1 < \mu < \mu_2\}$ and let $N(k)$ count the Dirichlet eigenvalues $\lambda_j \le k^2$.

**Theorem (fixed inner ellipse).** For every $h \in (0, 1]$ and every $k \ge 0$,

$$N(k) \le \frac{|\Omega|}{4\pi}\,k^2, \qquad \Omega = \Omega\left(\tfrac12, \tfrac12 + h\right).$$

**Theorem (two-dimensional box).** The same inequality holds for every $\mu_1 \in [0.49995, 0.50005]$, every $\mu_2 \in [1.49999, 1.50001]$ and every $k \ge 0$.

- **Thin limit:** a frozen-width lattice bound, a uniform all-$q$ angular Mathieu phase bound, and a windowed radial Olver-Langer bound on cells in $h$ with worst-corner constants cover $h \in (0, 0.0305]$ including $h \to 0^+$.
- **Langer tail and finite windows:** a Langer-Schwarzian tail with explicit Euler-Maclaurin remainders certifies all 87 tail boxes on $\mu_1 = 1/2$, $h \in [0.03025, 1.0]$ and the 2D box ($K^* = 275$); below each threshold, an interval Sturm $LDL^T$ certifier with Haynsworth Schur-complement tail pad and outward-rounded Prüfer propagation certifies $N_{\rm up}(q_b) \le \mathcal{W}_{\rm lo}(q_a)$ continuously across $[0, K^*]$.
- **Zero-`libm` directed rounding:** every C99 certifier compiles without `-lm` (`readelf -d` zero `libm.so.6`, `objdump -d` `FMA=0`) and gives byte-identical stdout at `-O0` and `-O2`.
- **Lean 4:** 100 theorems, no Mathlib, no `sorry`, no `native_decide`; the masters `fixed_mu1_master` and `box2d_master` depend on no axioms, and `lake env leanchecker PolyaConfocal` replays the development in the kernel.

## Repository Contents

- `paper.md`, `polya-confocal-elliptic-annuli.pdf`: the research manuscript.
- `intro/intro.md`, `intro/can-an-elliptic-ring-outrun-its-area.pdf`: a plain-language companion introduction.
- `figures/`, `intro/figures/`: the figure, its PDF and PNG output and the script that draws it.
- `code/`: the shared zero-`libm` directed-rounding header `iv_zerolibm.h`, the C99 certificates (base constants, thin limit, Langer tail, finite windows), `build_certs.sh`, `crosscheck_sha.py`, and the Python drivers and coverage checker.
- `code/data/`: the window plans, tail box tables and zero-`libm` certificate outputs matching the SHA-256 digests in Section 6 of the paper.
- `lean/`: a standalone Lean 4 (`v4.36.0`) development with no Mathlib (`PolyaConfocal`, 100 theorems).
- `lean-comparator/`: the comparator challenge for 14 headline theorems, the run script and the build and comparator logs.

## Verification

Requires a C99 compiler on x86_64 (gcc 13.3.0 was used), Python 3, and Lean 4 `v4.36.0` (via `elan`).

```bash
# Build and verify zero-libm, FMA=0, -O0 == -O2, and archived records
bash code/build_certs.sh ./polya_verify_out --all

# Independently verify all SHA-256 digests listed in Section 6 of paper.md
python3 code/crosscheck_sha.py

# Replay the Lean 4 assembly in the kernel
cd lean && lake build && lake env leanchecker PolyaConfocal
```

## License

- Research manuscripts and figures: CC BY 4.0 (`LICENSE-paper.md`).
- Code and Lean 4 sources: MIT (`LICENSE`).
