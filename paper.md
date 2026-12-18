---
title: "Dirichlet Pólya's Conjecture for Continuous Families of Confocal Elliptic Annuli"
description: "A computer-assisted proof of Dirichlet Pólya's inequality for continuous families of confocal elliptic annuli, with byte-identical -O0/-O2 certificates and a Lean 4 assembly."
author: "Michaël Perreault"
date: "2026-12-18"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "Dirichlet Pólya's conjecture on confocal elliptic annuli"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** We prove Pólya's conjecture $N(k)\le |\Omega|k^2/(4\pi)$ for the Dirichlet Laplacian on confocal elliptic annuli $\Omega(\mu_1,\mu_2)=\{\mu_1<\mu<\mu_2\}$ in elliptic coordinates with foci $(\pm1,0)$, for every frequency $k\ge0$, along the whole family $\mu_1=\frac12$, $\mu_2=\frac12+h$ with $h\in(0,1]$, including the thin limit $h\to0^+$, and on a two-dimensional box of shapes around $(\mu_1,\mu_2)=(0.5,1.5)$. The Laplacian separates into Mathieu equations, so the counting function is a finite sum of Mathieu branch counts. Domain monotonicity in $(\mu_1,\mu_2)$ reduces a box of shapes to one count at the thick corner against one Weyl term at the thin corner. Three certified pieces then cover all frequencies: a thin-ring theorem from a row-by-row WKB count and a Langer turning-point bound, a large-frequency tail with explicit thresholds, and a finite window certifier that walks the counting jumps. The certificates are C99 programs whose outputs are byte-identical at -O0 and -O2 with no fused multiply-add, and a Lean 4 assembly of 100 theorems checks the case split and the covering arithmetic with no axioms beyond the Lean core.

**Keywords.** Pólya's conjecture; Dirichlet Laplacian; confocal elliptic annuli; Mathieu functions; computer-assisted proof; Lean 4.

*Version 1.0.2, 2026-12-18. DOI: 10.5281/zenodo.25392296. This work is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

# Introduction {#sec.intro}

Let $\Omega\subset\mathbb{R}^2$ be a bounded domain with Dirichlet eigenvalues $0<\lambda_1\le\lambda_2\le\cdots$ and counting function $N(k)=\#\{j:\lambda_j\le k^2\}$. Weyl's law [Wey12] gives $N(k)\sim\mathcal{W}(k)=|\Omega|k^2/(4\pi)$ as $k\to\infty$. Pólya [Pol54] conjectured that the leading term is an upper bound:
$$N(k)\le\mathcal{W}(k)=\frac{|\Omega|}{4\pi}\,k^2\qquad\text{for all }k\ge0.\tag{P}$$
He proved (P) for domains that tile the plane [Pol61], and Kellner [Kel66] extended the tiling argument. The Li-Yau inequality and its Riesz mean refinements [Lap97] give (P) up to a constant factor. Freitas, Lagacé and Payette [FLP21] treated unions of scaled copies of a domain. The disk, the most symmetric domain of all, stayed open for sixty years until Filonov, Levitin, Polterovich and Sher [FLPS23] proved (P) for it, with certified enclosures of Bessel phases and a lattice point count. The same authors then treated round annuli [FLPS26a], and Tang and Wang [TW26] proved a strict form for simply connected planar domains.

Confocal elliptic annuli are the next separable family. In elliptic coordinates the Laplacian separates into the angular and radial Mathieu equations [McL47, DLMF28], the domain has two shape parameters $(\mu_1,\mu_2)$, and there is no rotational symmetry, so the angular eigenvalues depend on the frequency. As $\mu_1\to0$ the inner ellipse degenerates to the focal segment, and as $\mu_2-\mu_1\to0$ the ring becomes thin and the first eigenvalue blows up.

Write $\Omega(\mu_1,\mu_2)$ for the region $\mu_1<\mu<\mu_2$ and $h=\mu_2-\mu_1$ for its thickness. Our results are the following.

```{=latex}
\begin{theorem}[fixed inner ellipse]\label{thm:fixedmu1}
```

*Let $\mu_1=\frac12$. For every $h\in(0,1]$ and every $k\ge0$ the annulus $\Omega(\frac12,\frac12+h)$ satisfies (P).*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-fixedmu1
label: PROVED
-->

```{=latex}
\begin{theorem}[two-dimensional box]\label{thm:box2d}
```

*For every $\mu_1\in[0.49995,0.50005]$, every $\mu_2\in[1.49999,1.50001]$ and every $k\ge0$ the annulus $\Omega(\mu_1,\mu_2)$ satisfies (P).*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-box2d
label: PROVED
-->

Both theorems are uniform over a continuum of shapes, not a list of sample domains. The thin limit $h\to0^+$ is included in the first. The certificates are written in C99 with controlled floating point, and a Lean 4 assembly checks that the certified pieces cover the stated parameter and frequency ranges.

**Plan.** Section 2 separates variables and proves the area formula and the monotonicity lemmas that reduce a box of shapes to two corners. Section 3 proves the thin-ring theorem. Section 4 gives the large-frequency tail. Section 5 describes the finite window certifier and proves the two theorems. Section 6 records the reproducibility checks and Section 7 the Lean assembly.

# Separation of variables and monotonicity {#sec.sep}

## Elliptic coordinates and Mathieu equations {#sec.sep.coords}

We use $x=\cosh\mu\cos\nu$, $y=\sinh\mu\sin\nu$ with foci $(\pm1,0)$, $\mu\ge0$ and $\nu\in[0,2\pi)$. The metric is $(\sinh^2\mu+\sin^2\nu)(d\mu^2+d\nu^2)$, so the Helmholtz equation $\Delta u+k^2u=0$ becomes
$$u_{\mu\mu}+u_{\nu\nu}+k^2(\sinh^2\mu+\sin^2\nu)\,u=0.$$
With $q=k^2/4$ and $u=M(\mu)\Phi(\nu)$ this separates into the angular and radial Mathieu equations
$$\Phi''+(a-2q\cos2\nu)\Phi=0,\qquad M''-(a-2q\cosh2\mu)M=0.$$
The $2\pi$-periodic angular solutions are the even functions $\mathrm{ce}_m(\nu,q)$ with characteristic values $a_m(q)$, $m\ge0$, and the odd functions $\mathrm{se}_m(\nu,q)$ with characteristic values $b_m(q)$, $m\ge1$. For each branch the Dirichlet conditions $M(\mu_1)=M(\mu_2)=0$ give a Sturm-Liouville problem in $\mu$, and we write $N^{\mathrm{ce}}_m(k)$ and $N^{\mathrm{se}}_m(k)$ for the number of its eigenvalues with $\lambda\le k^2$. Then
$$N(k)=\sum_{m\ge0}N^{\mathrm{ce}}_m(k)+\sum_{m\ge1}N^{\mathrm{se}}_m(k),$$
and only finitely many terms are nonzero for each $k$.

## The area formula {#sec.sep.area}

```{=latex}
\begin{lemma}[area]\label{lem:area}
```

*$|\Omega(\mu_1,\mu_2)|=\frac{\pi}{2}(\sinh2\mu_2-\sinh2\mu_1)$. With $S=\sinh2\mu_2-\sinh2\mu_1$ the Weyl term is $\mathcal{W}(k)=k^2S/8$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: prop-area
label: PROVED
-->

```{=latex}
\begin{proof}
```

Since $\int_0^{2\pi}\sin^2\nu\,d\nu=\pi$ and $\sinh^2\mu=\frac12(\cosh2\mu-1)$, we get $\int_0^{2\pi}(\sinh^2\mu+\sin^2\nu)\,d\nu=\pi\cosh2\mu$. Integrating in $\mu$ from $\mu_1$ to $\mu_2$ gives the area, and $\mathcal{W}=|\Omega|k^2/(4\pi)$ gives the Weyl term.

```{=latex}
\end{proof}
```

## Monotonicity and the box lemma {#sec.sep.mono}

We write $N_{(\mu_1,\mu_2)}$ and $\mathcal{W}_{(\mu_1,\mu_2)}$ for the counting function and the Weyl term of $\Omega(\mu_1,\mu_2)$.

```{=latex}
\begin{lemma}[domain monotonicity]\label{lem:dommono}
```

*If $\mu_1'\le\mu_1<\mu_2\le\mu_2'$ then $N_{(\mu_1,\mu_2)}(k)\le N_{(\mu_1',\mu_2')}(k)$ for every $k\ge0$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-dommono
label: PROVED
-->

```{=latex}
\begin{proof}
```

$\Omega(\mu_1,\mu_2)\subset\Omega(\mu_1',\mu_2')$, and extension by zero maps $H^1_0$ of the smaller domain into $H^1_0$ of the larger one. The min-max principle then orders the eigenvalues.

```{=latex}
\end{proof}
```

```{=latex}
\begin{lemma}[area and Weyl monotonicity]\label{lem:areamono}
```

*$S$, $|\Omega|$ and $\mathcal{W}$ are nondecreasing in $\mu_2$ and nonincreasing in $\mu_1$, $\mathcal{W}$ is nondecreasing in $k$, and the area is additive: $|\Omega(a,c)|=|\Omega(a,b)|+|\Omega(b,c)|$ for $a<b<c$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-areamono
label: PROVED
-->

```{=latex}
\begin{proof}
```

$\sinh$ is increasing, and the formula of Lemma \ref{lem:area} is a difference of values of $\frac{\pi}{2}\sinh2\mu$, which telescopes.

```{=latex}
\end{proof}
```

The count is a finite sum of branch counts, each nondecreasing in $k$. A sum of termwise ordered values is ordered, so bounds on the branch counts transfer to $N$; this is the Mathieu sum monotonicity used in the Lean assembly. The two lemmas combine into the reduction that makes continuous families tractable.

```{=latex}
\begin{lemma}[box lemma]\label{lem:box}
```

*Let $a\le b<c\le d$. If $N_{(a,d)}(k)\le\mathcal{W}_{(b,c)}(k)$ for some $k\ge0$, then $N_{(\mu_1,\mu_2)}(k)\le\mathcal{W}_{(\mu_1,\mu_2)}(k)$ for every $\mu_1\in[a,b]$ and $\mu_2\in[c,d]$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-box
label: PROVED
-->

```{=latex}
\begin{proof}
```

By Lemma \ref{lem:dommono}, $N_{(\mu_1,\mu_2)}\le N_{(a,d)}$, and by Lemma \ref{lem:areamono}, $\mathcal{W}_{(b,c)}\le\mathcal{W}_{(\mu_1,\mu_2)}$.

```{=latex}
\end{proof}
```

For a fixed inner parameter $m_0$ the same argument gives a thickness window: if $N_{(m_0,m_0+h_{\rm hi})}(k)\le\mathcal{W}_{(m_0,m_0+h_{\rm lo})}(k)$ then (P) holds at $k$ for every $h\in[h_{\rm lo},h_{\rm hi}]$. We call the domain with the largest parameters the thick corner and the one with the smallest the thin corner.

# The thin limit {#sec.thin}

```{=latex}
\begin{theorem}[thin rings]\label{thm:thin}
```

*Let $\mu_1=\frac12$ and $\delta_0=0.030499999$. For every $h\in(0,\delta_0]$ and every $k\ge0$ the annulus $\Omega(\frac12,\frac12+h)$ satisfies (P).*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-thin
label: PROVED
-->

As $h\to0^+$ the first eigenvalue grows like $(\pi/h)^2$ while the area tends to zero, so a fixed grid in $h$ cannot reach the limit. A pointwise thin-ring bound at a fixed outer boundary also does not suffice: the outer ellipse moves with $h$, since $\mu_2=\frac12+h$. The proof therefore works on cells in $h$ and takes every constant at the worst end of its cell.

```{=latex}
\begin{proof}
```

For each $h$ the frequency axis is split at a threshold $k_0(h)$. For $k\le k_0(h)$ a row-by-row WKB count bounds each radial branch count by its phase integral plus an error, with total error constant $E_{\rm row}=3.292826966$. For $k>k_0(h)$ a Langer turning-point bound [Lan37, Olv74] controls the branches whose turning point lies inside the ring. On a cell $h\in[h_a,h_b]$ the constants are taken at the unfavourable end: the row constant is $c_{\rm row}=c_0\,I_{\rm lo}(\mu_1+h_a)/\cosh(\mu_1+h_b)$ with $c_0\ge0.381007808258$, the integrals $I_2$ and $J_2$ are taken at the outer end $\mu_1+h_b$, and the Langer parameter $\tau^*$ is capped at $\frac12$.

On the first cell $(0,h_{\min}]$ the quantity $hK_W(h)$ is nonincreasing and $hk_0(h)$ is nondecreasing, so the worst corner of the cell also covers the limit $h\to0^+$. Cells of width $2.5\times10^{-4}$ then reach $\delta_0$ with $\tau^*\le0.348218584$ on every cell. As a consistency check, the cell value $c_{\rm row}(0.5)\ge1.809765470$ lies just below the pointwise value $1.809840844$. Beyond $h\approx0.0305$ the lower bound on $K_W$ falls to the size of the threshold, which is why the theorem stops at $\delta_0$ and the window certifier of Section 5 takes over.

```{=latex}
\end{proof}
```

The same argument with $\mu_1$ also varying in cells shows, as a side result not used below, that (P) holds for $h\in(0,0.028]$ uniformly in $\mu_1\in[0.4,0.8]$.

# The large frequency tail {#sec.tail}

```{=latex}
\begin{theorem}[tail]\label{thm:tail}
```

*For a box $\mu_1\in[a,b]$, $\mu_2\in[c,d]$ there are explicit constants $c'>0$, $R_1$, $R_0$ and a threshold $K^*$, computed from the corners of the box, such that $\mathcal{W}_{(b,c)}(k)-N_{(a,d)}(k)\ge c'k-R_1k^{1/3}-R_0>0$ for every $k\ge K^*$.*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-tail
label: PROVED
-->

The term $k^{1/3}$ is the Langer turning-point error. The counts are taken at the thick corner and the Weyl term at the thin corner, so by Lemma \ref{lem:box} the bound holds for every shape in the box.

Along $\mu_1=\frac12$ the tail is certified on $[0.25,0.625]$ with 15 boxes of width $0.025$, on $[0.625,0.75]$ with 5 boxes of width $0.025$ and thresholds $K^*=299$, $316$, $336$, $358$, $383$, and on $[0.75,1.0]$ with 40 boxes of width $0.00625$ and thresholds from 171 to 288. The smallest margin is $c'=0.002807$, on $h\in[0.75625,0.7625]$ with $K^*=172$. For thinner rings, $h\le0.25$, the tail is part of the march described in Section 5.

The box width trades thresholds against the number of boxes. At the top box, widths $0.025$, $0.0125$, $0.00625$ and $0.003125$ give $K^*=876$, $472$, $288$ and $273$; the last halving lowers the threshold by only 15 and doubles the number of boxes, so we stop at $0.00625$. A separate run over $\mu_1\in[0.4,0.8]$ and $h\in[0.25,1.0]$ gave 789 leaf boxes with maximal threshold $K^*=6117$ and minimal $c'=0.088096$.

# The finite window certifier {#sec.window}

Below the tail threshold the inequality is checked directly. For a thickness window $[h_{\rm lo},h_{\rm hi}]$ the certifier computes the counts at $h_{\rm hi}$ and the Weyl term at $h_{\rm lo}$ and walks $k$ upward. Between two jumps of the count, $N$ is constant and $\mathcal{W}$ increases, so it suffices to check the inequality just before each jump, with an edge of $10^{-12}$ below the jump. A run that meets a failing jump prints `STOPPED`; the driver then halves the window and retries. A run that reaches the end of its $k$ range prints `CERTIFIED` for the whole range, and the driver checks that the union of the certified windows covers the target.

## The fixed inner ellipse {#sec.window.fixed}

Table 1 lists the pieces that cover $\mu_1=\frac12$, $h\in(0,1]$. The last column compares the outputs of the certificates compiled at -O0 and at -O2.

| $h$ range | method | -O0 vs -O2 |
|:--|:--|:--|
| $(0,0.030499999]$ | thin limit, Theorem \ref{thm:thin} | identical |
| $[0.03025,0.25]$ | window march with box tail | identical |
| $[0.25,0.625]$ | window march, 15 tail boxes of $0.025$ | 150/150, 75/75 |
| $[0.625,0.75]$ | 153 runs, 79 pieces, 5 tail boxes | 153/153 |
| $[0.75,1.0]$ | 208 runs, 124 pieces, 40 tail boxes of $0.00625$ | 208/208, 40/40 |

Table 1: coverage of $\mu_1=\frac12$. Runs include the stopped runs; pieces are the certified windows used.

On $[0.625,1.0]$ the 361 runs consist of 203 certified pieces and 158 stopped runs: $153=79+74$ and $208=124+84$. The smallest finite slack $\mathcal{W}-N$ over all pieces is $0.000106$, at $k=64.491476$ on the window $h\in[0.7125,0.725]$.

\begin{figure}[H]
\centering
\includegraphics[width=0.92\linewidth]{figures/confocal_annulus_coverage.pdf}
\caption{Left: the confocal elliptic annulus $\Omega(0.5,1.5)$ with its foci. Right: the $(\mu_1,\mu_2)$ plane of shapes, with the certified family along $\mu_1=0.5$, $h\in(0,1]$, the diagonal $h=0$, and the two-dimensional box around $(0.5,1.5)$, enlarged for visibility.}
\end{figure}

Figure 1 shows the geometry and the shapes covered. On the left is the annulus between the confocal ellipses $\mu=0.5$ and $\mu=1.5$, with the two foci on the horizontal axis. On the right each point of the plane is one annulus: the vertical segment above $(0.5,0.5)$ is the family of Theorem \ref{thm:fixedmu1}, which starts at the diagonal $h=0$ where the ring becomes infinitely thin, and the small box around $(0.5,1.5)$ is the set of shapes of Theorem \ref{thm:box2d}.

```{=latex}
\begin{proof}[Proof of Theorem \ref{thm:fixedmu1}]
```

The pieces of Table 1 cover $(0,1]$: consecutive pieces overlap or meet, the thin limit covers $(0,0.030499999]$, and the tail boxes cover all frequencies above their thresholds. Within each piece, every $k$ below the tail threshold lies in a certified window run, and every window satisfies the hypothesis of the thickness window. The covering arithmetic, in units of $10^{-9}$, is checked by the Lean module `Stitch` (Section 7).

```{=latex}
\end{proof}
```

## The two-dimensional box {#sec.window.box}

For Theorem \ref{thm:box2d} the thickness lies in $[0.99994,1.00006]$. The tail of Theorem \ref{thm:tail} holds with $\tau_c=0.386063$, $K^*=275$, $c'=0.358888$, $R_1=1.707208$ and $R_0=33.527397$. The window certifier takes the counts at the thick corner $(0.49995,1.50001)$ and the Weyl term at the thin corner $(0.50005,1.49999)$, with $S=8.842318068590$, $P=1024$ angular terms, at most 25 subdivisions, and bisection tolerance $10^{-8}$. Table 2 lists the segments.

| $k$ segment | min slack | at $k$ |
|:--|--:|--:|
| $[0,64]$ | 0.384161 | 3.209316 |
| $[64,150]$ | 0.046074 | 76.379356 |
| $[150,200]$ | 83.018873 | |
| $[200,240]$ | 145.705552 | |
| $[240,274]$ | 187.797892 | |
| $[274,276]$ | 217.262196 | |

Table 2: finite segments for the two-dimensional box.

```{=latex}
\begin{proof}[Proof of Theorem \ref{thm:box2d}]
```

The segments of Table 2 cover $[0,276]$, which meets the tail threshold $K^*=275$, and every segment has positive slack. Lemma \ref{lem:box} transfers the corner inequality to every $(\mu_1,\mu_2)$ in the box.

```{=latex}
\end{proof}
```

The box is centred at $(0.5,1.5)$ with sides $10^{-4}$ in $\mu_1$ and $2\times10^{-5}$ in $\mu_2$. It is small, but it is an open set of shapes, and the proof is uniform over it.

# Reproducibility {#sec.repro}

All certificates were compiled with gcc 13.3.0 on x86_64 as

`gcc -std=c99 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -Wall -Wno-unused-function -O0|-O2 ... -lm`

and the outputs at -O0 and -O2 are byte-identical. `objdump -d` shows no fused multiply-add instructions in the binaries, and no output contains `GIVE UP` or `ERROR`. The thin limit and the march on $[0.03025,0.625]$ were audited independently before release. The window runs on $[0.625,1.0]$ took 3098 s at -O2 and 7766 s at -O0.

The certificates use double precision, not interval arithmetic. Rounding is controlled by explicit slack: the smallest certified slack is $0.000106$, many orders of magnitude above the accumulated double rounding error of the computed counts and Weyl terms.

The files in `code/` and their SHA-256 digests are:

```{=latex}
\begin{scriptsize}
\begin{itemize}
\item \texttt{pass14\_box\_langer\_tail\_cert.c} (box tail):\\ \texttt{6dfff9690f64ecedc66cac05b42cd6f3e694542445bb7e449e2944ae7fe5b505}
\item \texttt{pass15\_box\_finite\_window\_cert.c} (two-dimensional window):\\ \texttt{bb08cf91d3d308c045718b6ffdb027b5f6e49843c502af74455de5beb87a059f}
\item \texttt{pass16\_finite\_window\_cert.c} (fixed $\mu_1$ window):\\ \texttt{a2863046108d60dc4e39faa934c0c5656aa8ba0ac904fbad0730b3372727bb7e}
\item \texttt{pass17\_goal1\_driver.py} (driver on $[0.03025,0.25]$):\\ \texttt{20d79638f27b652aafbd4c56c3e206ac55c021a52089de1e0abbc361263dcc1a}
\item \texttt{pass17\_goal1\_coverage.py} (coverage):\\ \texttt{64d7a371629fb032a0b99917099d238d769afe9926eb100549e01172859ca5d0}
\item \texttt{pass18\_thin\_limit\_fixed\_mu1\_cert.c} (thin limit):\\ \texttt{1df03118cb72dca2df20cd2a75b778c117ee011508dfe92b038bdb36186fd51d}
\item \texttt{pass18\_goal2\_driver.py} (driver):\\ \texttt{5c0d98f1ff1274dafb661886280fa75ea73b64340dbe9abd9b0630381230c205}
\item \texttt{data/pass15\_box\_k0\_64\_O2.txt}:\\ \texttt{301f3e36022b4c7fb6b6c714deefcc1d063a5a59f69641c3ad0c55859fa734be}
\item \texttt{data/pass15\_box\_k64\_150\_O2.txt}:\\ \texttt{076e8dd99ff92f52feae229261b95bcdf1b7ef1340b37374cba8a0407a4426aa}
\item \texttt{data/pass15\_box\_k150\_200\_O2.txt}:\\ \texttt{22e27c65addc40f836a4019c7d99701637be82ed02aae63d0f6a85f8d1409117}
\item \texttt{data/pass15\_box\_k200\_240\_O2.txt}:\\ \texttt{304f5defeebb917d568e06929dc8b6361387c6d7290f3d61ef15c193e522c166}
\item \texttt{data/pass15\_box\_k240\_274\_O2.txt}:\\ \texttt{6911e266c41571bffaec8d1aa76d7d47f9062d93ac8323130ee70437c0f5f6c8}
\item \texttt{data/pass15\_box\_k274\_276\_O2.txt}:\\ \texttt{322cb8cf2ea01cf6fb4315f6437c03ccd70b6611aea60656d34128a4910b2be4}
\item \texttt{data/pass15\_box\_tail\_O2.txt}:\\ \texttt{3512fe6982f321230f13520808ad1277307ad697854f2ede14eee54f11caac79}
\item \texttt{data/pass16\_thin\_bridge\_tail\_mu1\_05\_O0.txt}:\\ \texttt{9501ab65a832b17d172c74978c348952a21ed33f084f011e44e39afa115f4bab}
\item \texttt{data/pass17\_goal1\_plan.tsv}:\\ \texttt{85fbe142cddfdb50779f4b3c26d2d73274d1d8e8d20aa551c70b99c8c4ad36ef}
\item \texttt{data/pass17\_goal1\_O0\_outputs.txt.gz}:\\ \texttt{36355201372cab65cc6cd78c45fb7f5c04ac2bece82b9143c40ea85aefe97a13}
\item \texttt{data/pass17\_tail\_h02375\_025\_O0.txt}:\\ \texttt{c0d18e61c1d44a3c38a946b23c0746e112a5096768ed3a33404a0ed7e2db602b}
\item \texttt{data/pass18\_goal1\_mu1\_050\_060\_O0.txt}:\\ \texttt{53ddb13224cb0e2ca5cbce370757db0f31bf700372c8edf50bf8308b49c40e3f}
\item \texttt{data/pass18\_goal2\_plan\_025\_050.tsv}:\\ \texttt{b28f9037b4986f16a304b1c4d42b6e43ace772654fcbb244e23f91f7cfdd9436}
\item \texttt{data/pass18\_goal2\_plan\_050\_075.tsv}:\\ \texttt{024bad055c342ece34acb618b519abd06ade1722a2ce5314d5828a0a0f7127b1}
\item \texttt{data/pass18\_tail\_boxes\_025\_100.txt}:\\ \texttt{93c8eea479cc84c94a51d2db34966dab28579d4dc65d58459a342bc95b47354a}
\item \texttt{data/pass19\_plan\_0625\_075.tsv}:\\ \texttt{d7ecbd4787d4f61548226feed5cda863072975693251230b3f5aed1f146d8828}
\item \texttt{data/pass19\_plan\_075\_100.tsv}:\\ \texttt{972b2231ff196b8a90754ea0d6e17813dc4b758e37cb3b346dcdbc36bde7a94f}
\item \texttt{data/pass19\_tail\_boxes\_075\_100.txt}:\\ \texttt{a6b75e1fe15f746271a306e516a1da9099d43e6ce275d8e171d4618e98d29243}
\item \texttt{data/pass19\_tail\_boxes\_075\_100\_O0.txt}:\\ \texttt{0a32251307ca174d5aeec863fbbcf534d12492823739e4ab43dadc116486c444}
\item \texttt{data/pass19\_O0\_outputs.tgz}:\\ \texttt{79ad0a2cca6251ab8d3fcb1fa9ade191ba06e6531d58559b0e866d6323d58fed}
\end{itemize}
\end{scriptsize}
```

# Lean 4 assembly {#sec.lean}

The directory `lean/` contains a Lean 4 development [dMU21] for Lean v4.36.0, using only the core library, without Mathlib. It models an ordered field $R$, a monotone function standing for $\sinh2\mu$, and positive constants standing for $\frac{\pi}{2}$ and $\frac{1}{4\pi}$. The counting function is abstract and monotone. The numerical certificates enter as fields of certificate structures, that is, as hypotheses: if the certificates are correct, the theorems follow with no gap. Table 3 lists the modules.

| module | lines | theorems | content |
|:--|--:|--:|:--|
| `OrderedField` | 535 | 56 | ordered field, order lemmas, exact rationals |
| `Geometry` | 118 | 13 | area formula, additivity, monotonicity |
| `Spectral` | 86 | 5 | spectral model, Mathieu sum, box lemma, thickness window |
| `Stitch` | 117 | 17 | exact covering arithmetic by `decide` |
| `MasterAssembly` | 114 | 4 | the two master theorems |
| `Witness` | 81 | 5 | witnesses over the rationals |
| root | 26 | 0 | imports and axiom report |
| total | 1077 | 100 | |

Table 3: modules of the Lean development.

The main statements are `area_mono`, `weyl_mono`, `area_additive` and `nu_integral_identity` for the geometry, `mathieu_count_mono`, `box_lemma` and `h_window` for the spectral reduction, `thin_two_regime` for the split of Theorem \ref{thm:thin}, and the two masters. `fixed_mu1_master` derives, from a `FixedMu1Certificates` structure, that `PolyaAt S k m0 (m0+h)` holds for all $0<h\le1$ and $k\ge0$, and `box2d_master` does the same for the box from `Box2DCertificates`.

The module `Stitch` checks by `decide`, in exact integer arithmetic, that the cover of $(0,1]$ in units of $10^{-9}$ sums to $10^9$, that 40 boxes of 6,250,000 units cover $[0.75,1.0]$, that the thresholds lie in $[171,288]$, the run counts $79+124=203$, $79+74=153$ and $124+84=208$, and the two-dimensional geometry in units of $10^{-6}$, including $275\times10^6\le651^3$.

`lake build` exits with code 0 and reports "Build completed successfully (16 jobs)" with no warnings. There is no `sorry`, no `native_decide` and no new axiom, and `lake env leanchecker PolyaConfocal` replays the development in the kernel with exit code 0. The axiom report shows that the masters, the lemmas, `thin_two_regime` and `Stitch` depend on no axioms, and the witnesses only on `propext` and `Quot.sound`. The witnesses instantiate the certificate structures with a trivial spectral model, which shows that the hypotheses are jointly satisfiable, so the masters are not vacuous; they say nothing about the true Mathieu spectrum, which is the job of the C certificates.

# Concluding remarks {#sec.concluding}

Pólya's inequality (P) holds for every frequency $k\ge0$ on the confocal elliptic annuli $\mu_1=\frac12$, $h\in(0,1]$, including the thin limit $h\to0^+$, and on an open box of shapes around $(\mu_1,\mu_2)=(0.5,1.5)$. Separation into Mathieu equations and domain monotonicity reduce each family to corner checks; a thin-ring theorem, a large-frequency tail and a finite window certifier cover all frequencies. The certificates give byte-identical outputs at -O0 and -O2 without fused multiply-add, and a Lean 4 assembly replayed by the kernel checks the case split and the covering arithmetic.

# Code and data {#sec.code}

The code and data are archived at https://github.com/mik-tf/polya-confocal-elliptic-annuli (DOI: 10.5281/zenodo.25392296). The repository contains:

- `code/`: the C99 certificates for the thin limit, the tail and the finite windows, the Python drivers and the coverage script;
- `code/data`: the window plans, the tail box tables and the certificate outputs, with the SHA-256 digests of Section 6;
- `lean/`: the Lean 4 assembly of Section 7;
- `figures/`: the script that draws Figure 1 and its output;
- `intro/`: a plain-language companion introduction.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Nikolai Filonov, Michael Levitin, Iosif Polterovich and David Sher, whose proof for the disk [FLPS23] is the starting point of this work.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, figures, literature search and drafting.

# References {#sec.references .unnumbered}

[DLMF28] NIST Digital Library of Mathematical Functions, Chapter 28, "Mathieu Functions and Hill's Equation". https://dlmf.nist.gov/28

[dMU21] L. de Moura, S. Ullrich, "The Lean 4 theorem prover and programming language", in: Automated Deduction, CADE 28, Lecture Notes in Computer Science 12699, Springer, 2021, 625-635. https://doi.org/10.1007/978-3-030-79876-5_37

[FLP21] P. Freitas, J. Lagacé, J. Payette, "Optimal unions of scaled copies of domains and Pólya's conjecture", Ark. Mat. 59 (2021), 11-51.

[FLPS23] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Euclidean balls", Invent. Math. 234 (2023), 129-169; arXiv:2203.07696. https://doi.org/10.1007/s00222-023-01198-1

[FLPS26a] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Dirichlet eigenvalues of annuli", J. London Math. Soc. 113 (2026), e70425; arXiv:2505.21737. https://doi.org/10.1112/jlms.70425

[Kel66] R. Kellner, "On a theorem of Pólya", Amer. Math. Monthly 73 (1966), 856-858.

[Lan37] R. E. Langer, "On the connection formulas and the solutions of the wave equation", Phys. Rev. 51 (1937), 669-676.

[Lap97] A. Laptev, "Dirichlet and Neumann eigenvalue problems on domains in Euclidean spaces", J. Funct. Anal. 151 (1997), 531-545.

[McL47] N. W. McLachlan, "Theory and Application of Mathieu Functions", Oxford University Press, Oxford, 1947.

[Olv74] F. W. J. Olver, "Asymptotics and Special Functions", Academic Press, New York, 1974.

[Pol54] G. Pólya, "Mathematics and Plausible Reasoning", Princeton University Press, Princeton, 1954.

[Pol61] G. Pólya, "On the eigenvalues of vibrating membranes", Proc. London Math. Soc. (3) 11 (1961), 419-433. https://doi.org/10.1112/plms/s3-11.1.419

[TW26] Q. Tang, Z. Wang, "Strict Dirichlet Pólya Inequality for Simply Connected Planar Domains", arXiv:2610.13139 (2026).

[Wey12] H. Weyl, "Das asymptotische Verteilungsgesetz der Eigenwerte linearer partieller Differentialgleichungen", Math. Ann. 71 (1912), 441-479.

\newpage

# Version history {#sec.history .unnumbered}

**Version 1.0.2 (18 December 2026).** Added the repository URL to the citation file, updated the title-page colophon and companion introduction to show the Zenodo concept DOI, and rebuilt both PDFs. No theorem, constant or threshold changed.

**Version 1.0.1 (18 December 2026).** Stamped the Zenodo concept DOI in the code section, citation file and README.

**Version 1.0 (18 December 2026).** First public release.
