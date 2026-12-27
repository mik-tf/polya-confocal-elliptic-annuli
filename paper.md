---
title: "Dirichlet Pólya's Conjecture on a Fixed-Inner-Ellipse Slice and an Open Box of Confocal Elliptic Annuli"
description: "A computer-assisted proof of Dirichlet Pólya's inequality on the confocal elliptic annulus slice mu_1 = 1/2, h in (0, 1] and an open two-dimensional box around (0.5, 1.5), certified by zero-libm hardware directed-rounding C99 interval arithmetic and a Lean 4 assembly."
author: "Michaël Perreault"
date: "2026-12-19"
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

**Abstract.** We prove Pólya's conjecture $N(k)\le |\Omega|k^2/(4\pi)$ for the Dirichlet Laplacian on confocal elliptic annuli $\Omega(\mu_1,\mu_2)=\{\mu_1<\mu<\mu_2\}$ in elliptic coordinates with foci $(\pm1,0)$, for every frequency $k\ge0$, along the one-parameter fixed-inner-ellipse slice $\mu_1=\frac12$, $\mu_2=\frac12+h$ with $h\in(0,1]$ (including the thin limit $h\to0^+$), and on the open two-dimensional box $[0.49995,0.50005]\times[1.49999,1.50001]$ around $(\mu_1,\mu_2)=(0.5,1.5)$. The Laplacian separates into Mathieu equations, so the counting function is a finite sum of Mathieu branch counts. Domain monotonicity in $(\mu_1,\mu_2)$ reduces any box of shapes to a thick-corner eigenvalue count against a thin-corner Weyl term. Three certified components then cover all frequencies: a thin-ring theorem combining a frozen-width lattice bound, a uniform all-$q$ angular Mathieu phase bound, and a windowed radial Langer turning-point bound; a large-frequency Langer-Schwarzian tail with explicit Euler-Maclaurin remainders; and a finite-window interval certifier based on infinite-dimensional Mathieu Sturm counts with a Haynsworth Schur-complement tail pad and outward-rounded Prüfer propagation. Every certificate is a standalone C99 program using zero-`libm` hardware IEEE-754 directed-rounding interval arithmetic (zero `libm.so.6` linkage, zero fused multiply-add instructions, byte-identical output at `-O0` and `-O2`), and a standalone Lean 4 assembly of 100 theorems checks the case split and covering arithmetic with no axioms beyond the Lean core. Version 2.0 corrects three statements of version 1.0.2 and upgrades all numerical certificates to zero-libm hardware directed-rounding interval arithmetic; see the Version history.

**Keywords.** Pólya's conjecture; Dirichlet Laplacian; confocal elliptic annuli; Mathieu functions; interval arithmetic; computer-assisted proof; Lean 4.

*Version 2.0, 2026-12-19. DOI: 10.5281/zenodo.25392296. This work is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

# Introduction {#sec.intro}

Let $\Omega\subset\mathbb{R}^2$ be a bounded domain with Dirichlet eigenvalues $0<\lambda_1\le\lambda_2\le\cdots$ and counting function $N(k)=\#\{j:\lambda_j\le k^2\}$. Weyl's law [Wey12] gives $N(k)\sim\mathcal{W}(k)=|\Omega|k^2/(4\pi)$ as $k\to\infty$. Pólya [Pol54] conjectured that the leading term is an upper bound:
$$N(k)\le\mathcal{W}(k)=\frac{|\Omega|}{4\pi}\,k^2\qquad\text{for all }k\ge0.\tag{P}$$
He proved (P) for domains that tile the plane [Pol61], and Kellner [Kel66] extended the tiling argument. The Li-Yau inequality and its Riesz mean refinements [Lap97] give (P) up to a constant factor. Freitas, Lagacé and Payette [FLP21] treated unions of scaled copies of a domain. The disk, the most symmetric domain of all, stayed open for sixty years until Filonov, Levitin, Polterovich and Sher [FLPS23] proved (P) for it, with certified enclosures of Bessel phases and a lattice point count. The same authors then treated round annuli [FLPS26a], and Tang and Wang [TW26] proved a strict form for simply connected planar domains.

Confocal elliptic annuli are the next separable planar family. In elliptic coordinates the Laplacian separates into the angular and radial Mathieu equations [McL47, DLMF28], the domain has two shape parameters $(\mu_1,\mu_2)$, and there is no rotational symmetry, so the angular eigenvalues depend on the frequency. As $\mu_1\to0$ the inner ellipse degenerates to the focal segment, and as $\mu_2-\mu_1\to0$ the ring becomes thin and the first eigenvalue blows up.

Write $\Omega(\mu_1,\mu_2)$ for the region $\mu_1<\mu<\mu_2$ and $h=\mu_2-\mu_1$ for its thickness. Our results cover two specific subsets of the two-parameter $(\mu_1,\mu_2)$ shape plane: a full one-parameter slice at fixed inner ellipse $\mu_1=\frac12$ reaching the thin limit $h\to0^+$, and an open two-dimensional box around $(0.5,1.5)$. The full two-parameter plane of all confocal elliptic annuli is not proved here.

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

Both theorems hold uniformly over uncountable sets of shapes rather than isolated sample domains, and Theorem \ref{thm:fixedmu1} reaches the singular thin limit $h\to0^+$. Every numerical bound in the proof, from the base lattice, angular Mathieu and Airy constants through the thin-ring scan, the Langer tail and the finite-window marches, is certified by standalone C99 programs using zero-`libm` hardware IEEE-754 directed-rounding interval arithmetic, and a standalone Lean 4 assembly checks that the certified pieces cover the stated parameter and frequency ranges.

**Plan.** Section 2 separates variables and proves the area formula and the monotonicity lemmas that reduce a box of shapes to two corners. Section 3 derives the base lattice, angular Mathieu and radial Airy/Langer bounds and proves the thin-ring theorem. Section 4 derives the Langer-Schwarzian radial reduction, the row-averaged leading coefficient and the effective Euler-Maclaurin remainder for the large-frequency tail. Section 5 specifies the finite-window interval Sturm and Prüfer certifier and proves Theorems \ref{thm:fixedmu1} and \ref{thm:box2d}. Section 6 details the zero-`libm` hardware directed-rounding arithmetic and reproducibility records, and Section 7 summarizes the Lean 4 assembly.

# Separation of variables and monotonicity {#sec.sep}

## Elliptic coordinates and Mathieu equations {#sec.sep.coords}

We use $x=\cosh\mu\cos\nu$, $y=\sinh\mu\sin\nu$ with foci $(\pm1,0)$, $\mu\ge0$ and $\nu\in[0,2\pi)$. The metric is $(\sinh^2\mu+\sin^2\nu)(d\mu^2+d\nu^2)$, so the Helmholtz equation $\Delta u+k^2u=0$ becomes
$$u_{\mu\mu}+u_{\nu\nu}+k^2(\sinh^2\mu+\sin^2\nu)\,u=0.$$
With $q=k^2/4$ and $u=M(\mu)\Phi(\nu)$ this separates into the angular and radial Mathieu equations
$$\Phi''+(a-2q\cos2\nu)\Phi=0,\qquad M''-(a-2q\cosh2\mu)M=0.$$
The $2\pi$-periodic angular operator $L_q=-d^2/d\nu^2+2q\cos2\nu$ splits into four orthogonal parity subspaces: $\mathrm{ce}_{2m}(\nu,q)$ and $\mathrm{ce}_{2m+1}(\nu,q)$ with characteristic values $a_m(q)$, $m\ge0$, and $\mathrm{se}_{2m+1}(\nu,q)$ and $\mathrm{se}_{2m+2}(\nu,q)$ with characteristic values $b_m(q)$, $m\ge1$. Denote the merged increasing sequence of $2\pi$-periodic eigenvalues of $L_q$ by $a_{(0)}(q)\le a_{(1)}(q)\le\cdots$, and write $M(b,q)=\#\{j:a_{(j)}(q)\le b\}$ for the angular counting function.

For each separation constant $a$, the radial operator $R_{a,q}=-d^2/d\mu^2+a-2q\cosh2\mu$ with Dirichlet conditions $M(\mu_1)=M(\mu_2)=0$ is a regular Sturm-Liouville problem on $[\mu_1,\mu_2]$. Writing $Z(a,q)=\#\{\text{Dirichlet eigenvalues }\le0\text{ of }R_{a,q}\}$, the Hellmann-Feynman monotonicity of the eigenvalue branches in $k$ gives
$$N(k)=\sum_{j\ge0}Z(a_{(j)}(q),q),\qquad q=\frac{k^2}{4},$$
where only finitely many terms are nonzero because $Z(a,q)=0$ whenever $a\ge 2q\cosh2\mu_2$. Moreover $a\mapsto Z(a,q)$ is nonincreasing, since adding a positive constant shifts the radial spectrum upward.

## The area formula {#sec.sep.area}

```{=latex}
\begin{lemma}[area]\label{lem:area}
```

*$|\Omega(\mu_1,\mu_2)|=\frac{\pi}{2}(\sinh2\mu_2-\sinh2\mu_1)$. With $S=\sinh2\mu_2-\sinh2\mu_1$ the Weyl term is $\mathcal{W}(k)=k^2S/8=qS/2$.*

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

The count is a finite sum of branch counts, each nondecreasing in $k$. A sum of termwise ordered values is ordered, so upper bounds on the branch counts transfer to $N$; this is the Mathieu sum monotonicity formalized in the Lean assembly. The two lemmas combine into the reduction that makes shape intervals and boxes tractable.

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

*Let $\mu_1=\frac12$ and $\delta_0=0.0305$. For every $h\in(0,\delta_0]$ and every $k\ge0$ the annulus $\Omega(\frac12,\frac12+h)$ satisfies (P).*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-thin
label: PROVED
-->

As $h\to0^+$ the first Dirichlet eigenvalue grows like $(\pi/h)^2$ while the area tends to zero, so no fixed grid in $h$ can reach the limit. Because the outer boundary $\mu_2=\frac12+h$ moves with $h$, we derive four explicit building blocks: a frozen-width lattice constant $c_0$, an all-$q$ angular Mathieu phase error bound $E_{\rm row}$, a frozen-potential low-frequency bound (Lemma \ref{lem:thmW}), and a high-frequency radial Langer/Airy bound (Lemmas \ref{lem:radial-thin} and \ref{lem:thmW2}). Combining them on cells in $h$ with constants taken at the worst corner of each cell closes $(0,\delta_0]$ uniformly for all $k\ge0$.

## Frozen-width lattice constant {#sec.thin.lattice}

For $x\ge0$ define the quarter-disk lattice defect
$$D_1(x)=\frac{\pi}{4}x^2-\sum_{1\le n\le x}\sqrt{x^2-n^2}.$$

```{=latex}
\begin{lemma}[frozen-width lattice bound]\label{lem:c0}
```

*Let $c_0=\inf_{x\ge1}D_1(x)/x$. Then $c_0\in[0.381007808258,0.381007808344]$, $2c_0^2\le0.290333900038$, and for every $x\ge0$,*
$$D_1(x)\ge c_0x-\frac{c_0^2}{\pi}.$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-c0
label: PROVED
-->

```{=latex}
\begin{proof}
```

Let $f(t)=\sqrt{x^2-t^2}$ on $[0,x]$. Since $f$ is strictly decreasing and concave on $[0,x]$, the trapezoidal rule on each unit interval $[n-1,n]$ ($1\le n\le m=\lfloor x\rfloor$) underestimates the integral:
$$\int_0^m f(t)\,dt\ge\frac{f(0)+f(m)}{2}+\sum_{n=1}^{m-1}f(n)=\frac{x}{2}-\frac{f(m)}{2}+\sum_{n=1}^m f(n).$$
Writing $s=x-m\in[0,1)$, the remaining tail integral on $[m,x]$ satisfies $\int_m^x f(t)\,dt\ge\frac{s}{2}f(m)$ by concavity of $f$ (the triangle under the chord from $(m,f(m))$ to $(x,0)$). Adding both inequalities and using $\int_0^x f(t)\,dt=\frac{\pi}{4}x^2$ and $f(m)=\sqrt{s(2x-s)}$ gives
$$D_1(x)\ge\frac{x}{2}-\frac{1-s}{2}\sqrt{s(2x-s)}\ge\frac{x}{2}-\frac{1-s}{2}\sqrt{2xs}.$$
Maximizing $(1-s)\sqrt{s}$ on $[0,1]$ yields $\frac{2}{3\sqrt{3}}$ at $s=\frac13$, hence for every $x\ge1$,
$$\frac{D_1(x)}{x}\ge\frac12-\frac{\sqrt{2}}{3\sqrt{3}\,\sqrt{x}}.$$
For $x\ge16$ this gives $D_1(x)/x\ge\frac12-\frac{\sqrt{2}}{12\sqrt{3}}\ge0.431958>0.382$. On the compact interval $[1,16]$, both $\frac{\pi}{4}x^2$ and the lattice sum $\sum_{1\le n\le x}\sqrt{x^2-n^2}$ are nondecreasing in $x$, so on any subinterval $[a,b]$ we have $\frac{\pi}{4}a^2-S(b)\le D_1(x)\le\frac{\pi}{4}b^2-S(a)$. Zero-`libm` directed-rounding branch-and-bound on $[1,16]$ (`pass3_thin_ring_cert.c`) certifies $c_0\in[0.381007808258,0.381007808344]$ and $2c_0^2\le0.290333900038$. Finally, for $x\ge1$ we have $D_1(x)\ge c_0x\ge c_0x-c_0^2/\pi$, while for $x\in[0,1)$ the sum is empty so $D_1(x)=\frac{\pi}{4}x^2$ and $\min_{x\ge0}(\frac{\pi}{4}x^2-c_0x)=-c_0^2/\pi$.

```{=latex}
\end{proof}
```

## Uniform angular Mathieu phase bound {#sec.thin.angular}

Let $F(b,q)=\frac{1}{\pi}\int_0^{2\pi}\sqrt{(b-2q\cos2\nu)_+}\,d\nu$ be the semiclassical angular phase integral for $L_q=-d^2/d\nu^2+2q\cos2\nu$.

```{=latex}
\begin{lemma}[angular Mathieu phase bound, all $q\ge0$]\label{lem:angB}
```

*For every $q\ge0$ and every $b\in\mathbb{R}$ (with $\alpha=b/q$ for $q>0$),*
$$M(b,q)-F(b,q)\le E(\alpha),$$
*where $E(\alpha)=0$ for $\alpha\le-2$ and, on the five intervals $[-2,0)$, $[0,\frac74)$, $[\frac74,2)$, $[2,\frac94)$ and $[\frac94,\infty)$,*
$$E_0=2.874192327,\quad E_1=3.292826966,\quad E_2=3.287270635,\quad E_3=2.286207596,\quad E_4=1.154973783.$$
*In particular, $M(b,q)-F(b,q)\le E_{\rm row}=3.292826966$ uniformly for all $q\ge0$ and $b\in\mathbb{R}$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-angB
label: PROVED
-->

```{=latex}
\begin{proof}
```

For $b\le-2q$ the operator $L_q-b$ is strictly positive, so $M(b,q)=F(b,q)=0$. We split the remaining parameter range at $q=160$.

**Low and moderate $q\in[0,160]$.** On each dyadic cell $[q_0-d,q_0+d]\subset[0,160]$, Weyl perturbation gives $a_{(j)}(q)\ge a_{(j)}(q_0)-2d$ and $F(b,q)\ge F(b-2d,q_0)$, so $(j+1)-F(a_{(j)}(q),q)\le(j+1)-F(\ell_j-4d,q_0)$ for any certified lower bound $\ell_j\le a_{(j)}(q_0)$. The four Mathieu parity families are represented as infinite symmetric tridiagonal (Jacobi) matrices in the normalized Fourier basis; for any truncation size $N$ with $m=\mathrm{nb}(f,N)$ and $m^2-x-2q>0$, Gershgorin's bound on the tail block and Haynsworth's inertia additivity theorem certify the exact eigenvalue count $\#\{\lambda(A_f)<x\}$ via interval $LDL^T$ pivots with a Schur-complement tail pad $s\in[0,q^2/(m^2-x-2q)]$. Above a cutoff index $2m_t+1$ with $4m_t+8>2q$, $2m_t+3\ge2q$ and $X_m=(m+1)^2-\varepsilon_m>2q$ ($\varepsilon_m=q^2/(4m+8-2q)$), a direct Taylor expansion of $F$ gives the decreasing tail majorant
$$(j+1)-F(a_{(j)}(q),q)\le 1+\frac{2\varepsilon_m}{(m+1)+\sqrt{X_m}}+\frac{q^2}{2X_m^{3/2}}+\frac{15q^4}{32(X_m-2q)^{7/2}}.$$
Running this zero-`libm` cell-and-tail certifier (`pass5_all_q_lemma_b_cert.c`) over $[0,160]$ certifies $M(b,q)-F(b,q)\le 1.049995410$, which lies strictly below every $E_r$.

**Large $q\ge160$.** Write $\alpha=b/q$, $\sigma=\sqrt{q}\ge\sqrt{160}$, $v=\alpha-2\cos2\nu$, $\beta=2-\alpha$, and $\gamma=2+\alpha$, so that $\sin2\nu=\frac12\sqrt{(\beta+v)(\gamma-v)}$. For any cutoff $\lambda\in(0,\gamma)$, split the classically allowed set $\{v>0\}$ into the turning-point zone $\{0<v<\lambda\}$ (where we cap the potential from above by $q\lambda$) and the smooth zone $G=\{v\ge\lambda\}$ (where modified Prüfer angle $\theta$ with $\cot\theta=\Phi'/((qv)^{1/2}\Phi)$ satisfies $\theta'=\sqrt{qv}+\frac{v'}{4v}\sin2\theta$, and $|v'|/(4v)=\frac{\sin2\nu}{v}$ is integrated by parts against $\sqrt{v}$). Comparing with the Neumann-cut count at the barrier tops in the librating regime $\alpha\in(-2,2)$ and the Haupt rotation number in the rotating regime $\alpha\ge2$ gives
$$M(b,q)-F(b,q)\le C_{\rm reg}+\frac{4}{\pi}H(\lambda),\qquad H(\lambda)=\sigma\hat{J}(\lambda)+\sigma^{-1}\max_{v\ge\lambda}\frac{\sin2\nu}{v^{3/2}},$$
with $C_{\rm reg}=2$ for $\alpha\in(-2,2)$, $C_{\rm reg}=1$ for $\alpha\ge2$, and
$$\hat{J}(\lambda)=\frac12\int_{\max(0,-\beta)}^{\lambda}\frac{\sqrt{\lambda}-\sqrt{v}}{\sqrt{(\beta+v)(\gamma-v)}}\,dv.$$
Evaluating $H(\lambda)$ across the three regimes with zero-`libm` directed-rounding interval arithmetic (`pass6_mathieu_large_q_olver_cert.c`) yields:
(A) for $\alpha\in(-2,0]$, choosing $\lambda$ analytically gives $H\le 2/\sqrt{6\sqrt{2}}$ and $E_0\le2.874192327$;
(B) for $\alpha\in[0,2)$, setting $\lambda=\beta r$ and $Y=\sigma\beta$ yields
$$H\le\frac{Y\,i(r)}{2\sqrt{\gamma-\lambda}}+\frac{\sqrt{\gamma}\sqrt{1+r}}{2Yr^{3/2}},\qquad i(r)=\sqrt{r(1+r)}-2\sqrt{r}+\mathrm{arsinh}\sqrt{r}\le\min\bigl(r,\tfrac13 r^{3/2}\bigr),$$
certified over 256 $\beta$-slabs with Weber tail $Y\le 2^{-10}$, geometric $Y$-cells of ratio $1.001$, and Airy tail $Y\ge 2^{16}$, giving $E_1\le3.292826966$ on $[0,\frac74]$ and $E_2\le3.287270635$ on $[\frac74,2)$;
(R) for $\alpha\ge2$, taking $\lambda=2/\sigma$ gives $H\le\frac{1}{\sqrt{4-2/\sqrt{160}}}+\frac12$ and $E_3\le2.286207596$; for $\alpha\ge\frac94$ the turning zone can be taken empty, giving $H\le\frac{2/(3\sqrt{3})}{(\alpha-2)\sqrt{160}}$ and $E_4\le1.154973783$. Taking the maximum over all regimes gives $E_{\rm row}=3.292826966$.

```{=latex}
\end{proof}
```

## Frozen-potential low-frequency bound {#sec.thin.thmW}

Let $I(\mu)=\int_0^{2\pi}\sqrt{\sinh^2\mu+\sin^2\nu}\,d\nu$ be the perimeter integral of the confocal ellipse at parameter $\mu$, and set $c_{\rm row}(\mu)=c_0I(\mu)/\cosh\mu$.

```{=latex}
\begin{lemma}[frozen-potential bound, Theorem W]\label{lem:thmW}
```

*For any $\mu_1<\mu_2$ with $h=\mu_2-\mu_1$ and any $k\ge0$, set $R=\frac{kh\cosh\mu_2}{\pi}$. If $R<1$ then $N(k)=0$. For all $R\ge1$,*
$$h\bigl(\mathcal{W}(k)-N(k)\bigr)\ge R\bigl(c_{\rm row}(\mu_2)-E_{\rm row}h\bigr)-2c_0^2-\frac{\pi^2}{2}h\tanh(\mu_2)\,R^2.$$
*In particular, whenever $a=c_{\rm row}(\mu_2)-E_{\rm row}h$, $b=\frac{\pi^2}{2}h\tanh\mu_2$ satisfy $a-b-2c_0^2\ge0$ and $a^2>8bc_0^2$, Pólya's inequality (P) holds for all $k\le K_W(\mu_2,h)=\frac{\pi R_+}{h\cosh\mu_2}$, where $R_+=\frac{a+\sqrt{a^2-8bc_0^2}}{2b}$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-thmW
label: PROVED
-->

```{=latex}
\begin{proof}
```

Replacing the increasing radial potential $2q\cosh2\mu$ on $[\mu_1,\mu_2]$ by its maximum $2q\cosh2\mu_2$ lowers all radial eigenvalues, so $Z(a,q)\le\bigl\lfloor\frac{h}{\pi}\sqrt{(2q\cosh2\mu_2-a)_+}\bigr\rfloor$. Since $a_{(0)}(q)\ge-2q$ and $2q(\cosh2\mu_2+1)=4q\cosh^2\mu_2=k^2\cosh^2\mu_2$, no radial mode exists when $R=\frac{kh\cosh\mu_2}{\pi}<1$, giving $N(k)=0$. For $R\ge1$, swapping the order of summation over the radial index $n\ge1$ yields
$$N(k)\le\sum_{n=1}^{\lfloor R\rfloor}M\Bigl(2q\cosh2\mu_2-\frac{n^2\pi^2}{h^2},\,q\Bigr).$$
Applying Lemma \ref{lem:angB} to each of the $\lfloor R\rfloor\le R$ rows gives
$$N(k)\le R\,E_{\rm row}+\frac{1}{\pi}\int_0^{2\pi}\sum_{n=1}^{\lfloor R\rfloor}\sqrt{\Bigl(k^2(\sinh^2\mu_2+\sin^2\nu)-\frac{n^2\pi^2}{h^2}\Bigr)_+}\,d\nu.$$
Put $x(\nu)=\frac{kh}{\pi}\sqrt{\sinh^2\mu_2+\sin^2\nu}$. Then the integrand equals $\frac{\pi}{h}\sum_{1\le n\le x(\nu)}\sqrt{x(\nu)^2-n^2}=\frac{\pi}{h}\bigl(\frac{\pi}{4}x(\nu)^2-D_1(x(\nu))\bigr)$. Integrating $\frac{\pi^2}{4h}x(\nu)^2=\frac{k^2h}{4}(\sinh^2\mu_2+\sin^2\nu)$ over $\nu\in[0,2\pi]$ yields the frozen Weyl term $\mathcal{W}_{\rm frz}(k)=\frac{k^2h}{4}\cosh2\mu_2$. By Lemma \ref{lem:c0},
$$\frac{1}{h}\int_0^{2\pi}D_1(x(\nu))\,d\nu\ge\frac{1}{h}\int_0^{2\pi}\Bigl(c_0x(\nu)-\frac{c_0^2}{\pi}\Bigr)\,d\nu=\frac{R\,c_{\rm row}(\mu_2)-2c_0^2}{h}.$$
Finally, by Taylor's theorem on $\sinh2\mu$ around $\mu_2$ (with $\frac{d^2}{d\mu^2}\sinh2\mu=4\sinh2\mu\le4\sinh2\mu_2$ on $[\mu_1,\mu_2]$),
$$\sinh2\mu_2-\sinh2\mu_1\ge 2h\cosh2\mu_2-2h^2\sinh2\mu_2,$$
so $\mathcal{W}_{\rm frz}(k)-\mathcal{W}(k)\le\frac{k^2h^2}{4}\sinh2\mu_2=\frac{\pi^2}{2}\tanh(\mu_2)R^2$. Combining the three estimates and multiplying by $h$ proves the inequality. Because the right-hand side is concave in $R$ and nonnegative at $R=1$ and $R=R_+$, it is nonnegative for all $R\in[1,R_+]$.

```{=latex}
\end{proof}
```

## Radial turning-point bound and Theorem $W''$ {#sec.thin.radial}

For the radial equation $M''+(V(\mu)-b)M=0$ with $V(\mu)=2q\cosh2\mu$ on $[\mu_1,\mu_2]$, write $\psi(b,q)=\frac{1}{\pi}\int_{\mu_1}^{\mu_2}\sqrt{(V(\mu)-b)_+}\,d\mu$ for the radial phase integral.

```{=latex}
\begin{lemma}[Airy soft-wall constant and windowed radial bound]\label{lem:radial-thin}
```

*Let $\mathrm{Ai}(-x)=M(x)\cos\theta(x)$, $\mathrm{Bi}(-x)=M(x)\sin\theta(x)$, $\omega(x)=\frac{\pi}{4}-\theta(x)$, and $D(x)=\omega(x)-\frac23x^{3/2}$ for $x\ge0$. Then $\tau_{\rm TP}=\frac14+\frac{1}{\pi}\sup_{x\ge0}D(x)\le0.255752102<0.255761394$ and $\tau_V=\frac{1}{\pi}(\sup_{x\ge0}D-\inf_{x\ge0}D)\le0.089086244$. Moreover, for any ring $\Omega(\mu_1,\mu_2)$ with thickness $h\in(0,H]$, setting $S_1=4\sinh2\mu_1$, $S_2=4\sinh2\mu_2$, $C=\cosh2\mu_2$, we have for every $q\ge0$ and $b\in\mathbb{R}$:*
$$Z(b,q)\le\psi(b,q)+\tau^*(H),$$
*where $\tau^*(H)=\sup_{q\ge0}\min\bigl(\tau_{\rm chord}(q,H),\,\tau_{\rm win}(q,H)\bigr)$ combines the convex chord bound*
$$\tau_{\rm chord}(q,H)=\tau_{\rm TP}+\frac14\sqrt{qC}\,H^2$$
*and the windowed Olver-Langer bound $\tau_{\rm win}(q,H)=\inf_{Z_f,\ell}\bigl(\frac14+\frac{\phi_s(Z_f)}{\pi}+C_W+\frac{E}{\pi}\bigr)$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-radial-thin
label: PROVED
-->

```{=latex}
\begin{proof}
```

**Airy constants.** On $[0,10]$ with step $1/4096$ (40,960 cells), degree-70 interval Maclaurin series for $\mathrm{Ai}(-x),\mathrm{Ai}'(-x),\mathrm{Bi}(-x),\mathrm{Bi}'(-x)$ with Wronskian check $\mathrm{Ai}\,\mathrm{Bi}'-\mathrm{Ai}'\,\mathrm{Bi}=1/\pi$ at every node enclose $D(x)$; on $[10,\infty)$ a modified Prüfer tail bound controls $|D(x)-D(10)|$ (`pass7_radial_lemma_b_cert.c`, zero-`libm`), certifying $K_{\rm up}\le0.018070759$, $K_{\rm lo}\ge-0.261801931$, $\tau_{\rm TP}\le0.255752102<0.255761394$, and $\tau_V\le0.089086244$.

**Chord bound.** Since $V''(\mu)=8q\cosh2\mu\in(0,8qC]$, $V$ is strictly convex on $[\mu_1,\mu_2]$, so its linear chord $L(\mu)\ge V(\mu)$ satisfies $0\le L(\mu)-V(\mu)\le 4qC(\mu-\mu_1)(\mu_2-\mu)$. Sturm comparison with the scale-free linear Airy equation $y''+(L(\mu)-b)y=0$ gives $Z(b,q)\le\psi_L(b,q)+\tau_{\rm TP}$, and subadditivity $\sqrt{L-b}-\sqrt{(V-b)_+}\le\sqrt{L-V}\le2\sqrt{qC}\sqrt{(\mu-\mu_1)(\mu_2-\mu)}$ integrates over $[\mu_1,\mu_2]$ to $\frac{1}{\pi}\cdot 2\sqrt{qC}\cdot\frac{\pi h^2}{8}=\frac14\sqrt{qC}\,h^2$.

**Windowed Olver-Langer bound.** If $b\ge V(\mu_2)$ then $Z=0$; if $b\le V(\mu_1)$ there is no turning point and the allowed-zone constant is $|K_{\rm lo}|/\pi<0.0834<\frac14$. When a turning point $\mu^*\in(\mu_1,\mu_2)$ lies inside the ring, fix an Airy cutoff $Z_f\in\{1.5,2.0,2.5,3.0,4.0\}$ and a right window width $\ell\in(0,H]$, set $\ell_f=Z_f(S_2q)^{2/3}/(S_1q)$ and $U=\min(\ell+\ell_f,H)$, $d_0=\min(\ell_f,H)$, and form the window $[a,m]=[\max(\mu_1,\mu^*-\ell_f),\min(\mu^*+\ell,\mu_2)]$. In the forbidden zone $[\mu_1,a]$ Riccati comparison against the Airy barrier $-\mathrm{Ai}'/\mathrm{Ai}\le\sqrt{z}+\frac{1}{4z}$ (subject to the explicit side checks $R_t\le\sqrt{Z_f}$ and $D<\sqrt{Z_f}$, where $R_t=\frac{5}{16}Z_f^{-5/2}+\frac{2qC}{(S_1q)^{4/3}Z_f^{3/2}}$ and $D=\frac{\min(1,2CU/\sinh2\mu_1)}{4Z_f}+R_t$) bounds the start-angle defect by $\phi_s/\pi\le\frac{\mathrm{Ai}(Z_f)}{4\pi Z_f^{3/2}\mathrm{Bi}(Z_f)}$ (and $\phi_s=0$ on a $q$-cell $[q_l,q_h]$ only when the cell lower bound $\ell_{f,{\rm lo}}=\ell_f(q_h)\ge H$, which guarantees $\ell_f(q)\ge H$ throughout $[q_l,q_h]$). Across $[a,m]$ the Langer-Olver angle frame shear satisfies
$$C_W\le\frac{16qC}{\pi\sqrt{S_1q}}\left(\frac{d_0U^{3/2}}{3}+\frac{U^{5/2}}{15}\right),$$
and to the right of $m$ the Schwarzian error satisfies $E\le\frac{5S_2q}{24(S_1q\ell)^{3/2}}$ (and $E=0$ when $\ell\ge H$). Summing these contributions yields $Z(b,q)\le\psi(b,q)+\frac14+\frac{\phi_s}{\pi}+C_W+\frac{E}{\pi}$. For $q\ge Q_{\rm big}=10^{16}$, scaling $\ell\propto q^{-1/4}$ and $\ell_f\propto q^{-1/3}$ makes every term nonincreasing in $q$ once $\ell+\ell_f<H$, so a single cell at $Q_{\rm big}$ bounds $[Q_{\rm big},\infty)$, while ratio-$1.1$ cells cover $[10^{-3},Q_{\rm big}]$.

```{=latex}
\end{proof}
```

```{=latex}
\begin{lemma}[high-frequency thin-ring bound, Theorem $W''$]\label{lem:thmW2}
```

*Let $\mu_1>0$, $h=\mu_2-\mu_1>0$, and suppose $Z(b,q)\le\psi(b,q)+\tau$ holds for all $b\in\mathbb{R}$ and $q=k^2/4$ with $\tau\in[0,1)$. Put*
$$J_2(\mu)=\int_0^{2\pi}(\sinh^2\mu+\sin^2\nu)^{1/4}\,d\nu,\qquad L(\mu)=\int_0^{2\pi}\frac{d\nu}{\sqrt{\sinh^2\mu+\sin^2\nu}},$$
*and define*
$$\alpha=\frac{\frac12I(\mu_1)-\tau I(\mu_2)-E_{\rm row}(\sinh\mu_2-\sinh\mu_1)}{\pi},\qquad \beta=\frac{\sqrt{2}\,J_2(\mu_2)}{3\sqrt{3\pi h}},$$
$$\gamma=E_{\rm row}\tau+\sqrt{\frac{\sinh 2\mu_2}{h}}\,L(\mu_1),\qquad \eta=\frac{\pi L(\mu_1)}{2h^2}.$$
*Then for every $k>0$,*
$$\mathcal{W}(k)-N(k)\ge\alpha k-\beta\sqrt{k}-\gamma-\frac{\eta}{k}.$$
*Whenever $\alpha>0$, the right-hand side is strictly positive for every $k\ge k_0:=\frac{\beta^2}{\alpha^2}+\frac{2\gamma}{\alpha}+\sqrt{\frac{2\eta}{\alpha}}$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-thmW2
label: PROVED
-->

```{=latex}
\begin{proof}
```

Write $N(k)=\sum_{n=1}^{n_{\max}}M(\beta_n,q)$, where $\beta_n$ is the $n$-th radial threshold (the unique $b$ where $Z(b,q)$ jumps down from $n$ to $n-1$) and $n_{\max}=Z(-2q,q)\le\psi(-2q,q)+\tau$. Applying Lemma \ref{lem:angB} on each row gives
$$N(k)\le E_{\rm row}n_{\max}+\sum_{n=1}^{n_{\max}}F(\beta_n,q).$$
Since $\psi(-2q,q)=\frac{k}{\pi}\int_{\mu_1}^{\mu_2}\cosh\mu\,d\mu=\frac{k}{\pi}(\sinh\mu_2-\sinh\mu_1)$, the error sum satisfies $E_{\rm row}n_{\max}\le\frac{k}{\pi}E_{\rm row}(\sinh\mu_2-\sinh\mu_1)+E_{\rm row}\tau$.

For the phase sum, because $b\mapsto\psi(b,q)$ is strictly decreasing from $T:=\psi(-2q,q)$ to $0$ on $[-2q,V(\mu_2)]$ and $n\le\psi(\beta_n,q)+\tau$, we have $\beta_n\le b_n:=\psi^{-1}(n-\tau)$ for every $n\ge1$ with $n-\tau\le T$ (since $\tau\in[0,1)$, $n-\tau>0$ for all $n\ge1$). Interchanging summation and integration over $\nu\in[0,2\pi]$ gives
$$\sum_{n=1}^{n_{\max}}F(\beta_n,q)\le\frac{1}{\pi}\int_0^{2\pi}S_\nu\,d\nu,\qquad S_\nu:=\sum_{n=1}^{n_\nu}f_\nu(n-\tau),$$
where, setting $c_\nu:=2q\cos2\nu$ and $T_\nu:=\psi(c_\nu,q)\in(0,T]$, we define $f_\nu(t):=\sqrt{(\psi^{-1}(t)-c_\nu)_+}$ on $[0,T_\nu]$ and $n_\nu:=\lfloor T_\nu+\tau\rfloor$. By Fubini's theorem,
$$\frac{1}{\pi}\int_0^{2\pi}\left(\int_0^{T_\nu}f_\nu(t)\,dt\right)d\nu=\int_{-2q}^{V(\mu_2)}F(b,q)\bigl(-\partial_b\psi(b,q)\bigr)\,db=\mathcal{W}(k).$$
Fix $\nu\in[0,2\pi]$ and split $[0,T_\nu]$ at the turning-point threshold $t_1:=\psi(V(\mu_1),q)\in(0,T_\nu)$ (strictly less than $T_\nu$ because $V(\mu_1)=2q\cosh2\mu_1>2q\ge c_\nu$). Note that $f_\nu(0)=k\sqrt{\sinh^2\mu_2+\sin^2\nu}$ and $f_\nu(t_1)=k\sqrt{\sinh^2\mu_1+\sin^2\nu}$.

*Strict concavity on $[t_1,T_\nu]$.* On $b\in(c_\nu,V(\mu_1)]$ we have $V(\mu)>b$ on the entire interval $[\mu_1,\mu_2]$, so $f_\nu'(t)=-1/D_\nu(b(t))$ where
$$D_\nu(b):=2\sqrt{b-c_\nu}\,|\psi_b(b,q)|=\frac{1}{\pi}\int_{\mu_1}^{\mu_2}\sqrt{\frac{b-c_\nu}{V(\mu)-b}}\,d\mu.$$
For every $\mu\in[\mu_1,\mu_2]$, $\frac{d}{db}\bigl(\frac{b-c_\nu}{V(\mu)-b}\bigr)=\frac{V(\mu)-c_\nu}{(V(\mu)-b)^2}>0$, so $D_\nu(b)$ is strictly increasing in $b$. Since $b(t)$ is strictly decreasing in $t$, $f_\nu'(t)=-1/D_\nu(b(t))$ is strictly decreasing, so $f_\nu$ is strictly concave on $[t_1,T_\nu]$. Note that near $t=0$ ($b\uparrow V(\mu_2)$), $\psi(b,q)=\frac{2(V(\mu_2)-b)^{3/2}}{3\pi V'(\mu_2)}+O((V(\mu_2)-b)^{5/2})$, so $f_\nu$ is convex near $t=0$; accordingly we use only monotonicity of $f_\nu$ on $[0,t_1]$ and concavity strictly on $[t_1,T_\nu]$.

Let $N_1:=\lfloor t_1+\tau\rfloor\ge0$ and $x_1:=N_1+1-\tau\in(t_1,t_1+1]$, and set $W_{\max}:=V(\mu_2)-V(\mu_1)=k^2(\sinh^2\mu_2-\sinh^2\mu_1)$. For any $b_1\in[c_\nu,V(\mu_1)]$ with $\delta:=\psi(b_1,q)-t_1\le1$, putting $\Delta:=V(\mu_1)-b_1\ge0$ and $W(\mu):=V(\mu)-V(\mu_1)\in[0,W_{\max}]$ gives
$$1\ge\delta=\frac{1}{\pi}\int_{\mu_1}^{\mu_2}\frac{\Delta}{\sqrt{W(\mu)+\Delta}+\sqrt{W(\mu)}}\,d\mu\ge\frac{h}{\pi}\bigl(\sqrt{W_{\max}+\Delta}-\sqrt{W_{\max}}\bigr),$$
hence $\Delta\le\frac{2\pi}{h}\sqrt{W_{\max}}+\frac{\pi^2}{h^2}$. Because $f_\nu(t_1)^2-f_\nu(\psi(b_1,q))^2=\Delta$ and $f_\nu(\psi(b_1,q))\ge0$, dividing by $2f_\nu(t_1)$ gives
$$\frac12\bigl(f_\nu(t_1)-f_\nu(\psi(b_1,q))\bigr)\le\frac{\Delta}{2f_\nu(t_1)}\le\frac{\pi\sqrt{W_{\max}}}{h\,f_\nu(t_1)}+\frac{\pi^2}{2h^2 f_\nu(t_1)}.\tag{S1}$$

We now bound $S_\nu-\int_0^{T_\nu}f_\nu(t)\,dt$ in both cases for $x_1$ relative to $T_\nu$:

*Case 1: $x_1>T_\nu$.* Then $n_\nu=N_1$ and $T_\nu-t_1<x_1-t_1\le1$, so (S1) at $b_1=c_\nu$ (where $f_\nu(T_\nu)=0$) gives $\frac12 f_\nu(t_1)\le\frac{\pi\sqrt{W_{\max}}}{h\,f_\nu(t_1)}+\frac{\pi^2}{2h^2 f_\nu(t_1)}$. If $N_1=0$, then $S_\nu=0\le\int_0^{T_\nu}f_\nu+\tau f_\nu(0)$. If $N_1\ge1$, splitting $[0,T_\nu]=[0,1-\tau]\cup\bigcup_{n=2}^{N_1}[n-1-\tau,n-\tau]\cup[N_1-\tau,T_\nu]$ and using that $f_\nu$ is decreasing gives $f_\nu(1-\tau)-\int_0^{1-\tau}f_\nu\le\tau f_\nu(0)$ and $f_\nu(n-\tau)-\int_{n-1-\tau}^{n-\tau}f_\nu\le0$ for $2\le n\le N_1$, so $S_\nu-\int_0^{T_\nu}f_\nu\le\tau f_\nu(0)$. Adding $0\le-\frac12 f_\nu(t_1)+\frac{\pi\sqrt{W_{\max}}}{h\,f_\nu(t_1)}+\frac{\pi^2}{2h^2 f_\nu(t_1)}$ gives the desired pointwise bound.

*Case 2: $x_1\le T_\nu$.* Then $n_\nu\ge N_1+1$ and $x_M:=n_\nu-\tau\in[x_1,T_\nu]$. On $[x_1,x_M]\subset[t_1,T_\nu]$, strict concavity of $f_\nu$ implies that the trapezoidal rule underestimates the integral (equality when $x_1=x_M$):
$$\sum_{n=N_1+1}^{n_\nu}f_\nu(n-\tau)\le\int_{x_1}^{x_M}f_\nu(t)\,dt+\frac12 f_\nu(x_1)+\frac12 f_\nu(x_M).$$
On $[x_M,T_\nu]$ of length $s:=T_\nu-x_M\in[0,1)$, strict concavity with $f_\nu(T_\nu)=0$ gives $\int_{x_M}^{T_\nu}f_\nu(t)\,dt\ge\frac{s}{2}f_\nu(x_M)$. Moreover, since $b_{n_\nu}\le V(\mu_1)$, for every $\mu\in[\mu_1,\mu_2]$ we have $\sqrt{V(\mu)-c_\nu}-\sqrt{V(\mu)-b_{n_\nu}}\ge\frac{b_{n_\nu}-c_\nu}{2\sqrt{V(\mu_2)-c_\nu}}=\frac{f_\nu(x_M)^2}{2f_\nu(0)}$, so integrating over $[\mu_1,\mu_2]$ gives $s=\psi(c_\nu,q)-\psi(b_{n_\nu},q)\ge\frac{h}{2\pi f_\nu(0)}f_\nu(x_M)^2$, i.e. $f_\nu(x_M)\le\sqrt{\frac{2\pi s}{h}f_\nu(0)}$. Maximizing $\frac{1-s}{2}\sqrt{2s}$ on $s\in[0,1]$ (attained at $s=\frac13$) yields
$$\frac12 f_\nu(x_M)-\int_{x_M}^{T_\nu}f_\nu(t)\,dt\le\frac{1-s}{2}\sqrt{\frac{2\pi s}{h}f_\nu(0)}\le\frac{\sqrt{2}}{3\sqrt{3}}\sqrt{\frac{\pi}{h}}\sqrt{f_\nu(0)}.$$
For the remaining turning-point block $\Delta_{\rm TP}(\nu):=\sum_{n=1}^{N_1}f_\nu(n-\tau)+\frac12 f_\nu(x_1)-\int_0^{x_1}f_\nu(t)\,dt$: if $N_1=0$, then $x_1=1-\tau$ and $\Delta_{\rm TP}(\nu)\le\frac12 f_\nu(x_1)-(1-\tau)f_\nu(x_1)\le\tau f_\nu(0)-\frac12 f_\nu(x_1)$; if $N_1\ge1$, splitting $[0,x_1]=[0,1-\tau]\cup\bigcup_{n=2}^{N_1}[n-1-\tau,n-\tau]\cup[N_1-\tau,N_1+1-\tau]$ and using monotonicity of $f_\nu$ gives
$$\Delta_{\rm TP}(\nu)\le\tau f_\nu(1-\tau)+0+\left(\frac12 f_\nu(x_1)-f_\nu(x_1)\right)\le\tau f_\nu(0)-\frac12 f_\nu(x_1).$$
Substituting $-\frac12 f_\nu(x_1)=-\frac12 f_\nu(t_1)+\frac12(f_\nu(t_1)-f_\nu(x_1))$ and applying (S1) at $b_1=\psi^{-1}(x_1)$ yields, in both Case 1 and Case 2,
$$S_\nu-\int_0^{T_\nu}f_\nu(t)\,dt\le\tau f_\nu(0)-\frac12 f_\nu(t_1)+\frac{\sqrt{2}}{3\sqrt{3}}\sqrt{\frac{\pi}{h}}\sqrt{f_\nu(0)}+\frac{\pi\sqrt{W_{\max}}}{h\,f_\nu(t_1)}+\frac{\pi^2}{2h^2 f_\nu(t_1)}.$$

Dividing by $\pi$, integrating over $\nu\in[0,2\pi]$, using $\sinh^2\mu_2-\sinh^2\mu_1=\frac12(\cosh 2\mu_2-\cosh 2\mu_1)\le h\sinh 2\mu_2$ so that $\frac{\sqrt{W_{\max}}}{h f_\nu(t_1)}\le\sqrt{\frac{\sinh 2\mu_2}{h}}\frac{1}{\sqrt{\sinh^2\mu_1+\sin^2\nu}}$, and adding the angular error bound $E_{\rm row}n_{\max}$ yields
$$\mathcal{W}(k)-N(k)\ge\alpha k-\beta\sqrt{k}-\gamma-\frac{\eta}{k}.$$
Finally, suppose $\alpha>0$ and let $k\ge k_0=\frac{\beta^2}{\alpha^2}+\frac{2\gamma}{\alpha}+\sqrt{\frac{2\eta}{\alpha}}$. Since $\beta,\gamma,\eta>0$, we have $k_0>\sqrt{2\eta/\alpha}$ (so $\eta/k_0<\sqrt{\alpha\eta/2}$) and $k_0>\beta^2/\alpha^2>\beta^2/(4\alpha^2)$. Thus $g(k):=\alpha k-\beta\sqrt{k}-\gamma-\eta/k$ satisfies $g'(k)=\alpha-\frac{\beta}{2\sqrt{k}}+\frac{\eta}{k^2}>0$ for all $k\ge k_0$, and by AM-GM ($\beta\sqrt{k_0}\le\frac{\alpha}{2}k_0+\frac{\beta^2}{2\alpha}$),
$$g(k_0)\ge\frac{\alpha}{2}k_0-\frac{\beta^2}{2\alpha}-\gamma-\frac{\eta}{k_0}=\sqrt{\frac{\alpha\eta}{2}}-\frac{\eta}{k_0}>0.$$
Hence $g(k)>0$ for every $k\ge k_0$.

```{=latex}
\end{proof}
```

```{=latex}
\begin{proof}[Proof of Theorem \ref{thm:thin}]
```

Fix $\mu_1=\frac12$. On a cell $h\in[h_a,h_b]\subset(0,H]$, we evaluate every quantity of Lemmas \ref{lem:thmW}, \ref{lem:radial-thin} and \ref{lem:thmW2} at its worst endpoint: $c_{\rm row}\ge c_0I(\mu_1+h_a)/\cosh(\mu_1+h_b)$, $I(\mu_2)\le I(\mu_1+h_b)$, $J_2(\mu_2)\le J_2(\mu_1+h_b)$, $L(\mu_1)$ at $\mu_a$, $\sinh\mu_2-\sinh\mu_1\le\sinh(\mu_1+h_b)-\sinh\mu_1$, $\sinh 2\mu_2\le\sinh 2(\mu_1+h_b)$, and $\beta$, $\gamma$, $\eta$ at $h_a$.

On the first cell $(0,h_{\min}]$, with box constants frozen on $(0,h_{\min}]$, inspect the $h$-dependence of $hK_W(h)$ and $hk_0(h)$: in Lemma \ref{lem:thmW}, $a(h)=c_{\rm row}-E_{\rm row}h$ is decreasing in $h$ and $b(h)=\frac{\pi^2}{2}h\tanh(\mu_1+h_{\min})$ is increasing in $h$, so $hK_W(h)=\frac{\pi R_+(h)}{\cosh(\mu_1+h_{\min})}$ is nonincreasing in $h$; in Lemma \ref{lem:thmW2},
$$hk_0(h)=\frac{2 J_2(\mu_1+h_{\min})^2}{27\pi\alpha^2}+\frac{2\bigl(h E_{\rm row}\tau+\sqrt{h\sinh 2(\mu_1+h_{\min})}\,L(\mu_1)\bigr)}{\alpha}+\sqrt{\frac{\pi L(\mu_1)}{\alpha}}$$
is strictly increasing in $h$ (since $\alpha(h)$ is decreasing and positive while $h\gamma(h)$ is increasing). Consequently, verifying $k_0(h_{\min})\le K_W(h_{\min})$ certifies $k_0(h)\le K_W(h)$, and hence (P) for all $k\ge0$, simultaneously for every $h\in(0,h_{\min}]$ including $h\to0^+$.

The zero-`libm` certifier `pass18_thin_limit_fixed_mu1_cert.c` runs this ladder with cell step $2.5\times10^{-4}$ and certifies $\tau^*(0.03425)\le0.359687375$ and $k_0\le K_W$ on $(0,h_{\min}]$ and every cell $(h_a,h_b]\subset(0,0.03425]$ with `nfail = 0` (strictly covering $(0,0.0305]$ with $\tau^*(0.0305)\le0.348218584$ and consistency check $c_{\rm row}(0.5)\ge1.809765470$, just below the pointwise value $1.809840844$). Beyond $h=0.03425$ the lower bound $K_W$ drops below $k_0$, so the finite-window certifier of Section 5 takes over at $h=0.03025<0.0305<0.03425$.

```{=latex}
\end{proof}
```

The same cell scan with $\mu_1$ also varying in boxes of width $0.01$ shows, as a side result not used in Theorems \ref{thm:fixedmu1} and \ref{thm:box2d}, that (P) holds for $h\in(0,0.033]$ uniformly on $\mu_1\in[0.5,0.6]$.

# The large-frequency Langer tail {#sec.tail}

```{=latex}
\begin{theorem}[large-frequency tail]\label{thm:tail}
```

*For a box $\mu_1\in[a,b]$, $\mu_2\in[c,d]$ ($b<c$) there are explicit constants $c'>0$, $R_1>0$, $R_0>0$ and a threshold $K^*$, computed by zero-`libm` directed-rounding interval arithmetic from the corners of the box, such that for every $(\mu_1,\mu_2)\in[a,b]\times[c,d]$ and every $k\ge K^*$,*
$$\mathcal{W}_{(\mu_1,\mu_2)}(k)-N_{(\mu_1,\mu_2)}(k)\ge\mathcal{W}_{(b,c)}(k)-N_{(a,d)}(k)\ge c'k-R_1k^{1/3}-R_0>0.$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-tail
label: PROVED
-->

## Why Theorem $W''$ fails on thick rings {#sec.tail.obs}

Because every radial turning-point bound satisfies $\tau\ge\frac14$ and $E_{\rm row}\ge0$, the leading coefficient of Lemma \ref{lem:thmW2} obeys $\alpha\le\frac{1}{\pi}(\frac12I(\mu_1)-\frac14I(\mu_2))$, which is strictly negative as soon as $I(\mu_2)>2I(\mu_1)$. At $(0.5,1.5)$, `pass10_wpp_obstruction_cert.c` (zero-`libm`) certifies $I(0.5)\in[5.356314,5.356480]$, $I(1.5)\in[14.374122,14.374212]$, and $\alpha\le-0.291321<0$ for every $\tau\ge\frac14$ and $E_{\rm row}\ge0$. To close thick rings we must replace the uniform radial shift $\tau$ by an $\alpha$-dependent shift $\tau(\alpha)=\min(\tau_O(\alpha),\tau^*)$ and replace the uniform angular error $E_{\rm row}$ by the five-regime bound of Lemma \ref{lem:angB}.

## Sharp Langer-Schwarzian radial turning bound {#sec.tail.langer}

Write $\lambda=k/2$, $q=\lambda^2$, $b=\alpha q$, $c_i=2\cosh2\mu_i$, and define the normalized radial and angular phase integrals
$$P(\alpha)=\frac{1}{2\pi}\int_{\mu_1}^{\mu_2}\sqrt{(2\cosh2\mu-\alpha)_+}\,d\mu,\qquad A_a(\alpha)=\frac{1}{2\pi}\int_0^{2\pi}\sqrt{(\alpha-2\cos2\nu)_+}\,d\nu,$$
so $\psi(\alpha q,q)=kP(\alpha)$ and $F(\alpha q,q)=kA_a(\alpha)$, with $A_a(-2)=0$, $A_a(c_i)=I(\mu_i)/\pi$, and $P(-2)=(\sinh\mu_2-\sinh\mu_1)/\pi$.

**Rows without a turning point ($\alpha<c_1$).** On $[\mu_1,\mu_2]$, $f(\mu)=2\cosh2\mu-\alpha>0$ is strictly increasing. The modified Prüfer angle $\theta(\mu)$ with $\cot\theta=M'/(\lambda\sqrt{f}\,M)$ satisfies $\theta'=\lambda\sqrt{f}+\frac{f'}{4f}\sin2\theta\le\lambda\sqrt{f}+\frac{f'}{4f}$. Integrating from $\mu_1$ to $\mu_2$ yields
$$Z(\alpha q,q)\le kP(\alpha)+\tau_O(\alpha),\qquad \tau_O(\alpha)=\frac{1}{4\pi}\ln\frac{c_2-\alpha}{c_1-\alpha}.$$

**Rows with a turning point ($c_1\le\alpha<c_2$).** Let $x^*\in[\mu_1,\mu_2]$ satisfy $2\cosh2x^*=\alpha$ and put $f(x)=2\cosh2x-2\cosh2x^*$. Define the Langer coordinate $\zeta(x)$ [Lan37, Olv74] by $\zeta(\zeta')^2=f(x)$ with $\zeta(x^*)=0$ and $\zeta'>0$. Under the Liouville transformation $W(\zeta)=(\zeta')^{1/2}M(x)$, the radial equation $M''+\lambda^2 f M=0$ becomes
$$W_{\zeta\zeta}+\bigl(\lambda^2\zeta-\phi(\zeta)\bigr)W=0,\qquad \phi=\frac{\{\zeta,x\}}{2(\zeta')^2},\qquad \{\zeta,x\}=\frac{\zeta'''}{\zeta'}-\frac32\left(\frac{\zeta''}{\zeta'}\right)^2.$$
To enclose $\phi$ rigorously without division by zero at $x=x^*$, write $t=x-x^*$ and factor $f(x^*+t)=t\,g(t)$ with $g(t)=\sum_{n=0}^{\infty}c_{n+1}t^n>0$, where $c_m=\frac{2^m}{m!}A_m(x^*)$ ($A_m=2\sinh2x^*$ for odd $m$, $2\cosh2x^*$ for even $m$). Setting $G(t)=\sqrt{g(t)}$ and
$$\Lambda(t)=3\int_0^1 u^2 G(tu^2)\,du,\qquad \Lambda^{(j)}(t)=3\int_0^1 u^{2+2j}G^{(j)}(tu^2)\,du\quad(j=0,1,2,3),$$
we obtain the globally regular representation $\zeta=t\,\Lambda(t)^{2/3}$, from which $\zeta',\zeta'',\zeta'''$ and $\phi$ are algebraic functions of $\Lambda^{(0)},\dots,\Lambda^{(3)}$. On boxes of side $1/128$ covering $(x^*,x)\in[x_0,\mu_2]\times[\mu_1,\mu_2]$ (with $|t|\le2$), `pass14_box_langer_tail_cert.c` evaluates $g^{(0)},\dots,g^{(3)}$ by 40-term Horner series with explicit remainder bound $\le10^{-18}A$, integrates $\Lambda^{(j)}$ on 64 $u$-panels, checks $\zeta(\zeta')^2\cap f\ne\emptyset$ on every box, and encloses $\delta=\max(0,-\inf\phi)$ and $Z_{\max}=\sup\zeta$.

Sturm comparison of $W_{\zeta\zeta}+(\lambda^2\zeta-\phi)W=0$ against the shifted Airy equation $U_{\zeta\zeta}+(\lambda^2\zeta+\delta)U=0$ (whose turning point shifts left by $\delta/\lambda^2$, increasing the WKB phase integral by at most $\frac{\delta}{\pi\lambda}\sqrt{Z_{\max}+\delta/\lambda^2}$) gives
$$Z(\alpha q,q)\le kP(\alpha)+\tau_T(k),\qquad \tau_T(k)=\tau_{\rm TP}+\frac{\delta}{\pi\lambda}\sqrt{Z_{\max}+\frac{\delta}{\lambda^2}},$$
for every $x^*\ge x_0$. Choosing $x_0$ so that $\tau_O(2\cosh2x_0)\le\tau^*:=\tau_T(65)$ ensures that every row $\alpha\in[-2,c_2)$ satisfies $Z(\alpha q,q)\le kP(\alpha)+\tau(\alpha)$ with $\tau(\alpha)=\min(\tau_O(\alpha),\tau^*)$ for all $k\ge65$.

## Row-averaged leading coefficient and Euler-Maclaurin remainder {#sec.tail.em}

Reversing the order of summation as in Lemma \ref{lem:thmW2} and applying the five-regime bound of Lemma \ref{lem:angB} yields
$$N(k)\le\sum_{n=1}^{n_{\max}}kA_a(\beta_n)+\sum_{r=0}^4\bigl(E_r-E_{r-1}\bigr)\,Z(a_r q,q),$$
where $a_r\in\{-2,0,1.75,2,2.25\}$ and $E_{-1}=0$. Bounding each $Z(a_r q,q)$ by $kP(a_r)+\tau(a_r)$ (or from below by $kP(a_r)-1-\tau(a_r)$ when $E_r-E_{r-1}<0$) splits the angular error into a linear loss $Lk$ with $L=\sum_{r=0}^4 P(a_r)(E_r-E_{r-1})$ plus a constant term $S_T=\sum_{dE_r>0}dE_r\tau(a_r)+\sum_{dE_r<0}(-dE_r)(1+\tau(a_r))$.

For the main sum, write $G(\alpha)=kP(\alpha)+\tau(\alpha)$. Since $\beta_n\le G^{-1}(n)$ on the region where $G$ is decreasing, set $H(n)=kA_a(G^{-1}(n))$. Integrating $H$ by parts against $d\alpha$ gives
$$\mathcal{W}(k)-\int_0^{G(-2)}H(t)\,dt=k\left(\frac{I(\mu_2)}{2\pi}-\int_{-2}^{c_2}\tau(\alpha)\,dA_a(\alpha)\right),$$
so subtracting $Lk$ produces the leading perimeter coefficient
$$c_{\rm avg}(\tau^*)=\frac{I(\mu_2)}{2\pi}-\int_{-2}^{c_2}\min\bigl(\tau_O(\alpha),\tau^*\bigr)\,dA_a(\alpha)-\sum_{r=0}^4 P(a_r)(E_r-E_{r-1}).$$
Here $\int_{-2}^{c_2}\min(\tau_O,\tau^*)\,dA_a$ is rigorously enclosed from above and below via Abel-Stieltjes summation on a 4,000-node grid in $\alpha$.

To bound the discrete-to-continuous difference $\sum_{n=1}^{n_{\max}}H(n)-\int_0^{G(-2)}H(t)\,dt$ explicitly at finite $k\ge K$, notice that $H'(t)=-F(\alpha)$ where $F(\alpha)=\frac{a(\alpha)}{b(\alpha)-\tau'(\alpha)/k}$, $a=A_a'$, and $b=-P'$. Because $a(\alpha)$ has a logarithmic singularity at the separatrix $\alpha=2$ and $b(\alpha)$ vanishes at $\alpha=c_2$, we decompose $[-2,c_2]$ into four parts:
1. **Separatrix collar $[2-\eta,2+\eta]$ ($\eta=2^{-m}$, $m\in\{6,\dots,10\}$):** replacing the discrete midpoint sum by the integral across the collar costs at most a linear slope loss $c_z=\frac12(A_a(2+\eta)-A_a(2-\eta))$ plus a constant boundary jump $R_z$.
2. **Bottom cell near $\alpha=c_2$:** on $[c_2-\varepsilon_0,c_2]$ where $G(c_2-\varepsilon_0)\ge\frac12$, the $(c_2-\alpha)^{3/2}$ scaling of $P(\alpha)$ yields $\varepsilon_0\le(6\pi\sqrt{c_2^2-4}(\frac12-\tau^*)/k)^{2/3}$ and contributes at most $R_{1a}k^{1/3}$.
3. **Top tail $[\alpha_T,\alpha_1]$ near $\alpha=c_2$:** the remaining radial rows above the grid top $\alpha_T$ contribute at most $R_{1b}k^{1/3}$.
4. **Smooth interior $[-2,2-\eta]\cup[2+\eta,\alpha_T]$:** Euler-Maclaurin gives a remainder bounded by $\frac18(\mathrm{TV}(F)+\mathrm{jump})$, where $a(\alpha)=A_a'(\alpha)$ is enclosed via directed-rounding arithmetic-geometric mean (AGM) iterations and $b(\alpha)=-P'(\alpha)=\frac{1}{4\pi}\int_{v_1}^{v_2}\frac{dv}{\sqrt{(\alpha+v^2)^2-4}}$ by 4,000-panel monotone Riemann sums.

Combining all pieces with box-corner enclosures ($P$ bounded between $[m_{1,{\rm hi}},m_{2,{\rm lo}}]$ and $[m_{1,{\rm lo}},m_{2,{\rm hi}}]$, $c_1,c_2,I_2$ over the box, Langer boxes over $[m_{1,{\rm lo}},m_{2,{\rm hi}}]$) yields
$$\mathcal{W}_{(b,c)}(k)-N_{(a,d)}(k)\ge c'k-R_1k^{1/3}-R_0$$
with $c'=c_{\rm avg}(\tau^*)-c_z$, $R_1=R_{1a}+R_{1b}$, and $R_0=\frac18(\mathrm{TV}(F)+\mathrm{jump})+S_T+R_z$. Checking both $f(K^*)=c'K^*-R_1(K^*)^{1/3}-R_0>0$ and $f'(K^*)=c'-\frac{R_1}{3(K^*)^{2/3}}>0$ certifies positivity for every $k\ge K^*$ and completes the proof of Theorem \ref{thm:tail}.

Along $\mu_1=\frac12$, the zero-`libm` certifier `pass14_box_langer_tail_cert.c` certifies all 87 tail boxes covering $[0.03025,1.0]$ with `nfail = 0`: 27 boxes covering $[0.03025,0.25]$ (thresholds from 254 up to 1975), 15 boxes of width $0.025$ covering $[0.25,0.625]$ (thresholds 246 to 363), 5 boxes of width $0.025$ covering $[0.625,0.75]$ (thresholds $K^*=299,316,336,358,383$), and 40 boxes of width $0.00625$ covering $[0.75,1.0]$ (thresholds from 171 to 288). Across all 87 boxes, the smallest certified linear slope is $c'=0.336877$ (on $[0.99375,1.0]$, $K^*=288$). For the two-dimensional box of Theorem \ref{thm:box2d}, the same zero-`libm` certifier certifies $K^*=275$, $c'=0.358888$, $R_1=1.707208$, and $R_0=33.527397$.

# The finite-window interval certifier {#sec.window}

Below each box's tail threshold $K^*$, Pólya's inequality is certified continuously across $k\in[0,K^*]$ by the standalone zero-`libm` C99 interval programs `pass16_finite_window_cert.c` (and `pass15_box_finite_window_cert.c` as an independent phase-form cross-check). For a shape box $B=[\mu_{1,{\rm lo}},\mu_{1,{\rm hi}}]\times[\mu_{2,{\rm lo}},\mu_{2,{\rm hi}}]$, all decimal inputs are first widened outward by 1 ulp so the exact decimal box is strictly contained inside the binary64 corner parameters; the certifier then proves $N_{(\mu_{1,{\rm lo}},\mu_{2,{\rm hi}})}(4q)\le\mathcal{W}_{(\mu_{1,{\rm hi}},\mu_{2,{\rm lo}})}(4q)$ via four certified steps:

1. **Certified lower bounds on the infinite Mathieu spectrum.** At a test parameter $q=k^2/4$, each of the four parity families $f\in\{0,1,2,3\}$ is truncated at row $N$ with $m^2-x-2q>0$ and certified by `count(f, N, q, x)`: hardware directed-rounding interval $LDL^T$ factorization of $T_N-xI-s\,e_Ne_N^T$ with the Gershgorin-Haynsworth Schur-complement tail pad $s\in[0,q^2/(m^2-x-2q)]$. Whenever no pivot interval contains zero, the count of negative pivots equals the exact eigenvalue count $\#\{\lambda(A_f)<x\}$ of the infinite-dimensional Mathieu operator. An uncertified approximation `approx_eig` serves solely as a candidate hint $g$; only the certified check `count(f, N, q, g) <= i` (falling back to interval bisection whenever the hint fails) establishes $a_i(q)\ge\ell_i$.
2. **Certified upper bounds on radial zero counts.** Because $Z(a,q)$ is nonincreasing in $a$, $Z(a_i(q),q)\le Z(\ell_i,q)$. Partitioning $[\mu_{1,{\rm lo}},\mu_{2,{\rm hi}}]$ into $P$ subintervals $[m_j,m_{j+1}]$ and replacing the increasing potential $2q\cosh2\mu$ by its upper value $2q\cosh2m_{j+1}$ on each subinterval lowers the radial operator in the sense of quadratic forms, hence increases its zero count. For this piecewise-constant lower potential $V_{p,j}=\ell_i-2q\cosh2m_{j+1}$, `Zup2` propagates an outward-rounded cotangent Prüfer state $(n,z)$ representing the phase upper bound $\psi_{\rm hi}=n\pi+\mathrm{arccot}(z)$ (with $z$ rounded strictly downward on every allowed-piece Möbius rotation and forbidden-piece $\tanh$ Riccati update, and $n\mapsto n+2$ on any undecided pole straddle). At $\mu_{2,{\rm hi}}$, $n=\lfloor\psi_{\rm hi}/\pi\rfloor\ge Z(\ell_i,q)$ is a rigorous integer upper bound.
3. **Hellmann-Feynman sorted summation.** Sorting all lower bounds $\{\ell_i\}$ across the four families and recursively splitting index ranges (`zfill`) whenever the endpoint values of `Zup2` agree exploits the monotonicity of $Z(\cdot,q)$ to certify $N_{\rm up}(q)\ge N_{(\mu_{1,{\rm lo}},\mu_{2,{\rm hi}})}(4q)$ without evaluating `Zup2` on redundant interior rows.
4. **Monotone interval march over continuous $q$.** Because both $N(4q)$ and $\mathcal{W}(4q)$ are nondecreasing in $q$, verifying $N_{\rm up}(q_b)\le\mathcal{W}_{\rm lo}(q_a)$ (where $\mathcal{W}_{\rm lo}(q_a)$ is the downward-rounded thin-corner Weyl term) certifies $N(4q)\le\mathcal{W}(4q)$ for **every real $q\in[q_a,q_b]$ simultaneously**, not merely at discrete points. Starting at $q_c=\mathrm{RD}(K_{\rm start}^2/4)$ and marching to $q_{\max}=\mathrm{RU}(K_{\max}^2/4)$ guarantees zero gap at both ends of $[K_{\rm start},K_{\max}]$. If a thickness window stalls below $K_{\max}$, the driver records `STOPPED` at the certified reach $k_c$, splits the thickness interval in half, and restarts both halves at $\lfloor k_c\rfloor-1$ (guaranteed overlap).

Every step of this four-stage pipeline uses zero-`libm` directed-rounding interval arithmetic, eliminating floating-point trust assumptions completely.

## The fixed inner ellipse {#sec.window.fixed}

Table 1 summarizes the zero-`libm` pieces covering $\mu_1=\frac12$, $h\in(0,1]$.

| $h$ range | method | zero-`libm` verification |
|:--|:--|:--|
| $(0,0.0305]$ | thin limit, Theorem \ref{thm:thin} | `-O0 == -O2`, `nfail=0` |
| $[0.03025,0.25]$ | 27 tail boxes; 191 runs, 109 pieces | `gaps=0`, `-O0 == -O2` |
| $[0.25,0.625]$ | 15 tail boxes; 225 runs, 120 pieces | `gaps=0`, `-O0 == -O2` |
| $[0.625,0.75]$ | 5 tail boxes; 153 runs, 79 pieces | `gaps=0`, `-O0 == -O2` |
| $[0.75,1.0]$ | 40 tail boxes; 208 runs, 124 pieces | `gaps=0`, `-O0 == -O2` |

: Coverage of the fixed-inner-ellipse slice $\mu_1=\frac12$, $h\in(0,1]$. Runs include stopped runs whose certified $k$-bands are retained; pieces are the certified elementary $h$-windows.

Across the full finite-window sweep on $[0.03025,1.0]$ (777 runs across 432 elementary thickness pieces, paired with 87 zero-`libm` tail boxes), every elementary thickness piece reaches its tail threshold $K^*$ with zero gaps and zero internal failures (`fail_flag = 0`). The global minimum finite-window slack is $0.000038$ (attained at $k=82.917694$ on $h\in[0.5,0.5125]$, verified byte-identical at `-O0` and `-O2`), and the minimum tail margin $c'K^*-R_1(K^*)^{1/3}-R_0$ across all 87 tail boxes is $0.002794$ (at $K^*=172$ on $h\in[0.75625,0.7625]$).

\begin{figure}[H]
\centering
\includegraphics[width=0.92\linewidth]{figures/confocal_annulus_coverage.pdf}
\caption{Left: the confocal elliptic annulus $\Omega(0.5,1.5)$ with its foci. Right: the $(\mu_1,\mu_2)$ plane of shapes, with the certified slice along $\mu_1=0.5$, $h\in(0,1]$, the diagonal $h=0$, and the open two-dimensional box around $(0.5,1.5)$, enlarged for visibility.}
\end{figure}

Figure 1 shows the geometry and the exact shapes covered. On the left is the annulus between the confocal ellipses $\mu=0.5$ and $\mu=1.5$, with the two foci on the horizontal axis. On the right each point of the plane is one annulus: the vertical segment above $(0.5,0.5)$ is the one-parameter slice of Theorem \ref{thm:fixedmu1}, which starts at the diagonal $h=0$ where the ring becomes infinitely thin, and the small box around $(0.5,1.5)$ is the open set of shapes of Theorem \ref{thm:box2d}.

```{=latex}
\begin{proof}[Proof of Theorem \ref{thm:fixedmu1}]
```

The five ranges of Table 1 cover $(0,1]$ without gaps: Theorem \ref{thm:thin} covers $(0,0.0305]$, overlapping $[0.03025,0.25]$ on $[0.03025,0.0305]$, and consecutive intervals meet cleanly at $0.25$, $0.625$, $0.75$, and $1.0$. On $[0.03025,1.0]$, the 87 zero-`libm` tail boxes of Theorem \ref{thm:tail} cover all $k\ge K^*$, while the finite-window interval certifier covers $[0,K^*]$ on every elementary $h$-subinterval. By Lemma \ref{lem:box}, (P) holds for every $h\in(0,1]$ and every $k\ge0$. The exact covering arithmetic in units of $10^{-9}$ is checked in Lean 4 by `PolyaConfocal.Stitch` (Section 7).

```{=latex}
\end{proof}
```

## The two-dimensional box {#sec.window.box}

For Theorem \ref{thm:box2d} the thickness lies in $[0.99994,1.00006]$. Zero-`libm` `pass14_box_langer_tail_cert.c` certifies the tail of Theorem \ref{thm:tail} with $\tau_c=0.386063$, $K^*=275$, $c'=0.358888$, $R_1=1.707208$, and $R_0=33.527397$. Below $K^*=275$, zero-`libm` `pass16_finite_window_cert.c` takes the counts at the outward-widened thick corner $(0.49995,1.50001)$ and the Weyl term at the outward-widened thin corner $(0.50005,1.49999)$ (with $S\in[8.842318068590,8.842318068590]$, $P=1024$, $S_{\max}=25$, bisection tolerance $10^{-8}$, zero fallbacks, zero pole straddles), and `pass15_box_finite_window_cert.c` independently cross-checks $[0,64]$ using phase-form Prüfer propagation. All six segments are byte-identical at `-O0` and `-O2`; Table 2 lists their certified minimum slacks.

| $k$ segment | min slack $\mathcal{W}_{\rm lo}(q_a)-N_{\rm up}(q_b)$ | attained at $k$ |
|:--|--:|--:|
| $[0,64]$ | 0.539365 | 49.785251 |
| $[64,150]$ | 0.518780 | 70.551009 |
| $[150,200]$ | 92.295586 | 152.643506 |
| $[200,240]$ | 144.163530 | 200.249944 |
| $[240,274]$ | 185.364364 | 247.992016 |
| $[274,276]$ | 218.836078 | 274.364794 |

: Zero-`libm` finite-window segments for the two-dimensional box $[0.49995,0.50005]\times[1.49999,1.50001]$ (all six byte-identical at `-O0` and `-O2`).

Every segment in Table 2 attains strictly positive slack with zero fallbacks and zero failures, meeting the tail threshold with a unit-$k$ overlap on $[275,276]$.

```{=latex}
\begin{proof}[Proof of Theorem \ref{thm:box2d}]
```

The six certified segments of Table 2 cover $[0,276]$, which meets and overlaps the zero-`libm` tail threshold $K^*=275$ of Theorem \ref{thm:tail}. By Lemma \ref{lem:box} and the 1-ulp outward widening of the decimal box endpoints, the corner inequality implies (P) for every $(\mu_1,\mu_2)\in[0.49995,0.50005]\times[1.49999,1.50001]$ and every $k\ge0$.

```{=latex}
\end{proof}
```

The certified box is centred at $(0.5,1.5)$ with side lengths $10^{-4}$ in $\mu_1$ and $2\times10^{-5}$ in $\mu_2$: it is small, but it is a genuine open subset of the two-parameter shape plane on which (P) holds uniformly.

# Zero-libm directed-rounding arithmetic and reproducibility {#sec.repro}

Every numerical certificate in the proof chain (the base-constant certifiers `pass3`, `pass5`, `pass6`, `pass7`; the obstruction and Langer-tail certifiers `pass10`, `pass11`, `pass12`, `pass14`; the thin-limit certifier `pass18`; and the finite-window certifiers `pass15`, `pass16`) shares a single standalone C99 interval header `code/iv_zerolibm.h`. All eleven programs are compiled with gcc 13.3.0 on x86_64 with strict IEEE-754 flags and **no `-lm` flag**:

```
gcc -std=c99 -ffp-contract=off -frounding-math -fno-fast-math \
    -mno-fma -fno-builtin -Wall -Wno-unused-function \
    -O0|-O2 X.c -o X
```

Three structural guarantees eliminate both compiler-drift and external-library trust boundaries:

- **Hardware directed rounding without `libm`.** After parsing command-line arguments in default round-to-nearest mode, `iv_init_rounding()` sets the x86_64 SSE MXCSR rounding mode to `FE_UPWARD` directly via `stmxcsr`/`ldmxcsr`. Under `FE_UPWARD`, every hardware `+`, `-`, `*`, `/` rounds strictly upward, while `-((-a)+(-b))`, `-(b-a)`, `-((-a)*b)`, and `-((-a)/b)` round strictly downward; an empty register constraint barrier (`iv_op`) prevents `-O2` from constant-folding inexact literals in round-to-nearest. Square roots use hardware `sqrtsd` under `FE_UPWARD`, with the exact downward square root obtained by testing `r*r == x` and stepping down 1 bit (`iv_bit_dn1`) otherwise. Before stdio formatting (`printf`), `FE_TONEAREST` is temporarily restored so decimal output is canonical.
- **Zero-`libm` transcendental enclosures.** Every binary links only `libc.so.6` (`readelf -d` shows zero `libm.so.6` entries; `nm -u` shows zero math symbols) and contains zero fused multiply-add instructions (`objdump -d` reports `FMA=0` at both `-O0` and `-O2`). All elementary functions are enclosed directly in `iv_zerolibm.h`: `exp` via $x=m\ln2+r$ ($|r|\le0.35$) and degree-16 precomputed-$1/k!$ Taylor series with remainder $\le3|r|^{17}/17!$; `sinh`, `cosh`, `tanh` from `exp` and odd Taylor series near $0$; `log` via $x=2^m y$ ($y\in[\sqrt2/2,\sqrt2]$) and $t=(y-1)/(y+1)$ with remainder $\le2|t|^{21}/(21(1-t^2))$; `sin`, `cos`, `cot` via quarter-angle $u=x/4$ even/odd Taylor series with precomputed $1/k!$ and two doublings; `atan` via two half-angle reductions to $[0,\tan(\pi/16)]$ and alternating Taylor series; `asinh` from `log` and `sqrt`; and `cbrt` by verifying $r_{\rm lo}^3\le x\le r_{\rm hi}^3$ in directed rounding.
- **Audit fixes from version 1.0.2.** During the v2.0 zero-`libm` upgrade, three subtle defects in the v1.0.2 certifiers were corrected: (i) in `pass16_finite_window_cert.c`'s `Zup2` allowed-piece pole-crossing branch (`D.hi < 0`), the lower bound on $z_{\rm new}=-(zc-1)/(-D)$ was corrected from `.hi` to `.lo`; (ii) the upper frequency endpoint `qmax` in `pass15`/`pass16` was changed from downward to upward rounding (`iv_div_ru(iv_mul_ru(Kmax, Kmax), 4.0)`) so `qc >= qmax` guarantees $2\sqrt{q_c}\ge K_{\max}$ with zero gap; and (iii) non-dyadic decimal CLI box endpoints are widened 1 ulp outward in `pass14`, `pass15`, and `pass16`.

The script `code/build_certs.sh` builds the certifiers at both `-O0` and `-O2`, enforces `libm=0` and `FMA=0`, verifies `-O0 == -O2` byte-identical stdout SHA-256 digests, rejects any `GIVE UP` or `ERROR` output, and compares byte for byte against the archived records in `code/data/`. The script `code/crosscheck_sha.py` independently verifies every SHA-256 digest listed below:

- `code/build_certs.sh`:  
  `48a24013dcb39d2be9de22b92c2b8a24f7fe18bdf9af3081d68f7a0377b0b970`
- `code/crosscheck_sha.py`:  
  `cf56e155d5a42bf5f5b7880687f1726e3e92617dec498165c570c5c63de63833`
- `code/iv_zerolibm.h`:  
  `6b8659b3ee7df1b245dac789d87c88e8666de669be5ebe4a879866315861ac2e`
- `code/pass3_thin_ring_cert.c`:  
  `cefbeda1109ab0846e5afa3ef489db7febb8048cb1cff045b053ee1de8cfd0fc`
- `code/pass5_all_q_lemma_b_cert.c`:  
  `de0307137f9ba7aca7ef27ac5ec4ba4c7dd203e2434b84296a33645badcd4c83`
- `code/pass6_mathieu_large_q_olver_cert.c`:  
  `274d3160221270f486a47830cd93e8f8cc1ecc16828a8dff4c76e79a19f7ee6d`
- `code/pass7_radial_lemma_b_cert.c`:  
  `bef23a720d813c7ec20a8ac89f9949bea149f96d2fba7ef9570925a6c29230b7`
- `code/pass10_wpp_obstruction_cert.c`:  
  `056942cf8899ffb4678620b99da5da2f318d0a5c37ac24b865f392cce45d9dff`
- `code/pass11_averaged_wpp_rtail_cert.c`:  
  `38a360a22c207245b4ad56d4331749e3d3510b563516188afb1e1b4b6cf656af`
- `code/pass12_sharp_radial_turning_rtail_cert.c`:  
  `a77165808033b299560cd39fae98e3434f8183825d8c8795ced9490a9357d0da`
- `code/pass14_box_langer_tail_cert.c`:  
  `77d6d709d48ad5cc52769cc12a0685699beb58427a310ad63bffd97c64a030cd`
- `code/pass15_box_finite_window_cert.c`:  
  `2ab5aa8a53d386609892995bdadf979099ee09c4801bbcfe4dffb88518423eb3`
- `code/pass16_finite_window_cert.c`:  
  `4201f355f4eab5ba44e8a4ddc602c704256761ada0954b934f9c31b2839eb01f`
- `code/pass17_goal1_coverage.py`:  
  `64d7a371629fb032a0b99917099d238d769afe9926eb100549e01172859ca5d0`
- `code/pass17_goal1_driver.py`:  
  `eaaee3abefd76c1d77260ae818b1432652a189689ff9369d8c3f763cd6de942e`
- `code/pass18_goal2_driver.py`:  
  `5c0d98f1ff1274dafb661886280fa75ea73b64340dbe9abd9b0630381230c205`
- `code/pass18_thin_limit_fixed_mu1_cert.c`:  
  `082fd1ad3077ecc565daaf22b1c0035127771e461eefa4808befaa9fefa09e6b`
- `code/data/v2_base_pass3_O2.txt`:  
  `f8c2029da0a72b850c79e48a0aa2093ee32b36e50c464dbb7899028bda9d2849`
- `code/data/v2_base_pass5_0_16_O2.txt`:  
  `e023eb2d15f9c6642ed9171f2f3e205397a3f159a49412b06676c2814fc11222`
- `code/data/v2_base_pass5_0_160_O2.txt`:  
  `767ca2e1f53f79ee7d2edae6112bfae04bc5daf3e516a92123c815d643734bd0`
- `code/data/v2_base_pass6_O2.txt`:  
  `12934add6286b9e01a7f148dacbef07039634b3597c74013e3c29022813c5ec7`
- `code/data/v2_base_pass7_O2.txt`:  
  `83c5800a2fbb79f6f661a4ef84f8ad78d376a8b773932ec0bbd88b308b1947e1`
- `code/data/pass10_wpp_obstruction_cert_O2.txt`:  
  `1b8bed77c7644dd0acb889068a974655b3affb4a33e775f67a402c0330e97924`
- `code/data/pass11_averaged_wpp_rtail_cert_O2.txt`:  
  `43270b0434779c180f605a9af58966c835be4040e61142185007b150b7c74a7a`
- `code/data/pass12_sharp_radial_turning_rtail_cert_O2.txt`:  
  `711cc8aa66421504f0d8f5cd5f5ccd65f2219bf002efa33e01fcde6d163da069`
- `code/data/pass15_box_tail_O2.txt`:  
  `e9ff7522e40e9b08af39e978dcc61135661b13307115fd5fbcfc7cd822632670`
- `code/data/v2_box2d_pass15_k0_64_O2.txt`:  
  `2a02d2df214b2d0b03ba24684b26891ce3d05c5395f1d3275bb48296bddb8416`
- `code/data/pass15_box_k0_64_O2.txt`:  
  `671d469183079f85259cdb2b3c6a3a17cb7b00b51fa2d764374b321b075de2d2`
- `code/data/pass15_box_k64_150_O2.txt`:  
  `5310c1bea62339205546cd2aa7cc7e662510d3ed845fb46df065392723810b3e`
- `code/data/pass15_box_k150_200_O2.txt`:  
  `d6c51ed5237b2ea2285e03435248bee81a7002417f9dbf311950d348ba494683`
- `code/data/pass15_box_k200_240_O2.txt`:  
  `101866f45946e7b4718a3d394190d2a5d32ad371410ed8b5f844e24cbc856d08`
- `code/data/pass15_box_k240_274_O2.txt`:  
  `10baae19af32e5ae27121c8afb9d4e65cb5382f0bd8beb04196c60ab4716b290`
- `code/data/pass15_box_k274_276_O2.txt`:  
  `ab0dbe6b4e7e59e1384d2790d7d378b3224da86c69c9554d5126f493a86998dc`
- `code/data/pass18_goal1_mu1_050_060_O0.txt`:  
  `018e2b6b406628aba6db1b896d2498280c1c63a92177278ae4e755fb944eb98e`
- `code/data/pass16_thin_bridge_tail_mu1_05_O0.txt`:  
  `9bbb539888289aabc2843e6e739f7a049553b41fd98550bd7bddee0f545ef3b8`
- `code/data/v2_tail_boxes_025_075_O2.txt`:  
  `c203b75eb9040f92d40928cc417d133bb19f62bcdb66e3e29c34d99f340661c3`
- `code/data/pass19_tail_boxes_075_100_O0.txt`:  
  `3e5cade819d602db71fa8fa853fc750304d1acff5921fed961b33c1c55b9afc9`
- `code/data/pass17_goal1_plan.tsv`:  
  `a54d5fdf8f506a577c1e77a4f47951616d9eadf58e703493dd23f92d40c9fc4b`
- `code/data/pass17_goal1_O0_outputs.txt.gz`:  
  `242e2d25ea712989c5c4378ff413a5c32edad3eaafe24743373551b5a868a49c`
- `code/data/pass18_goal2_plan_025_050.tsv`:  
  `5629fc2e5746b4ca67d2705b92a325a8dbb33359b6d87f747c0b33eafd9dff43`
- `code/data/pass18_goal2_plan_050_0625.tsv`:  
  `334c42c2341dcbcaf785f3d0ea867b137e2a6662699fe412a70ae0d30ec04dc7`
- `code/data/pass19_plan_0625_075.tsv`:  
  `031025500016588fc812c0b539274448570b6d95f6bcc16f44f364d460ca783b`
- `code/data/pass19_plan_075_100.tsv`:  
  `d9bade1c5e24e2ad31d8c64bbc4229a75805380dd8920fb5d59378713c9a1d7b`
- `code/data/pass19_O0_outputs.tgz`:  
  `753519221a0398062535977d6c2a65743ee0ab577a5177fe5005c5ad137433ab`

Every digest above matches its archived file in `code/` under `python3 code/crosscheck_sha.py`, confirming end-to-end reproducibility of the zero-`libm` certificate artifacts.

# Lean 4 assembly {#sec.lean}

The directory `lean/` contains a standalone Lean 4 development [dMU21] for Lean v4.36.0 using only the core library, without Mathlib. It models an ordered field $R$, a monotone function standing for $\sinh2\mu$, and positive constants standing for $\frac{\pi}{2}$ and $\frac{1}{4\pi}$, with an abstract monotone counting function. The zero-`libm` numerical certificates enter as fields of explicit certificate structures: Lean checks that, given the certified thin-ring, tail, and finite-window inequalities, Theorems \ref{thm:fixedmu1} and \ref{thm:box2d} follow with no logical or covering gap, while the spectral inequalities themselves are established by the C99 interval certifiers of Sections 3 through 6. Table 3 lists the modules.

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

: Modules of the standalone Lean 4 assembly (`PolyaConfocal`).

The main statements are `area_mono`, `weyl_mono`, `area_additive` and `nu_integral_identity` for the geometry, `mathieu_count_mono`, `box_lemma` and `h_window` for the spectral reduction, `thin_two_regime` for the split of Theorem \ref{thm:thin}, and the two master assembly theorems `fixed_mu1_master` and `box2d_master`.

The module `Stitch` checks by `decide`, in exact natural-number arithmetic, that the cover of $(0,1]$ in units of $10^{-9}$ reaches $10^9$ with overlap $30{,}250{,}000 < 30{,}500{,}000$ between the thin limit and the first march, that 40 boxes of $6{,}250{,}000$ units cover $[0.75,1.0]$ with thresholds in $[171,288]$, the piece counts on $[0.625,1.0]$, and the two-dimensional box geometry and slacks in units of $10^{-6}$, including $275\times10^6\le651^3$ and the positive tail margin at $K^*=275$.

`lake build` exits with code 0 and reports "Build completed successfully (16 jobs)" with no warnings, no `sorry`, no `native_decide`, and no extra axioms, and `lake env leanchecker PolyaConfocal` replays the entire development in the kernel with exit code 0. The axiom report shows that the masters, the geometry and spectral lemmas, `thin_two_regime`, and `Stitch` depend on no axioms, and the rational witnesses depend only on `propext` and `Quot.sound` (showing joint satisfiability of the hypotheses).

# Concluding remarks {#sec.concluding}

Pólya's inequality (P) holds for every frequency $k\ge0$ on the confocal elliptic annuli along the fixed-inner-ellipse slice $\mu_1=\frac12$, $h\in(0,1]$ (including the thin limit $h\to0^+$) and on the open two-dimensional box $[0.49995,0.50005]\times[1.49999,1.50001]$ around $(0.5,1.5)$. Separation into Mathieu equations and domain monotonicity reduce each shape box to a thick-corner count against a thin-corner Weyl term; a thin-ring theorem, a large-frequency Langer-Schwarzian tail, and a finite-window interval Sturm and Prüfer certifier cover all frequencies without gap. Every numerical step is certified by standalone zero-`libm`, zero-FMA C99 hardware directed-rounding interval programs whose outputs are byte-identical at `-O0` and `-O2`, and a kernel-checked Lean 4 assembly verifies the case split and covering arithmetic.

# Code and data {#sec.code}

The code and data are archived at https://github.com/mik-tf/polya-confocal-elliptic-annuli (DOI: 10.5281/zenodo.25392296). The repository contains:

- `code/`: the shared zero-`libm` hardware directed-rounding interval header `iv_zerolibm.h`, the C99 certificates for the base constants, thin limit, Langer tail and finite windows, `build_certs.sh`, `crosscheck_sha.py`, and the Python window drivers and coverage checker;
- `code/data/`: the window plans, tail box tables and archived zero-`libm` certificate outputs matching the SHA-256 digests of Section 6;
- `lean/` and `lean-comparator/`: the standalone Lean 4 assembly of Section 7 and its comparator challenge;
- `figures/`: the script that draws Figure 1 and its PDF/PNG output;
- `intro/`: a plain-language companion introduction.

All verification scripts and certificate outputs are self-contained and require only a C99 compiler on x86_64, Python 3, and Lean 4 v4.36.0.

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

**Version 2.1 (27 December 2026).** Repaired the proof of Lemma \ref{lem:thmW2} (Theorem $W''$) and the cell-level forbidden-zone test in `code/pass18_thin_limit_fixed_mu1_cert.c`: replaced the erroneous near-edge $\psi\sim\frac{h}{\pi}\sqrt{V(\mu_2)-b}$ concavity claim with an exact per-angle proof splitting at the turning-point threshold $t_1=\psi(V(\mu_1),q)$ (monotonicity on $[0,t_1]$ and strict concavity of $f_\nu$ on $[t_1,T_\nu]$), yielding $\beta=\frac{\sqrt{2}}{3\sqrt{3\pi h}}J_2(\mu_2)$, $\gamma=E_{\rm row}\tau+\sqrt{\frac{\sinh 2\mu_2}{h}}L(\mu_1)$, $\eta=\frac{\pi L(\mu_1)}{2h^2}$, and $k_0=\beta^2/\alpha^2+2\gamma/\alpha+\sqrt{2\eta/\alpha}$; required the lower bound $\ell_f(q_h)\ge H$ across each $q$-cell before setting $\phi_s=0$; re-certified `pass18` at `-O0`, `-O2`, and UBSan (byte-identical, zero `libm`, zero FMA, `nfail = 0`), extending the certified thin-ring reach at $\mu_1=\frac12$ to $\delta_0=0.03425$ (strictly covering $(0,0.0305]$) and on $\mu_1\in[0.5,0.6]$ to $0.033$; and updated the SHA-256 ledger and PDF.

**Version 2.0 (19 December 2026).** Upgraded every numerical certificate in the proof chain (base constants, thin limit, large-frequency Langer tail, and finite windows) to standalone zero-`libm` hardware IEEE-754 directed-rounding C99 interval arithmetic (`code/iv_zerolibm.h`, zero `libm.so.6` linkage, `FMA=0`, `-O0 == -O2` byte-identical), fixing a 1-ulp outward-rounding sign defect in `Zup2`'s pole-crossing branch, upward-rounding `qmax`, and outward-widening non-dyadic decimal box endpoints. Wrote out explicit self-contained derivations of the thin-ring theorem (Section 3) and the Langer-Schwarzian tail (Section 4), tightened the title and scope framing to the exact proved slice and open box, and updated the archived certificate outputs, SHA-256 ledger, Lean `Stitch` constants, and both PDFs.

**Version 1.0.2 (18 December 2026).** Added the repository URL to the citation file, updated the title-page colophon and companion introduction to show the Zenodo concept DOI, and rebuilt both PDFs. No theorem, constant or threshold changed.

**Version 1.0.1 (18 December 2026).** Stamped the Zenodo concept DOI in the code section, citation file and README.

**Version 1.0 (18 December 2026).** First public release.
