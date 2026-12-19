---
title: "Can an elliptic ring outrun its area? An introduction to Pólya's conjecture on a confocal elliptic annulus slice and open box"
description: "A plain-language companion introduction to Dirichlet Pólya's Conjecture on a Fixed-Inner-Ellipse Slice and an Open Box of Confocal Elliptic Annuli. Version 2.0 corrects three statements of version 1.0.2 and upgrades all numerical certificates to zero-libm hardware directed-rounding interval arithmetic; see the Version history."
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
header_title: "Can an elliptic ring outrun its area?"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** This companion introduction to the research paper *Dirichlet Pólya's Conjecture on a Fixed-Inner-Ellipse Slice and an Open Box of Confocal Elliptic Annuli* explains, in plain words, what Pólya's conjecture says about the notes of a drum, why a ring bounded by two confocal ellipses is a natural test case, what is hard about thin rings and high notes, what the paper proves on its one-parameter slice and open two-dimensional box, and how the zero-`libm` directed-rounding interval certificates and Lean 4 assembly behind it can be verified.

**Keywords.** Pólya's conjecture; drum eigenvalues; confocal elliptic annuli; Mathieu functions; Weyl area law; interval arithmetic; computer-assisted proof; Lean 4.

*Version 2.0, 2026-12-19. DOI: 10.5281/zenodo.25392296. This text is licensed under CC BY 4.0.*

# A drum and its notes {#sec.drum}

Strike a drum and it sounds a fundamental tone and a ladder of overtones. Mathematically, the drum is a bounded region $\Omega$ of the plane whose edge is held fixed, and its notes are the frequencies $k$ for which the equation $-\Delta u=k^2u$ has a nonzero solution $u$ that vanishes on the edge. These are the Dirichlet eigenvalues of the Laplacian, and there are infinitely many of them, growing without bound.

Write $N(k)$ for the number of notes with frequency at most $k$, counted with multiplicity. In 1911 Weyl proved [Wey12] that for high frequencies this count depends, to first order, only on the area of the drum:
$$N(k)\approx\frac{|\Omega|}{4\pi}\,k^2 .$$
The shape of the drum only shows up in smaller correction terms.

# Pólya's bet {#sec.bet}

In 1954 Pólya conjectured that Weyl's area term is not only a good approximation but a ceiling [Pol54]:
$$N(k)\le\frac{|\Omega|}{4\pi}\,k^2\qquad\text{for every }k\ge0 .$$
In words: no drum ever has more notes below a given frequency than its area allows. Pólya proved this for drums that tile the plane, such as squares and many triangles [Pol61]. Seventy years later it is still open for most shapes. A breakthrough came in 2023, when Filonov, Levitin, Polterovich and Sher proved it for the disk and for balls in every dimension [FLPS23]. Their method uses the fact that the notes of a disk can be found one family at a time, by separating the variables.

# Elliptic drums with a hole {#sec.rings}

The next natural shapes after the disk are those built from ellipses. Elliptic coordinates $x=\cosh\mu\cos\nu$, $y=\sinh\mu\sin\nu$ turn every curve $\mu=\text{const}$ into an ellipse with foci at $(\pm1,0)$; such ellipses are called confocal. The region between two of them, $\mu_1<\mu<\mu_2$, is a confocal elliptic annulus: an elliptic drum with an elliptic hole. In these coordinates the drum equation separates into two ordinary differential equations of Mathieu type [DLMF28], one around the ring and one across it, so every note is labelled by a pair of whole numbers.

\begin{figure}[H]
\centering
\includegraphics[width=0.92\linewidth]{figures/confocal_annulus_coverage.pdf}
\caption{Left: the confocal elliptic annulus $\Omega(0.5,1.5)$ with its foci. Right: the plane of shapes $(\mu_1,\mu_2)$, with the fixed-inner-ellipse slice $\mu_1=0.5$, $0<h\le1$ covered by the research paper, the diagonal $h=0$, and the open two-dimensional box of shapes around $(0.5,1.5)$, enlarged for visibility.}
\end{figure}

Figure 1 shows one such ring and the exact set of shapes the research paper covers. On the left is the ring between the ellipses $\mu=0.5$ and $\mu=1.5$. On the right every point is one ring: the vertical segment is the one-parameter slice with inner ellipse $\mu_1=0.5$ and thickness $h=\mu_2-\mu_1$ between $0$ and $1$, and the small square is an open two-dimensional patch of shapes around $(0.5,1.5)$ in which both ellipses move.

# The difficulty: thin rings and high notes {#sec.difficulty}

Checking Pólya's inequality for one shape is already an infinite task, because there are infinitely many frequencies. Checking it for a slice or patch of shapes adds a second infinity. Two regimes are especially delicate. When the ring becomes very thin, the notes crowd together and the count comes close to the ceiling, so any rough estimate fails. When the frequency is very high, the count follows Weyl's law closely and one needs a sharp bound on the next correction term, which for a ring is negative and grows like the perimeter times $k$.

A simple observation tames a small patch of shapes. Making the ring thicker can only add notes below a given frequency, and it can only enlarge the area. So for a box of shapes it is enough to compare the count of the thickest ring in the box with the area term of the thinnest one. If that one comparison holds, it holds for every ring in the box at once.

# What the research paper proves {#sec.proves}

The paper proves Pólya's inequality for every frequency $k\ge0$ along the one-parameter slice $\mu_1=0.5$, $\mu_2=0.5+h$ with $0<h\le1$, including the limit of infinitely thin rings, and for every ring in the open two-dimensional box $[0.49995,0.50005]\times[1.49999,1.50001]$ around $(0.5,1.5)$. Three pieces fit together. For thin rings, a frozen-potential lattice count and a Langer turning-point bound close all frequencies at once up to thickness $0.0305$. For high frequencies, an explicit Langer-Schwarzian tail bound shows that the count stays below the ceiling by a margin that grows with $k$. Between the two, a rigorous interval certifier bounds the infinite Mathieu spectrum from below with a Haynsworth tail pad, bounds the radial zero count from above on piecewise-constant lower potentials, and marches across frequency intervals by monotonicity; when a thickness box is too wide, it is split in half and certified piece by piece.

# How much should you trust it? {#sec.trust}

Every numerical step is carried out by standalone C99 programs using hardware IEEE-754 directed-rounding interval arithmetic, with no external math library (`libm.so.6` absent from the compiled binaries), no fused multiply-add instructions, and byte-identical output at `-O0` and `-O2`. Every elementary transcendental function is enclosed directly by range-reduced Taylor series with explicit analytic remainder bounds, and the outputs are recorded with their SHA-256 digests in the research paper. The logical assembly, that the thin-ring theorem, the tail bound and the finite-window checks together cover every stated shape and every frequency, is checked in the Lean 4 proof assistant [dMU21], in 100 theorems with no axioms beyond the Lean core. A reader can rerun every program and every Lean file from the public code.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Nikolai Filonov, Michael Levitin, Iosif Polterovich and David Sher, whose proof for Euclidean balls [FLPS23] is the starting point of this work.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

The full argument, with every derivation, interval certificate and the Lean statement, is in the accompanying research paper, *Dirichlet Pólya's Conjecture on a Fixed-Inner-Ellipse Slice and an Open Box of Confocal Elliptic Annuli*, `polya-confocal-elliptic-annuli.pdf` (source `paper.md`).

# References {#sec.references .unnumbered}

[DLMF28] NIST Digital Library of Mathematical Functions, Chapter 28, "Mathieu Functions and Hill's Equation". https://dlmf.nist.gov/28

[dMU21] L. de Moura, S. Ullrich, "The Lean 4 theorem prover and programming language", in: Automated Deduction, CADE 28, Lecture Notes in Computer Science 12699, Springer, 2021, 625-635. https://doi.org/10.1007/978-3-030-79876-5_37

[FLPS23] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Euclidean balls", Invent. Math. 234 (2023), 129-169; arXiv:2203.07696. https://doi.org/10.1007/s00222-023-01198-1

[Pol54] G. Pólya, "Mathematics and Plausible Reasoning", Princeton University Press, Princeton, 1954.

[Pol61] G. Pólya, "On the eigenvalues of vibrating membranes", Proc. London Math. Soc. (3) 11 (1961), 419-433. https://doi.org/10.1112/plms/s3-11.1.419

[Wey12] H. Weyl, "Das asymptotische Verteilungsgesetz der Eigenwerte linearer partieller Differentialgleichungen", Math. Ann. 71 (1912), 441-479.

\newpage

# Version history {#sec.history .unnumbered}

**Version 2.0 (19 December 2026).** Aligned the title and exposition with the exact proved scope (the fixed-inner-ellipse slice and the open two-dimensional box) and updated the trust discussion to reflect the v2.0 upgrade to zero-`libm` hardware directed-rounding interval arithmetic across all certificates.

**Version 1.0.2 (18 December 2026).** Updated the title-page colophon to show the Zenodo concept DOI and rebuilt the PDF.

**Version 1.0 (18 December 2026).** First public release.
