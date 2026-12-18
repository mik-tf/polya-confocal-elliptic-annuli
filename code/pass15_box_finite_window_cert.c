/* pass15_box_finite_window_cert.c : Pass 15, certified finite-k Polya window for a whole
 * closed BOX of confocal elliptic annuli  B = [m1lo, m1hi] x [m2lo, m2hi]  (m1hi < m2lo), and for single
 * shapes (box of width 0).  Certification core = pass13_finite_k_window_65_273_cert.c, unchanged.
 * Pass 15 changes against Pass 13:
 *   arguments 8, 9 (WMU1, WMU2): the shape used for the Weyl term W.  The domain (Mathieu/radial
 *     count N_up) is always (MU1, MU2) = arguments 1, 2.  Defaults WMU1 = MU1, WMU2 = MU2 (Pass 13).
 *     The program refuses to run unless MU1 <= WMU1 < WMU2 <= MU2.
 *   stdout is line buffered, so every printed unit-k line of a run stopped from outside is kept.
 *   LBMAX raised from 16384 to 131072 (row buffer only; overflow still sets fail_flag = 3).
 * Box theorem (exact Dirichlet domain monotonicity).  For (mu1, mu2) in B,
 *     Omega(mu1, mu2) = {mu1 < mu < mu2} is a subset of Omega(m1lo, m2hi),
 * so by min-max N_{mu1,mu2}(k^2) <= N_{m1lo,m2hi}(k^2).  The area in elliptic coordinates is
 *     |Omega(mu1, mu2)| = int_{mu1}^{mu2} int_0^{2pi} (sinh^2 mu + sin^2 eta) d eta d mu
 *                      = pi int_{mu1}^{mu2} cosh 2mu d mu = (pi/2)(sinh 2mu2 - sinh 2mu1),
 * increasing in mu2 and decreasing in mu1, so |Omega(mu1, mu2)| >= |Omega(m1hi, m2lo)|.  Running this
 * program with (MU1, MU2) = (m1lo, m2hi) and (WMU1, WMU2) = (m1hi, m2lo) certifies
 *     N_{m1lo,m2hi}(k^2) <= |Omega(m1hi, m2lo)| k^2/(4 pi)  on the k window,
 * hence N_{mu1,mu2}(k^2) <= |Omega(mu1, mu2)| k^2/(4 pi) for EVERY (mu1, mu2) in B (uncountably many).
 * Every argument is read with atof and the exact doubles used are printed with %.17g.
 * Original Pass 13 header follows.
 */
/* pass13_finite_k_window_65_273_cert.c : Pass 13, certified finite-k Polya window for the
 * confocal elliptic annulus Omega = {mu1 < mu < mu2} (focal half-distance 1), default shape (0.5, 1.5),
 * k from Kstart = 64 (end of the Pass 5 window) to Kmax = 273 (start of the Pass 12 tail).
 * Pass 13 changes against pass5_all_k_rtail_05_15_cert.c (certification core unchanged):
 *   argument 6 SMAX: cap on the q step of the march (Pass 5: 0.5).  Any cap is sound, since each
 *     accepted step [q_a, q_b] is checked by N_up(q_b) <= W(q_a); a larger cap only saves evaluations.
 *   argument 7 BTOL: relative stopping width of the Mathieu bisection (Pass 5: 1e-11).  The bisection
 *     keeps the invariant count(a) <= i, so the returned a is a certified lower bound l_i <= a_i for
 *     any BTOL; a larger BTOL only lowers l_i slightly (more conservative count).
 *   per unit k block, the minimum slack W(q_a) - N_up(q_b) is printed.
 * Original Pass 5 header follows.
 * Pass 5 changes against pass4_confocal_rtail_cert.c: start point Kstart (the march step condition
 * N_up(q_b) <= W(q_a) is local to [q_a, q_b], so [0, Kstart] and [Kstart, Kmax] certify independently),
 * Mathieu row buffer raised from 4096 to 16384.  The certification core is unchanged.
 *
 * Statement certified:  N(k^2) <= W(k) := |Omega| k^2/(4 pi) = k^2 (sinh 2mu2 - sinh 2mu1)/8
 * for every 0 <= k <= k_cert, where N counts Dirichlet eigenvalues <= k^2 with multiplicity.
 *
 * Method (proofs in the Pass 4 note, Section 3).
 *   (1) Separation, q = k^2/4:  Y'' + (a - 2q cos 2eta) Y = 0 (2pi-periodic, eigenvalues a_j(q)),
 *       R'' + (2q cosh 2mu - a) R = 0, R(mu1) = R(mu2) = 0.  Hellmann-Feynman monotonicity gives
 *       N(4q) = sum_j Z(a_j(q), q),  Z(a,q) = #{Dirichlet eigenvalues <= 0 of -d^2 + a - 2q cosh 2mu}.
 *   (2) Z is nonincreasing in a; a_j >= l_j (interval Sturm LDL^T counts with a Haynsworth pad,
 *       as in pass4_lemma_b_thin_ring_cert.c); Z(a) = 0 once a >= B = 2q cosh 2mu2.
 *   (3) Z(l,q) <= count for the piecewise-constant lower potential Vp_i = l - 2q cosh(2 m_{i+1}) on
 *       P equal pieces (min-max).  For that operator the Prufer angle theta (R = r sin, R' = r cos,
 *       theta(mu1) = 0) is propagated as an UPPER bound through the exact monotone piece maps
 *       (rotation in scaled angle when Vp < 0, Riccati tanh map when Vp > 0), and
 *       #{eigenvalues <= 0} = floor(theta(mu2)/pi) <= floor(theta_up/pi).
 *   (4) N and W are nondecreasing in q: on [q_a, q_b] it suffices that N_up(q_b) <= W(q_a).
 *       Adaptive march from q = 0.
 * Arithmetic: round to nearest, each op widened outward by 1 ulp (sqrt IEEE exact),
 * libm sin/cos/atan/tanh/cosh/sinh widened by 4 ulps (glibc < 4 ulp assumed).
 * Build: cc -std=c99 -O0|-O2 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -lm
 * Usage: ./a.out mu1 mu2 Kmax P Kstart SMAX BTOL  (defaults 0.5 1.5 273 1024 64 0.5 1e-11)
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>

typedef struct { double lo, hi; } iv;
static double dn1(double x) { return nextafter(x, -INFINITY); }
static double up1(double x) { return nextafter(x, INFINITY); }
static double dn4(double x) { return dn1(dn1(dn1(dn1(x)))); }
static double up4(double x) { return up1(up1(up1(up1(x)))); }
static iv pt(double a) { iv r; r.lo = a; r.hi = a; return r; }
static iv add(iv a, iv b) { iv r; r.lo = dn1(a.lo + b.lo); r.hi = up1(a.hi + b.hi); return r; }
static iv sub(iv a, iv b) { iv r; r.lo = dn1(a.lo - b.hi); r.hi = up1(a.hi - b.lo); return r; }
static iv neg(iv a) { iv r; r.lo = -a.hi; r.hi = -a.lo; return r; }
static iv mul(iv a, iv b) {
    double p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo, p4 = a.hi * b.hi, mn = p1, mx = p1;
    if (p2 < mn) mn = p2;
    if (p3 < mn) mn = p3;
    if (p4 < mn) mn = p4;
    if (p2 > mx) mx = p2;
    if (p3 > mx) mx = p3;
    if (p4 > mx) mx = p4;
    { iv r; r.lo = dn1(mn); r.hi = up1(mx); return r; }
}
static iv divp(iv a, iv b) { iv inv; inv.lo = dn1(1.0 / b.hi); inv.hi = up1(1.0 / b.lo); return mul(a, inv); }
static iv isqrt(iv a) { iv r; r.lo = a.lo <= 0 ? 0.0 : dn1(sqrt(a.lo)); r.hi = up1(sqrt(a.hi)); return r; }

static iv PI;
static int fail_flag = 0;

/* ---------- Mathieu: certified Sturm counts (same as pass4_lemma_b_thin_ring_cert.c) ---------- */
static double nb(int f, int i) { return f == 0 ? 2.0 * i : (f == 3 ? 2.0 * i + 2.0 : 2.0 * i + 1.0); }
/* certified number of eigenvalues < x of family f (infinite operator); -1 straddle, -2 pad fails */
static int count(int f, int N, double q, double x) {
    iv Q = pt(q), q2 = mul(Q, Q), X = pt(x), p = pt(1.0), t; int i, ng = 0;
    for (i = 0; i < N; i++) {
        double n = nb(f, i);
        iv d = pt(n * n);
        if (i == 0 && f == 1) d = add(pt(1.0), Q);
        if (i == 0 && f == 2) d = sub(pt(1.0), Q);
        t = sub(d, X);
        if (i > 0) { iv c2 = (f == 0 && i == 1) ? mul(pt(2.0), q2) : q2; t = sub(t, divp(c2, p)); }
        if (i == N - 1) {
            double m = nb(f, N); iv den = sub(sub(pt(m * m), X), mul(pt(2.0), Q)), s;
            if (den.lo <= 0) return -2;
            s.lo = 0.0; s.hi = divp(q2, den).hi; t = sub(t, s);
        }
        if (t.lo <= 0 && t.hi >= 0) return -1;
        if (t.hi < 0) ng++;
        p = t;
    }
    return ng;
}

/* ---------- Prufer upper-bound propagation ---------- */
/* split a point theta into n pi + t with t strictly inside (0, pi); theta may be bumped upward */
static double split(double *th, iv *nP, iv *t) {
    int it;
    for (it = 0; it < 64; it++) {
        double n = floor(*th / 3.141592653589793);
        *nP = mul(pt(n), PI);
        t->lo = dn1(*th - nP->hi); t->hi = up1(*th - nP->lo);
        if (t->lo > 1e-10 && t->hi < PI.lo - 1e-10) return n;
        *th = up1(*th + 1e-9);
    }
    fail_flag = 10; return 0.0;
}
static iv cotI(iv t) { /* t inside (0, pi) */
    iv c, s; double s1 = sin(t.lo), s2 = sin(t.hi);
    c.lo = dn4(cos(t.hi)); c.hi = up4(cos(t.lo));
    s.lo = dn4(s1 < s2 ? s1 : s2);
    s.hi = (t.lo <= 0.5 * PI.hi && t.hi >= 0.5 * PI.lo) ? 1.0 : up4(s1 > s2 ? s1 : s2);
    if (s.lo <= 0) { fail_flag = 11; s.lo = 1e-300; }
    return divp(c, s);
}
static double acot_hi(iv x) { return up1(0.5 * PI.hi - dn4(atan(x.lo))); } /* arccot decreasing, (0,pi) */
static double ADD_hi(double a, double b) { return up1(a + b); }

/* allowed piece (V = -w^2): cot psi = cot theta / w, psi' = w, cot theta = w cot psi */
static double map_allowed(double th, iv w, iv L) {
    iv nP, t, c; double psi;
    split(&th, &nP, &t); c = cotI(t);
    psi = ADD_hi(ADD_hi(nP.hi, acot_hi(divp(c, w))), mul(w, L).hi);
    split(&psi, &nP, &t); c = cotI(t);
    return ADD_hi(nP.hi, acot_hi(mul(w, c)));
}
/* forbidden piece (V = kap^2): z = cot theta, z(L) = kap (z0 + kap T)/(kap + z0 T), T = tanh(kap L) */
static double map_forbidden(double th, iv kap, iv L) {
    iv nP, t, z0, kl, T, D, Nm, zL; double n;
    n = split(&th, &nP, &t); z0 = cotI(t);
    kl = mul(kap, L); T.lo = dn4(tanh(kl.lo)); T.hi = up4(tanh(kl.hi));
    if (T.lo < 0) T.lo = 0.0;
    if (T.hi > 1) T.hi = 1.0;
    D = add(kap, mul(z0, T)); Nm = add(z0, mul(kap, T));
    if (D.lo > 0) { zL = divp(mul(kap, Nm), D); return ADD_hi(nP.hi, acot_hi(zL)); }
    {
        iv n1P = mul(pt(n + 1.0), PI);
        if (D.hi < 0) { zL = divp(neg(mul(kap, Nm)), neg(D)); return ADD_hi(n1P.hi, acot_hi(zL)); }
        /* sign of D undecided: at most one zero of R on a forbidden piece, so theta < (n+2) pi */
        return mul(pt(n + 2.0), PI).hi;
    }
}

#define PMAX 65536
static int P; static double mb[PMAX + 1]; static iv chb[PMAX + 1], Lp[PMAX];
static double MU1, MU2, WMU1, WMU2, SMAX = 0.5, BTOL = 1e-11;
static void init_pieces(void) {
    int i;
    for (i = 0; i <= P; i++) mb[i] = (i == P) ? MU2 : MU1 + (MU2 - MU1) * ((double)i / P);
    for (i = 0; i < P; i++) Lp[i] = sub(pt(mb[i + 1]), pt(mb[i]));
    for (i = 0; i <= P; i++) { double c = cosh(2.0 * mb[i]); chb[i].lo = dn4(c); chb[i].hi = up4(c); }
}
/* upper bound on Z(l, q) */
static int Zup(double l, double q) {
    iv Q2 = mul(pt(2.0), pt(q)); double th = 0.0, r; int i;
    for (i = 0; i < P; i++) {
        double Vp = sub(pt(l), mul(Q2, chb[i + 1])).lo;
        if (Vp > 1e-9) th = map_forbidden(th, isqrt(pt(Vp)), Lp[i]);
        else { if (Vp > -1e-9) Vp = -1e-9; th = map_allowed(th, isqrt(pt(-Vp)), Lp[i]); }
    }
    r = up1(th / PI.lo);
    return (int)floor(r);
}
/* upper bound on N(4q) */
#define LBMAX 131072
static double Lb[LBMAX];
static int Nup(double q, int *nlist) {
    iv B = mul(mul(pt(2.0), pt(q)), chb[P]); double Bx = B.hi; int f, tot = 0, nl = 0;
    for (f = 0; f < 4; f++) {
        int N = 2, nf = -1, i, it2; double lprev = -2.0 * q - 1.0;
        while (nb(f, N) * nb(f, N) < Bx + 2.0 * q + 10.0) N++;
        N += 4;
        /* Pass 13: both brackets may only move outward (a larger Bx adds rows, so N_up only grows;
           a lower floor stays below a_0 >= -2q), so geometric widening keeps every bound sound */
        for (it2 = 0; it2 < 100; it2++) { nf = count(f, N, q, Bx); if (nf >= 0) break; Bx = up1(Bx + 1e-6 * ldexp(1.0, it2 / 2)); }
        if (nf < 0) { fail_flag = 2; return 1 << 30; }
        for (it2 = 0; it2 < 60; it2++) { int c0 = count(f, N, q, lprev); if (c0 == 0) break; if (c0 > 0) it2 = 59; lprev = dn1(lprev - ldexp(1.0, it2)); }
        if (it2 == 60) { fail_flag = 4; return 1 << 30; }
        for (i = 0; i < nf; i++) {
            double a = lprev, b = Bx; int it;
            for (it = 0; it < 200 && b - a > BTOL * (1.0 + fabs(a)); it++) {
                double mid = 0.5 * (a + b); int c = count(f, N, q, mid);
                if (c >= 0 && c <= i) a = mid; else b = mid;
            }
            if (nl >= LBMAX) { fail_flag = 3; return 1 << 30; }
            Lb[nl++] = a; lprev = a;
        }
    }
    for (f = 0; f < nl; f++) tot += Zup(Lb[f], q);
    *nlist = nl;
    return tot;
}

int main(int argc, char **argv) {
    double Kmax, qmax, qc = 0.0, s = 0.01, smin = 1e-7, minslack = 1e300, qslack = 0.0, nextrep = 1.0;
    iv S, Sh; long nev = 0; double bslack = 1e300; int nl = 0, lastN = 0; double Kst;
    MU1 = argc > 1 ? atof(argv[1]) : 0.5; MU2 = argc > 2 ? atof(argv[2]) : 1.5;
    Kmax = argc > 3 ? atof(argv[3]) : 273.0; P = argc > 4 ? atoi(argv[4]) : 1024;
    Kst = argc > 5 ? atof(argv[5]) : 64.0;
    SMAX = argc > 6 ? atof(argv[6]) : 0.5; BTOL = argc > 7 ? atof(argv[7]) : 1e-11;
    setvbuf(stdout, NULL, _IOLBF, 0); /* line buffered: a killed run keeps every printed k line */
    WMU1 = argc > 8 ? atof(argv[8]) : MU1; WMU2 = argc > 9 ? atof(argv[9]) : MU2;
    if (!(MU1 <= WMU1 && WMU1 < WMU2 && WMU2 <= MU2 && MU1 >= 0.0)) {
        printf("REFUSED: need 0 <= MU1 <= WMU1 < WMU2 <= MU2 (domain monotonicity)\n"); return 2; }
    if (!(SMAX > 0.0)) SMAX = 0.5;
    if (!(BTOL > 0.0) || BTOL > 1e-4) BTOL = 1e-11;
    if (P < 4 || P > PMAX) P = 512;
    PI.lo = 3.141592653589793; PI.hi = up1(3.141592653589793);
    init_pieces();
    { double a = sinh(2.0 * WMU2), b = sinh(2.0 * WMU1); S = sub(pt(dn4(a)), pt(up4(b))); S.hi = up1(up4(a) - dn4(b)); }
    Sh = mul(S, pt(0.5)); /* W(q) = q S / 2 */
    qmax = dn1(Kmax * Kmax / 4.0);
    qc = dn1(Kst * Kst / 4.0); if (Kst <= 0.0) qc = 0.0; /* start at or below Kstart: overlap, no gap */
    nextrep = floor(Kst) + 1.0;
    printf("pass15_box_finite_window_cert  domain (mu1,mu2)=(%.17g,%.17g)  k in [%.17g, %.17g]  P=%d  SMAX=%g  BTOL=%g\n", MU1, MU2, Kst, Kmax, P, SMAX, BTOL);
    printf("  W shape (wmu1,wmu2)=(%.17g,%.17g); box B = [%.17g, %.17g] x [%.17g, %.17g]\n", WMU1, WMU2, MU1, WMU1, WMU2, MU2);
    printf("  W(k) = k^2 S/8,  S = sinh 2wmu2 - sinh 2wmu1 in [%.12f, %.12f]\n", S.lo, S.hi);
    printf("  k_report   N_up(k)   W(k) lower   (Mathieu rows used)   block min slack W(q_a) - N_up(q_b)\n");
    while (qc < qmax) {
        double qn = qc + s, wl; int n;
        if (qn > qmax) qn = qmax;
        n = Nup(qn, &nl); nev++;
        if (fail_flag) break;
        wl = mul(pt(qc), Sh).lo;
        if (n == 0 || (double)n <= wl) { /* N = 0 <= W trivially */
            if (wl - n < minslack && n > 0) { minslack = wl - n; qslack = qc; }
            if (n > 0 && wl - n < bslack) bslack = wl - n;
            qc = qn; lastN = n;
            while (2.0 * sqrt(qc) >= nextrep) {
                printf("  k>=%6.2f   %7d   %12.4f   (%d)  min slack since last line %.6f\n", nextrep, n, mul(pt(qc), Sh).lo, nl, bslack);
                bslack = 1e300;
                nextrep += 1.0;
            }
            s *= 1.5; if (s > SMAX) s = SMAX;
        } else {
            s *= 0.5;
            if (s < smin) break;
        }
    }
    {
        double kc = dn1(2.0 * dn1(sqrt(qc)));
        if (qc >= qmax && !fail_flag)
            printf("CERTIFIED: N(k^2) <= W(k) for all %.6f <= k <= %.6f  (q in [%.6f, %.6f], %ld N_up evaluations)\n", Kst, kc, Kst * Kst / 4.0, qc, nev);
        else
            printf("STOPPED at q=%.6f (k=%.6f), fail_flag=%d: certified only for %.6f <= k <= %.6f\n", qc, 2.0 * sqrt(qc), fail_flag, Kst, kc);
        printf("  last N_up = %d;  min slack W(q_a) - N_up(q_b) over steps with N_up > 0: %.6f at k=%.6f\n",
               lastN, minslack, 2.0 * sqrt(qslack));
    }
    return 0;
}
