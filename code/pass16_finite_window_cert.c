/* pass16_finite_window_cert.c : Pass 16, certified finite-k Polya window, fast version of
 * pass15_box_finite_window_cert.c (same theorem, same arguments, same output format).
 * Pass 16 changes against Pass 15 (speed only; every accept/reject decision is a certified bound):
 *   Zup2: radial Prufer upper bound in cot space (state n, z with psi_hi = n pi + arccot z), lower
 *     ends kept on every update; a straddle of the pole adds 2 to n (counted, reported).  Default.
 *     P16_ZMODE=1 selects the Pass 15 phase-form Zup for cross-checks.
 *   oscillatory pieces: c = dn1(1/up4(tan(b_hi))) <= cot(b), pieces with w L > 1.2 split into
 *     sub-steps; the same 4-ulp libm trust as Passes 14 and 15.
 *   eigenvalue guesses: linear extrapolation from the last two q, verified by fcount, else the
 *     Pass 15 warm start; only certified Sturm counts decide (fallback bisection unchanged).
 *   PADM = 4 pad with add-rows retry, outward rounding by arithmetic up1/dn1 (no nextafter), the
 *     potential cache QC, always_inline helpers (call overhead only, arithmetic unchanged).
 *   Usage: ./a.out mu1 mu2 Kmax P Kstart SMAX BTOL [WMU1 WMU2]; SMAX caps the step dq (q units).
 *
 * Pass 15 header follows.
 *
 * pass15_box_finite_window_cert.c : Pass 15, certified finite-k Polya window for a whole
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
/* Pass 16 outward rounding without libm nextafter (it was the main cost).  For finite x with
   |x| in [2^e, 2^(e+1)) one ulp is 2^(e-52) <= |x| 2^-52, so the exact value x + |x| 2^-52 + 2^-1074
   is at least the representable nextafter(x, +inf); round to nearest is monotone, so up1(x) >=
   nextafter(x, +inf).  The same argument with |x| 2^-50 + 4 2^-1074 gives up4(x) >= four
   nextafter steps (steps below or above x are at most one ulp of x).  dn1, dn4 are the mirror
   images.  Every endpoint is therefore at or outside the Pass 15 endpoint: never a weaker bound.
   Non-finite x falls back to nextafter. */
/* force inlining also at -O0 (call overhead only; the arithmetic is unchanged) */
#define INL __inline__ __attribute__((always_inline))
static INL double up1(double x) { return fabs(x) < INFINITY ? x + (fabs(x) * 0x1p-52 + 0x1p-1074) : nextafter(x, INFINITY); }
static INL double dn1(double x) { return fabs(x) < INFINITY ? x - (fabs(x) * 0x1p-52 + 0x1p-1074) : nextafter(x, -INFINITY); }
static INL double up4(double x) { return fabs(x) < INFINITY ? x + (fabs(x) * 0x1p-50 + 0x1p-1072) : up1(up1(up1(up1(x)))); }
static INL double dn4(double x) { return fabs(x) < INFINITY ? x - (fabs(x) * 0x1p-50 + 0x1p-1072) : dn1(dn1(dn1(dn1(x)))); }
static INL iv pt(double a) { iv r; r.lo = a; r.hi = a; return r; }
static INL iv add(iv a, iv b) { iv r; r.lo = dn1(a.lo + b.lo); r.hi = up1(a.hi + b.hi); return r; }
static INL iv sub(iv a, iv b) { iv r; r.lo = dn1(a.lo - b.hi); r.hi = up1(a.hi - b.lo); return r; }
static INL iv neg(iv a) { iv r; r.lo = -a.hi; r.hi = -a.lo; return r; }
static INL iv mul(iv a, iv b) {
    double p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo, p4 = a.hi * b.hi, mn = p1, mx = p1;
    if (p2 < mn) mn = p2;
    if (p3 < mn) mn = p3;
    if (p4 < mn) mn = p4;
    if (p2 > mx) mx = p2;
    if (p3 > mx) mx = p3;
    if (p4 > mx) mx = p4;
    { iv r; r.lo = dn1(mn); r.hi = up1(mx); return r; }
}
static INL iv divp(iv a, iv b) { iv inv; inv.lo = dn1(1.0 / b.hi); inv.hi = up1(1.0 / b.lo); return mul(a, inv); }
static INL iv isqrt(iv a) { iv r; r.lo = a.lo <= 0 ? 0.0 : dn1(sqrt(a.lo)); r.hi = up1(sqrt(a.hi)); return r; }

static iv PI;
static int fail_flag = 0;

/* ---------- Mathieu: certified Sturm counts (same as pass4_lemma_b_thin_ring_cert.c) ---------- */
static INL double nb(int f, int i) { return f == 0 ? 2.0 * i : (f == 3 ? 2.0 * i + 2.0 : 2.0 * i + 1.0); }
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
/* Pass 16: cot on (0, pi) from tan (2 libm calls instead of 4 sin/cos).  cot is decreasing,
   so cot(t) in [cot(t.hi), cot(t.lo)]; tan(x) is enclosed by [dn4, up4] (same 4-ulp libm
   assumption as everywhere else) and 1/x is decreasing on each sign, so the lower end of
   1/tan is 1/up4(tan) and the upper end is 1/dn4(tan) whenever the enclosure has one sign. */
static iv cotI(iv t) { /* t inside (0, pi) */
    iv c; double a = tan(t.hi), b = tan(t.lo), au = up4(a), ad = dn4(a), bu = up4(b), bd = dn4(b);
    if ((ad <= 0.0 && au >= 0.0) || (bd <= 0.0 && bu >= 0.0) || !(fabs(a) < INFINITY) || !(fabs(b) < INFINITY)) {
        fail_flag = 11; c.lo = -1e300; c.hi = 1e300; return c; }
    c.lo = dn1(1.0 / au); c.hi = up1(1.0 / bd);
    return c;
}
static double acot_hi(iv x) { return up1(0.5 * PI.hi - dn4(atan(x.lo))); } /* arccot decreasing, (0,pi) */
static INL double ADD_hi(double a, double b) { return up1(a + b); }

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
/* Pass 16: rescaled Prufer state.  th is an upper bound for a phase psi with
   cot psi = (y'/y) / sc, where sc > 0 is the current scale (sc = 1: standard theta).
   psi and theta lie in the same slab [n pi, (n+1) pi) (signs of y, y' are kept), so a
   rescale only maps cot by sc_old / sc_new inside the slab, and floor(psi/pi) counts
   the zeros of y.  On an allowed piece of scale w, psi' = w exactly.  This merges the
   two conversions per allowed piece of Pass 15 into one (same comparison potential). */
static double rescale(double th, iv s, iv w) {
    iv nP, t, c;
    split(&th, &nP, &t); c = cotI(t);
    return ADD_hi(nP.hi, acot_hi(divp(mul(c, s), w)));
}
/* upper bound on Z(l, q) */
static iv QC[PMAX + 1]; static double QCq = -1.0;
static int Zup(double l, double q) {
    iv Q2 = mul(pt(2.0), pt(q)), one = pt(1.0), sc = pt(1.0), w; double th = 0.0, r; int i;
    if (q != QCq) { for (i = 0; i <= P; i++) QC[i] = mul(Q2, chb[i]); QCq = q; } /* same values, cached per q */
    for (i = 0; i < P; i++) {
        double Vp = sub(pt(l), QC[i + 1]).lo;
        if (Vp > 1e-9) {
            if (!(sc.lo == 1.0 && sc.hi == 1.0)) { th = rescale(th, sc, one); sc = one; }
            th = map_forbidden(th, isqrt(pt(Vp)), Lp[i]);
        } else {
            if (Vp > -1e-9) Vp = -1e-9;
            w = isqrt(pt(-Vp)); th = rescale(th, sc, w); sc = w;
            th = ADD_hi(th, mul(w, Lp[i]).hi);
        }
    }
    r = up1(th / PI.lo);
    return (int)floor(r);
}
/* Pass 16 cot-space form of Zup (same comparison potential, same pieces, no libm call on an
   allowed piece).  State (n, z): the phase upper bound is psi_hi = n pi + arccot(z), arccot in
   (0, pi), where cot psi = (y'/y) / sc.  A lower z means a larger psi_hi, so every update takes
   the LOWER end of an outward interval evaluation, and every map used is increasing in z.
   Start: psi = 0 (y(mu1) = 0, y' > 0) is bounded by (0, ZBIG), arccot(ZBIG) > 0.
   Rescale sc -> w: z -> z sc / w (increasing).  Allowed piece (psi' = w on it, b = w L):
   cot(a + b) = (z c - 1) / (z + c) with c = cot b; a + b < pi iff z + c > 0, so the slab is
   kept when z + c > 0, advanced by one when z + c < 0; increasing in z on each branch, and
   decreasing in b, so c is replaced by a lower bound of cot(wL) (that is, b by an upper bound).
   c is taken as dn1(1 / up4(tan(b_hi))), the same 4-ulp libm trust (tan, tanh, atan) as Passes
   14 and 15; a step with wL > 1.2 is split into equal sub-steps (so tan stays below tan 1.2).  Forbidden piece: the
   Pass 15 map z -> kap (z + kap T)/(kap + z T) (increasing in z), slab kept when the denominator
   is > 0, advanced when < 0.  Any undecided sign: psi_hi := (n + 2) pi + arccot(ZBIG), a valid
   upper bound since a + b < 2 pi (counted in nstr).  At mu2: psi_hi lies in (n pi, (n+1) pi), so
   floor(psi_hi / pi) = n, the same quantity Pass 15 returned. */
#define ZBIG 1e150
static long nstr = 0;
static INL double mob_lo(double z, double c) {           /* lower end of (z c - 1)/(z + c), point inputs */
    iv Z = pt(z), C = pt(c);
    return divp(sub(mul(Z, C), pt(1.0)), add(Z, C)).lo; /* caller ensures z + c > 0 */
}
static int Zup2(double l, double q) {
    iv Q2 = mul(pt(2.0), pt(q)), sc = pt(1.0), w; double z = ZBIG; int n = 0, i;
    if (q != QCq) { for (i = 0; i <= P; i++) QC[i] = mul(Q2, chb[i]); QCq = q; }
    for (i = 0; i < P; i++) {
        double Vp = sub(pt(l), QC[i + 1]).lo;
        if (Vp > 1e-9) {
            iv kap = isqrt(pt(Vp)), kl, T, D, Nm, Zc = pt(z);
            if (!(sc.lo == 1.0 && sc.hi == 1.0)) { z = mul(Zc, sc).lo; Zc = pt(z); sc = pt(1.0); }
            kl = mul(kap, Lp[i]); T.lo = dn4(tanh(kl.lo)); T.hi = up4(tanh(kl.hi));
            if (T.lo < 0) T.lo = 0.0;
            if (T.hi > 1) T.hi = 1.0;
            D = add(kap, mul(Zc, T)); Nm = add(Zc, mul(kap, T));
            if (D.lo > 0) z = divp(mul(kap, Nm), D).lo;
            else if (D.hi < 0) { z = divp(neg(mul(kap, Nm)), neg(D)).lo; n += 1; }
            else { n += 2; z = ZBIG; nstr++; }
        } else {
            iv x; int m, j; double c;
            if (Vp > -1e-9) Vp = -1e-9;
            w = isqrt(pt(-Vp));
            z = mul(pt(z), divp(sc, w)).lo; sc = w;
            x = mul(w, Lp[i]);
            m = (int)ceil(x.hi / 1.2); if (m < 1) m = 1;
            if (m > 1) x = divp(x, pt((double)m));
            {   double t = up4(tan(x.hi));        /* x.hi <= 1.2 < pi/2: tan > 0 */
                c = dn1(1.0 / t); }
            for (j = 0; j < m; j++) {
                iv D = add(pt(z), pt(c));
                if (D.lo > 0) z = mob_lo(z, c);
                else if (D.hi < 0) { z = neg(divp(sub(mul(pt(z), pt(c)), pt(1.0)), neg(D))).hi; n += 1; }
                else { n += 2; z = ZBIG; nstr++; }
            }
        }
        if (!(fabs(z) < INFINITY)) { fail_flag = 12; return 1000000000; }
    }
    return n;
}
static int ZMODE = 2; /* 2: cot-space Zup2 (default); 1: Pass 15 phase-form Zup, for cross-checks */
static int ZU(double l, double q) { return ZMODE == 1 ? Zup(l, q) : Zup2(l, q); }
/* upper bound on N(4q) */
#define LBMAX 131072
static double Lb[LBMAX];
static double PADM = 4.0;
static long nzup = 0, ncert = 0, nfall = 0;
#define WMAX 32768
static double WL[4][WMAX], WT[WMAX], Wq[4] = {-1.0, -1.0, -1.0, -1.0}; static int Wn[4];
/* fewest rows with the Pass 16 pad margin at x */
static int rows_for(int f, double q, double x) {
    int N = 2; while (nb(f, N) * nb(f, N) < x + (2.0 + PADM) * q + 10.0) N++;
    return N + 4;
}
/* uncertified: number of eigenvalues < x of the N-row truncation (plain double LDL^T) */
static int fcount(int f, int N, double q, double x) {
    double p = 1.0, t; int i, ng = 0;
    for (i = 0; i < N; i++) {
        double n = nb(f, i), d = n * n;
        if (i == 0 && f == 1) d = 1.0 + q;
        if (i == 0 && f == 2) d = 1.0 - q;
        t = d - x;
        if (i > 0) t -= ((f == 0 && i == 1) ? 2.0 * q * q : q * q) / p;
        if (t == 0.0) t = -1e-300;
        if (t < 0) ng++;
        p = t;
    }
    return ng;
}
/* uncertified guess for a_i (only feeds a certified check) */
static double WL2[4][WMAX], Wq2[4] = {-1.0, -1.0, -1.0, -1.0}; static int Wn2[4];
static double approx_eig(int f, int i, double q, double lo, double hi) {
    double a = lo, b = hi; int it, warm = 0;
    if (Wn[f] > i && Wn2[f] > i && Wq2[f] >= 0.0 && Wq[f] > Wq2[f]) {
        /* linear extrapolation from the last two q values, narrow bracket */
        double g = WL[f][i] + (WL[f][i] - WL2[f][i]) * ((q - Wq[f]) / (Wq[f] - Wq2[f]));
        double e = 1e-3 * fabs(q - Wq[f]) + 1e-7 * (1.0 + fabs(g)), ga = g - e, gb = g + e;
        if (ga > a && gb < b && fcount(f, rows_for(f, q, ga), q, ga) <= i && fcount(f, rows_for(f, q, gb), q, gb) > i) { a = ga; b = gb; warm = 1; }
    }
    if (!warm && Wn[f] > i && Wq[f] >= 0.0) {
        double d = 2.0 * fabs(q - Wq[f]) + 1.0, ga = WL[f][i] - d, gb = WL[f][i] + d;
        if (ga > a && fcount(f, rows_for(f, q, ga), q, ga) <= i) a = ga;
        if (gb < b && fcount(f, rows_for(f, q, gb), q, gb) > i) b = gb;
    }
    for (it = 0; it < 100 && b - a > 1e-8 * (1.0 + fabs(a)); it++) {
        double mid = 0.5 * (a + b);
        if (fcount(f, rows_for(f, q, mid), q, mid) <= i) a = mid; else b = mid;
    }
    return a;
}
static int cmpd(const void *x, const void *y) { double a = *(const double *)x, b = *(const double *)y; return a < b ? -1 : (a > b ? 1 : 0); }
/* sum over j in [lo, hi] of a sound bound on Z(Lb[j]); zlo = Zup(Lb[lo]), zhi = Zup(Lb[hi]) */
static long zfill(int lo, int hi, int zlo, int zhi, double q) {
    int mid, zm;
    if (lo == hi) return zlo;
    if (zlo == zhi) return (long)zlo * (hi - lo + 1); /* every Z(Lb[j]) <= Z(Lb[lo]) <= zlo */
    if (hi == lo + 1) return (long)zlo + zhi;
    mid = lo + (hi - lo) / 2; zm = ZU(Lb[mid], q); nzup++;
    return zfill(lo, mid, zlo, zm, q) + zfill(mid, hi, zm, zhi, q) - zm;
}
static int Nup(double q, int *nlist) {
    iv B = mul(mul(pt(2.0), pt(q)), chb[P]); double Bx = B.hi; int f, tot = 0, nl = 0;
    for (f = 0; f < 4; f++) {
        int N = 2, nf = -1, i, it2; double lprev = -2.0 * q - 1.0;
        /* Pass 16: the truncation row N must clear Bx + 2q by PADM * q, so the Haynsworth pad
           [0, q^2/(m^2 - x - 2q)] is at most q/PADM and cannot straddle the last pivot (Pass 15 used
           a margin of 10, and the pad q^2/den ~ q^1.5 straddled from k ~ 500 on).  Any N is sound
           (count() is a certified count of the infinite operator for every N). */
        while (nb(f, N) * nb(f, N) < Bx + (2.0 + PADM) * q + 10.0) N++;
        N += 4;
        /* both brackets may only move outward (a larger Bx adds rows, so N_up only grows;
           a lower floor stays below a_0 >= -2q), so widening keeps every bound sound.
           Pass 16: on a failure first add rows, then widen Bx relatively. */
        for (it2 = 0; it2 < 100; it2++) {
            nf = count(f, N, q, Bx); if (nf >= 0) break;
            if (it2 < 20) N += 8; else Bx = up1(Bx * (1.0 + 1e-12 * ldexp(1.0, it2 - 20)));
        }
        if (nf < 0) { fail_flag = 2; return 1 << 30; }
        for (it2 = 0; it2 < 60; it2++) { int c0 = count(f, N, q, lprev); if (c0 == 0) break; if (c0 > 0) it2 = 59; lprev = dn1(lprev - ldexp(1.0, it2)); }
        if (it2 == 60) { fail_flag = 4; return 1 << 30; }
        for (i = 0; i < nf; i++) {
            double a = lprev, b = Bx, ap, g; int it, Nx, cg;
            /* Pass 16: an uncertified double-precision guess ap ~ a_i (warm started from the last q,
               |a_i(q) - a_i(q')| <= 2|q - q'|), then ONE certified count at g = ap - margin on the
               fewest rows the pad allows; count(g) <= i certifies a_i >= g.  Only the certified
               count decides; the guess can only cost a fallback (the Pass 15 interval bisection). */
            ap = approx_eig(f, i, q, lprev, Bx);
            g = dn1(ap - 1e-6 * (1.0 + fabs(ap)));
            if (g > a) {
                Nx = rows_for(f, q, g); if (Nx > N) Nx = N;
                cg = count(f, Nx, q, g); ncert++;
                if (cg < 0 && Nx < N) cg = count(f, N, q, g);
                if (cg >= 0 && cg <= i) a = g;
                else {
                    nfall++;
                    for (it = 0; it < 200 && b - a > BTOL * (1.0 + fabs(a)); it++) {
                        double mid = 0.5 * (a + b); int c = count(f, N, q, mid);
                        if (c >= 0 && c <= i) a = mid; else b = mid;
                    }
                }
            }
            if (nl >= LBMAX) { fail_flag = 3; return 1 << 30; }
            Lb[nl++] = a; lprev = a;
            if (i < WMAX) WT[i] = ap;
        }
        if (q != Wq[f]) { for (i = 0; i < Wn[f]; i++) WL2[f][i] = WL[f][i]; Wn2[f] = Wn[f]; Wq2[f] = Wq[f]; }
        Wn[f] = nf < WMAX ? nf : WMAX; Wq[f] = q;
        for (i = 0; i < Wn[f]; i++) WL[f][i] = WT[i];
    }
    /* Pass 16: Z(a, q) is nonincreasing in a (Hellmann-Feynman), so for sorted l_lo <= l_j <= l_hi,
       Z(l_j) <= Z(l_lo) <= Zup(l_lo).  Sort all lower bounds (every family) and fill index ranges
       whose end values agree with the left value; Zup is evaluated only where it changes. */
    qsort(Lb, (size_t)nl, sizeof(double), cmpd);
    if (nl > 0) { nzup += 2; tot = (int)zfill(0, nl - 1, ZU(Lb[0], q), ZU(Lb[nl - 1], q), q); }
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
    if (getenv("P16_ZMODE")) ZMODE = atoi(getenv("P16_ZMODE"));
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
    if (argc > 10) { /* probe mode: one N_up evaluation at k = Kstart, no certificate */
        double q0 = Kst * Kst / 4.0; int n0 = Nup(q0, &nl);
        printf("PROBE k=%.6f q=%.6f P=%d  N_up=%d  W_lo=%.4f  slack=%.4f  rows=%d  Zup calls=%ld  certified counts=%ld fallbacks=%ld  straddles=%ld  zmode=%d  fail_flag=%d\n",
               Kst, q0, P, n0, mul(pt(q0), Sh).lo, mul(pt(q0), Sh).lo - n0, nl, nzup, ncert, nfall, nstr, ZMODE, fail_flag);
        return 0;
    }
    printf("pass16_finite_window_cert  domain (mu1,mu2)=(%.17g,%.17g)  k in [%.17g, %.17g]  P=%d  SMAX=%g  BTOL=%g\n", MU1, MU2, Kst, Kmax, P, SMAX, BTOL);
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
            /* Pass 16: next step from the slack at q_b (step choice never affects soundness) */
            s = 0.9 * (mul(pt(qn), Sh).lo - n) / Sh.hi; if (!(s > smin)) s = smin;
            if (s > SMAX) s = SMAX;
        } else {
            s *= 0.5;
            if (s < smin) break;
        }
    }
    {
        double kc = dn1(2.0 * dn1(sqrt(qc)));
        if (qc >= qmax && !fail_flag)
            printf("CERTIFIED: N(k^2) <= W(k) for all %.6f <= k <= %.6f  (q in [%.6f, %.6f], %ld N_up evaluations, %ld certified counts, %ld fallbacks)\n", Kst, kc, Kst * Kst / 4.0, qc, nev, ncert, nfall);
        else
            printf("STOPPED at q=%.6f (k=%.6f), fail_flag=%d: certified only for %.6f <= k <= %.6f\n", qc, 2.0 * sqrt(qc), fail_flag, Kst, kc);
        printf("  last N_up = %d;  min slack W(q_a) - N_up(q_b) over steps with N_up > 0: %.6f at k=%.6f\n",
               lastN, minslack, 2.0 * sqrt(qslack));
        printf("  Zup mode %d, straddle events %ld\n", ZMODE, nstr);
    }
    return 0;
}
