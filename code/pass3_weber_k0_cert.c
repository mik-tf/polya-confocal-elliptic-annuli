/* pass3_weber_k0_cert.c : Pass 3, Weber phase-shift constant at the K=0 separatrix.
 *
 * Certifies an enclosure of  S = sup_{a in R} |phi(a)|,
 *   phi(a) = (1/2) Im lnGamma(1/2 + i a) - (a/2) ln|a| + a/2   (odd in a, phi(0)=0),
 * the Weber (parabolic cylinder) connection phase that enters the K=0 collar rule
 *   I(e_j) - m = +-(1/pi) arctan(exp(-pi kappa)) + phi(kappa)/pi .
 * Then prints the per-crossing shift bound 1/4 + S/pi (kappa = 0 value is exactly 1/4).
 *
 * Method (all bounds rigorous, outward rounded):
 *  - recurrence  Im lnGamma(1/2+ia) = Im lnGamma(w) - sum_{k=0}^{N-1} atan(a/(k+1/2)),  w = N+1/2+ia;
 *  - Stirling with one Bernoulli term and the DLMF 5.11.ii remainder bound
 *      |R| <= sec^4(ph w/2) / (360 |w|^3) <= 1/(90 |w|^3)  (|ph w| < pi/2);
 *    so phi(a) = (N/2) atan(a/x) + (a/4) ln(x^2+a^2) - a/(24(x^2+a^2))
 *               - (1/2) sum_k atan(a/(k+1/2)) - (a/2) ln a + R/2,   x = N+1/2;
 *  - each piece is monotone on a cell (or bounded by an interval product), giving a cell enclosure;
 *  - branch and bound on [A0, A1] = [1e-3, 8]; analytic bounds on [0, A0] and [A1, inf).
 * Arithmetic: round to nearest, every +,-,*,/,sqrt widened outward by 1 ulp, every libm
 * atan/log widened by 4 ulps (assumes glibc atan/log error < 4 ulp; sqrt is IEEE exact).
 * Build: cc -std=c99 -O0|-O2 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -lm
 */
#include <stdio.h>
#include <math.h>

typedef struct { double lo, hi; } iv;

static double dn1(double x) { return nextafter(x, -INFINITY); }
static double up1(double x) { return nextafter(x, INFINITY); }
static double dn4(double x) { return dn1(dn1(dn1(dn1(x)))); }
static double up4(double x) { return up1(up1(up1(up1(x)))); }

static iv pt(double a) { iv r; r.lo = a; r.hi = a; return r; }
static iv add(iv a, iv b) { iv r; r.lo = dn1(a.lo + b.lo); r.hi = up1(a.hi + b.hi); return r; }
static iv sub(iv a, iv b) { iv r; r.lo = dn1(a.lo - b.hi); r.hi = up1(a.hi - b.lo); return r; }
static iv mul(iv a, iv b) {
    double p[4]; int i; iv r;
    p[0] = a.lo * b.lo; p[1] = a.lo * b.hi; p[2] = a.hi * b.lo; p[3] = a.hi * b.hi;
    r.lo = p[0]; r.hi = p[0];
    for (i = 1; i < 4; i++) { if (p[i] < r.lo) r.lo = p[i]; if (p[i] > r.hi) r.hi = p[i]; }
    r.lo = dn1(r.lo); r.hi = up1(r.hi); return r;
}
static iv divp(iv a, iv b) { /* b > 0 */
    iv inv; inv.lo = dn1(1.0 / b.hi); inv.hi = up1(1.0 / b.lo); return mul(a, inv);
}
static iv iatan(iv a) { iv r; r.lo = dn4(atan(a.lo)); r.hi = up4(atan(a.hi)); return r; }
static iv ilog(iv a) { iv r; r.lo = dn4(log(a.lo)); r.hi = up4(log(a.hi)); return r; }
static iv sc(double c, iv a) { return mul(pt(c), a); }

#define NSHIFT 200
static const double XS = NSHIFT + 0.5;

/* pieces at a point a > 0 */
static iv P1(double a) { return sc(0.5 * NSHIFT, iatan(divp(pt(a), pt(XS)))); }
static iv P2(double a) { iv s = add(pt(XS * XS), mul(pt(a), pt(a))); return mul(sc(0.25, pt(a)), ilog(s)); }
static iv P3(double a) { iv s = add(pt(XS * XS), mul(pt(a), pt(a))); iv t = divp(pt(a), sc(24.0, s)); iv r; r.lo = -t.hi; r.hi = -t.lo; return r; }
static iv P4(double a) {
    iv s = pt(0.0); int k; iv r;
    for (k = 0; k < NSHIFT; k++) s = add(s, iatan(divp(pt(a), pt(k + 0.5))));
    s = sc(0.5, s); r.lo = -s.hi; r.hi = -s.lo; return r;
}
static iv G(double a) { /* -a ln a */ iv l = ilog(pt(a)); iv r = mul(pt(a), l); iv o; o.lo = -r.hi; o.hi = -r.lo; return o; }
static iv RB(void) { /* |R|/2 <= 1/(180 XS^3) */
    double x3 = up1(up1(XS * XS) * XS); double b = up1(1.0 / dn1(180.0 * x3)); iv r; r.lo = -b; r.hi = b; return r;
}
static const double INV_E_HI = 0.3678794411714424; /* > 1/e */
static const double INV_E_LO = 0.3678794411714423; /* < 1/e */

/* enclosure of phi on [a,b], 0 < a <= b < XS */
static iv enc(double a, double b) {
    iv lo1 = P1(a), hi1 = P1(b), lo2 = P2(a), hi2 = P2(b);
    iv lo3 = P3(b), hi3 = P3(a), lo4 = P4(b), hi4 = P4(a);
    iv g, e, s;
    if (b <= INV_E_LO) { iv ga = G(a), gb = G(b); g.lo = ga.lo; g.hi = gb.hi; }
    else if (a >= INV_E_HI) { iv ga = G(a), gb = G(b); g.lo = gb.lo; g.hi = ga.hi; }
    else { iv ga = G(a), gb = G(b); g.lo = ga.lo < gb.lo ? ga.lo : gb.lo; g.hi = INV_E_HI; }
    g = sc(0.5, g);
    s.lo = lo1.lo; s.hi = hi1.hi;
    e.lo = lo2.lo; e.hi = hi2.hi; s = add(s, e);
    e.lo = lo3.lo; e.hi = hi3.hi; s = add(s, e);
    e.lo = lo4.lo; e.hi = hi4.hi; s = add(s, e);
    s = add(s, g);
    s = add(s, RB());
    return s;
}

static double Lbest, Ubest; static long ncells, nleaf; static double argbest;
static void search(double a, double b, double sgn, int depth) {
    iv e = enc(a, b); double hi = sgn > 0 ? e.hi : -e.lo;
    ncells++;
    if (hi <= Lbest) return;
    if (b - a < 1e-9 || depth > 60) { nleaf++; if (hi > Ubest) Ubest = hi; return; }
    {
        double m = 0.5 * (a + b); iv p = enc(m, m); double v = sgn > 0 ? p.lo : -p.hi;
        if (v > Lbest) { Lbest = v; argbest = m; }
        search(a, m, sgn, depth + 1); search(m, b, sgn, depth + 1);
    }
}

int main(void) {
    const double A0 = 1e-3, A1 = 8.0;
    double supP_lo, supP_hi, supM_lo, supM_hi, S_lo, S_hi, smallb, tailb, argP;
    iv PI, S, q, c;
    long cellsP;
    PI.lo = 3.141592653589793; PI.hi = up1(3.141592653589793);

    /* [0, A0]: |phi| <= (A0/2)*1.96352 + G(A0)/2 + A0/2, using -psi(1/2) = 1.963510026...,
       Re psi(1/2+it) increasing in t with Re psi(1/2+it) - psi(1/2) <= 7 zeta(3) t^2 < 1e-5 here,
       and -a ln a increasing on [0, 1/e]. */
    { iv t = add(add(sc(0.5 * 1.96352, pt(A0)), sc(0.5, G(A0))), sc(0.5, pt(A0))); smallb = t.hi; }
    /* [A1, inf): Stirling at w = 1/2 + ia:  |phi| <= 1/(16a) + 1/(24a) + 1/(180 a^3) */
    { iv t = add(add(divp(pt(1.0), pt(16.0 * A1)), divp(pt(1.0), pt(24.0 * A1))),
                 divp(pt(1.0), pt(180.0 * A1 * A1 * A1))); tailb = t.hi; }

    Lbest = 0.0; Ubest = 0.0; ncells = 0; nleaf = 0; argbest = 0;
    search(A0, A1, +1.0, 0);
    supP_lo = Lbest; supP_hi = Ubest > Lbest ? Ubest : Lbest; argP = argbest; cellsP = ncells;
    Lbest = -1.0; Ubest = -1.0; ncells = 0; nleaf = 0;
    search(A0, A1, -1.0, 0);
    supM_lo = Lbest; supM_hi = Ubest > Lbest ? Ubest : Lbest;

    S_lo = supP_lo; S_hi = supP_hi;
    if (supM_hi > S_hi) S_hi = supM_hi;
    if (smallb > S_hi) S_hi = smallb;
    if (tailb > S_hi) S_hi = tailb;
    S.lo = S_lo; S.hi = S_hi;

    printf("pass3_weber_k0_cert  NSHIFT=%d  grid [%.3g, %.3g]\n", NSHIFT, A0, A1);
    printf("bound on [0,A0]          : |phi| <= %.12f\n", smallb);
    printf("bound on [A1,inf)        : |phi| <= %.12f\n", tailb);
    printf("sup phi  on [A0,A1]      : [%.12f, %.12f]  near a = %.8f  (cells %ld)\n", supP_lo, supP_hi, argP, cellsP);
    printf("sup(-phi) on [A0,A1]     : [%.12f, %.12f]  (cells %ld)\n", supM_lo, supM_hi, ncells);
    printf("CERTIFIED S = sup|phi|   : [%.12f, %.12f]\n", S.lo, S.hi);
    printf("WP1 (a407fe36) interval  : [0.075241056969, 0.075241717773]  consistent: %s\n",
           (S.lo <= 0.075241717773 && S.hi >= 0.075241056969) ? "YES" : "NO");
    q = divp(S, PI);
    printf("S/pi                     : [%.12f, %.12f]\n", q.lo, q.hi);
    c = add(pt(0.25), q);
    printf("kappa=0 shift (exact)    : 1/4 = arctan(1)/pi, phi(0)=0\n");
    printf("CERTIFIED per-crossing |I-m| <= 1/4 + S/pi <= %.12f\n", c.hi);
    printf("CERTIFIED two-crossing  sum  <= 1/2 + 2S/pi <= %.12f\n", add(pt(0.5), sc(2.0, q)).hi);
    printf("Olver constants imported from a407fe36 (certified there, Weber equation, Dirichlet):\n");
    printf("  Lambda_W = 1.895463881  K_lo = 1.045500787  V_tail(20) = 0.004473501  (not recomputed here)\n");
    return 0;
}
