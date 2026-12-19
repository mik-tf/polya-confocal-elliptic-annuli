/* pass15_box_finite_window_cert.c  (v2.0 zero-libm directed-rounding upgrade)
 *
 * Certified finite-k Polya window for a closed BOX of confocal elliptic annuli
 *   B = [m1lo, m1hi] x [m2lo, m2hi]  (m1hi < m2lo), and for single shapes.
 * Uses phase-form Prufer upper-bound propagation (independent cross-check against
 * pass16_finite_window_cert.c's cot-space Zup2 propagation).
 *
 * Arithmetic: zero-libm hardware IEEE-754 directed rounding via iv_zerolibm.h
 * (FE_UPWARD MXCSR + negation trick, hardware sqrtsd, certified Taylor enclosures for
 * sinh, cosh, tanh, sin, cos, cot, atan).  ZERO libm.so.6 linkage.
 * Decimal CLI endpoints are widened 1 ulp outward so non-dyadic decimal boxes are
 * strictly contained inside the certified interval box.
 *
 * Build (MT-401, zero-libm, FMA=0):
 *   gcc -std=c99 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -fno-builtin
 *       -Wall -Wno-unused-function -O0|-O2 pass15_box_finite_window_cert.c -o box_win_cert
 * Usage: ./box_win_cert mu1 mu2 Kmax P Kstart SMAX BTOL [WMU1 WMU2]
 */
#include <stdio.h>
#include <stdlib.h>
#include "iv_zerolibm.h"

#define IV_PRINTF(...) do { iv_set_nearest(); printf(__VA_ARGS__); iv_set_upward(); } while (0)

static IV_INL double dn1(double x) { return iv_bit_dn1(x); }
static IV_INL double up1(double x) { return iv_bit_up1(x); }
static IV_INL iv pt(double a) { return iv_pt(a); }
static IV_INL iv add(iv a, iv b) { return iv_add(a, b); }
static IV_INL iv sub(iv a, iv b) { return iv_sub(a, b); }
static IV_INL iv neg(iv a) { return iv_neg(a); }
static IV_INL iv mul(iv a, iv b) { return iv_mul(a, b); }
static IV_INL iv divp(iv a, iv b) { return iv_div(a, b); }
static IV_INL iv isqrt(iv a) { return iv_sqrt(a); }

static iv PI;
static int fail_flag = 0;

/* ---------- Mathieu: certified Sturm counts (infinite operator + Haynsworth Schur pad) ---------- */
static IV_INL double nb(int f, int i) { return f == 0 ? 2.0 * i : (f == 3 ? 2.0 * i + 2.0 : 2.0 * i + 1.0); }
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
            if (den.lo <= 0.0) return -2;
            s.lo = 0.0; s.hi = divp(q2, den).hi; t = sub(t, s);
        }
        if (t.lo <= 0.0 && t.hi >= 0.0) return -1;
        if (t.hi < 0.0) ng++;
        p = t;
    }
    return ng;
}

/* ---------- Prufer upper-bound propagation ---------- */
static double split(double *th, iv *nP, iv *t) {
    int it;
    for (it = 0; it < 64; it++) {
        double n = iv_floor(iv_div_rd(*th, IV_PI_LO));
        *nP = mul(pt(n), PI);
        t->lo = iv_sub_rd(*th, nP->hi); t->hi = iv_sub_ru(*th, nP->lo);
        if (t->lo > 1e-10 && t->hi < PI.lo - 1e-10) return n;
        *th = iv_add_ru(*th, 1e-9);
    }
    fail_flag = 10; return 0.0;
}
static iv cotI(iv t) { return iv_cot_0_pi(t, &fail_flag); }
static double acot_hi(iv x) {
    iv a = iv_atan(x);
    return iv_sub_ru(iv_ldexp_ru(PI.hi, -1), a.lo);
}
static IV_INL double ADD_hi(double a, double b) { return iv_add_ru(a, b); }

static double map_allowed(double th, iv w, iv L) {
    iv nP, t, c; double psi;
    split(&th, &nP, &t); c = cotI(t);
    psi = ADD_hi(ADD_hi(nP.hi, acot_hi(divp(c, w))), mul(w, L).hi);
    split(&psi, &nP, &t); c = cotI(t);
    return ADD_hi(nP.hi, acot_hi(mul(w, c)));
}
static double map_forbidden(double th, iv kap, iv L) {
    iv nP, t, z0, kl, T, D, Nm, zL; double n;
    n = split(&th, &nP, &t); z0 = cotI(t);
    kl = mul(kap, L); T = iv_tanh_pos(kl);
    D = add(kap, mul(z0, T)); Nm = add(z0, mul(kap, T));
    if (D.lo > 0.0) { zL = divp(mul(kap, Nm), D); return ADD_hi(nP.hi, acot_hi(zL)); }
    {
        iv n1P = mul(pt(n + 1.0), PI);
        if (D.hi < 0.0) { zL = divp(neg(mul(kap, Nm)), neg(D)); return ADD_hi(n1P.hi, acot_hi(zL)); }
        return mul(pt(n + 2.0), PI).hi;
    }
}

#define PMAX 65536
static int P; static double mb[PMAX + 1]; static iv chb[PMAX + 1], Lp[PMAX];
static double MU1, MU2, WMU1, WMU2, SMAX = 0.5, BTOL = 1e-11;
static void init_pieces(void) {
    int i;
    for (i = 0; i <= P; i++) {
        mb[i] = (i == P) ? MU2 : iv_add_rd(MU1, iv_mul_rd(iv_sub_rd(MU2, MU1), iv_div_rd((double)i, (double)P)));
        if (i > 0 && mb[i] < mb[i - 1]) mb[i] = mb[i - 1];
    }
    mb[P] = MU2;
    for (i = 0; i < P; i++) Lp[i] = sub(pt(mb[i + 1]), pt(mb[i]));
    for (i = 0; i <= P; i++) chb[i] = iv_cosh_pos(mul(pt(2.0), pt(mb[i])));
}
static int Zup(double l, double q) {
    iv Q2 = mul(pt(2.0), pt(q)); double th = 0.0, r; int i;
    for (i = 0; i < P; i++) {
        double Vp = sub(pt(l), mul(Q2, chb[i + 1])).lo;
        if (Vp > 1e-9) th = map_forbidden(th, isqrt(pt(Vp)), Lp[i]);
        else { if (Vp > -1e-9) Vp = -1e-9; th = map_allowed(th, isqrt(pt(-Vp)), Lp[i]); }
    }
    r = iv_div_ru(th, PI.lo);
    return (int)iv_floor(r);
}
#define LBMAX 131072
static double Lb[LBMAX];
static int Nup(double q, int *nlist) {
    iv B = mul(mul(pt(2.0), pt(q)), chb[P]); double Bx = B.hi; int f, tot = 0, nl = 0;
    for (f = 0; f < 4; f++) {
        int N = 2, nf = -1, i, it2; double lprev = iv_sub_rd(iv_mul_rd(-2.0, q), 1.0);
        while (nb(f, N) * nb(f, N) < Bx + 2.0 * q + 10.0) N++;
        N += 4;
        for (it2 = 0; it2 < 100; it2++) { nf = count(f, N, q, Bx); if (nf >= 0) break; Bx = iv_add_ru(Bx, iv_mul_ru(1e-6, iv_ldexp_ru(1.0, it2 / 2))); }
        if (nf < 0) { fail_flag = 2; return 1 << 30; }
        for (it2 = 0; it2 < 60; it2++) { int c0 = count(f, N, q, lprev); if (c0 == 0) break; if (c0 > 0) it2 = 59; lprev = iv_sub_rd(lprev, iv_ldexp_ru(1.0, it2)); }
        if (it2 == 60) { fail_flag = 4; return 1 << 30; }
        for (i = 0; i < nf; i++) {
            double a = lprev, b = Bx; int it;
            for (it = 0; it < 200 && b - a > BTOL * (1.0 + iv_fabs(a)); it++) {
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
    double raw_mu1, raw_mu2, raw_wmu1, raw_wmu2;
    raw_mu1 = argc > 1 ? atof(argv[1]) : 0.5; raw_mu2 = argc > 2 ? atof(argv[2]) : 1.5;
    Kmax = argc > 3 ? atof(argv[3]) : 273.0; P = argc > 4 ? atoi(argv[4]) : 1024;
    Kst = argc > 5 ? atof(argv[5]) : 64.0;
    SMAX = argc > 6 ? atof(argv[6]) : 0.5; BTOL = argc > 7 ? atof(argv[7]) : 1e-11;
    setvbuf(stdout, NULL, _IOLBF, 0);
    raw_wmu1 = argc > 8 ? atof(argv[8]) : raw_mu1; raw_wmu2 = argc > 9 ? atof(argv[9]) : raw_mu2;

    MU1 = raw_mu1 > 0.0 ? dn1(raw_mu1) : 0.0;
    MU2 = up1(raw_mu2);
    WMU1 = up1(raw_wmu1);
    WMU2 = dn1(raw_wmu2);
    if (!(MU1 <= WMU1 && WMU1 < WMU2 && WMU2 <= MU2 && MU1 >= 0.0)) {
        printf("REFUSED: need 0 <= MU1 <= WMU1 < WMU2 <= MU2 (domain monotonicity)\n"); return 2; }
    if (!(SMAX > 0.0)) SMAX = 0.5;
    if (!(BTOL > 0.0) || BTOL > 1e-4) BTOL = 1e-11;
    if (P < 4 || P > PMAX) P = 512;

    iv_init_rounding();
    PI = iv_pi_iv();
    init_pieces();
    S = sub(iv_sinh(mul(pt(2.0), pt(WMU2))), iv_sinh(mul(pt(2.0), pt(WMU1))));
    Sh = mul(S, pt(0.5));
    qmax = iv_div_ru(iv_mul_ru(Kmax, Kmax), 4.0);
    qc = Kst <= 0.0 ? 0.0 : iv_div_rd(iv_mul_rd(Kst, Kst), 4.0);
    nextrep = iv_floor(Kst) + 1.0;
    IV_PRINTF("pass15_box_finite_window_cert (zero-libm)  domain (mu1,mu2)=(%.17g,%.17g)  k in [%.17g, %.17g]  P=%d  SMAX=%g  BTOL=%g\n", raw_mu1, raw_mu2, Kst, Kmax, P, SMAX, BTOL);
    IV_PRINTF("  W shape (wmu1,wmu2)=(%.17g,%.17g); box B = [%.17g, %.17g] x [%.17g, %.17g]\n", raw_wmu1, raw_wmu2, MU1, WMU1, WMU2, MU2);
    IV_PRINTF("  W(k) = k^2 S/8,  S = sinh 2wmu2 - sinh 2wmu1 in [%.12f, %.12f]\n", S.lo, S.hi);
    IV_PRINTF("  k_report   N_up(k)   W(k) lower   (Mathieu rows used)   block min slack W(q_a) - N_up(q_b)\n");
    while (qc < qmax) {
        double qn = iv_add_rd(qc, s), wl; int n;
        if (qn <= qc) qn = up1(qc);
        if (qn > qmax) qn = qmax;
        n = Nup(qn, &nl); nev++;
        if (fail_flag) break;
        wl = mul(pt(qc), Sh).lo;
        if (n == 0 || (double)n <= wl) {
            double sl = iv_sub_rd(wl, (double)n);
            if (sl < minslack && n > 0) { minslack = sl; qslack = qc; }
            if (n > 0 && sl < bslack) bslack = sl;
            qc = qn; lastN = n;
            while (iv_mul_rd(2.0, iv_sqrt_rd(qc)) >= nextrep) {
                IV_PRINTF("  k>=%6.2f   %7d   %12.4f   (%d)  min slack since last line %.6f\n", nextrep, n, mul(pt(qc), Sh).lo, nl, bslack);
                bslack = 1e300;
                nextrep += 1.0;
            }
            s = iv_mul_rd(s, 1.5); if (s > SMAX) s = SMAX;
        } else {
            s = iv_mul_rd(s, 0.5);
            if (s < smin) break;
        }
    }
    {
        double kc = iv_mul_rd(2.0, iv_sqrt_rd(qc));
        if (qc >= qmax && !fail_flag)
            IV_PRINTF("CERTIFIED: N(k^2) <= W(k) for all %.6f <= k <= %.6f  (q in [%.6f, %.6f], %ld N_up evaluations)\n", Kst, kc, Kst * Kst / 4.0, qc, nev);
        else
            IV_PRINTF("STOPPED at q=%.6f (k=%.6f), fail_flag=%d: certified only for %.6f <= k <= %.6f\n", qc, iv_mul_rd(2.0, iv_sqrt_rd(qc)), fail_flag, Kst, kc);
        IV_PRINTF("  last N_up = %d;  min slack W(q_a) - N_up(q_b) over steps with N_up > 0: %.6f at k=%.6f\n",
                  lastN, minslack, iv_mul_rd(2.0, iv_sqrt_rd(qslack)));
    }
    return 0;
}
