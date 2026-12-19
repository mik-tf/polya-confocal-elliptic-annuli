/* pass5_all_q_lemma_b_cert.c  (v2.0 zero-libm directed-rounding upgrade)
 *
 * Certifies Lemma B (per-row Mathieu phase bound M(b,q) - F(b,q) <= E_row) on any
 * q-window [Qs, Q1] via interval Sturm LDL^T counts + Haynsworth Schur pad + tail bound.
 * Arithmetic: zero-libm hardware IEEE-754 directed rounding via iv_zerolibm.h.
 * Build: gcc -std=c99 -O0|-O2 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -fno-builtin
 * Usage: ./a.out Q1 Etarget dmin Qs [Eext Qext]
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
static IV_INL iv mul(iv a, iv b) { return iv_mul(a, b); }
static IV_INL iv divp(iv a, iv b) { return iv_div(a, b); }
static IV_INL iv isqrt(iv a) { return iv_sqrt(a); }

static iv PI;
static int fail_flag = 0;

static IV_INL double nb(int f, int i) { return f == 0 ? 2.0 * i : (f == 3 ? 2.0 * i + 2.0 : 2.0 * i + 1.0); }

static int count(int f, int N, double q, double x) {
    iv Q = pt(q), q2 = mul(Q, Q), X = pt(x), p = pt(1.0), t; int i, neg = 0;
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
        if (t.hi < 0.0) neg++;
        p = t;
    }
    return neg;
}

#define NR 8192
static double cu[NR];
static void init_cos(void) {
    iv h = divp(mul(PI, pt(0.5)), pt((double)NR)); int i;
    for (i = 0; i < NR; i++) {
        double t = mul(h, pt((double)i)).lo, x2;
        iv s, c;
        if (t < 0.0) t = 0.0;
        x2 = iv_mul_rd(2.0, t);
        if (x2 > IV_PI_LO) x2 = IV_PI_LO;
        iv_sincos_pt_0_pi(x2, &s, &c);
        cu[i] = c.hi > 1.0 ? 1.0 : c.hi;
    }
}
static double flo2(double b, double q, double *rem) {
    iv B = pt(b), Q = pt(q), q2 = mul(Q, Q), sb = isqrt(B), dd = sub(B, mul(pt(2.0), Q)), sd = isqrt(dd);
    iv t1 = divp(q2, mul(pt(2.0), mul(B, sb)));
    iv d35 = mul(mul(mul(dd, dd), dd), sd);
    iv t2 = divp(mul(pt(15.0 / 32.0), mul(q2, q2)), d35);
    iv r = sub(sub(mul(pt(2.0), sb), t1), t2);
    if (rem) *rem = t2.hi;
    return r.lo;
}
static double riem(double b, double q) {
    iv s = pt(0.0), B = pt(b), Q2 = pt(2.0 * q); int i;
    for (i = 0; i < NR; i++) {
        iv a = sub(B, mul(Q2, pt(cu[i])));
        if (a.lo <= 0.0) continue;
        s = add(s, pt(isqrt(a).lo));
    }
    return mul(s, divp(pt(2.0), pt((double)NR))).lo;
}
static double Flow(double b, double q) {
    double rem, f2;
    if (b <= -2.0 * q) return 0.0;
    if (b > 2.0 * q && iv_sub_rd(b, iv_mul_ru(2.0, q)) > 0.0) {
        f2 = flo2(b, q, &rem);
        if (rem < 1e-6) return f2;
        { double fr = riem(b, q); return fr > f2 ? fr : f2; }
    }
    return riem(b, q);
}

static double Utail(int m, double q) {
    iv Q = pt(q), q2 = mul(Q, Q), m1 = pt(m + 1.0), den = sub(pt(4.0 * m + 8.0), mul(pt(2.0), Q)), eps, X, sX, Xm2q, u;
    if (den.lo <= 0.0) return 1e300;
    if (2.0 * m + 3.0 < 2.0 * q) return 1e300;
    eps = divp(q2, den); eps.lo = 0.0 > eps.lo ? 0.0 : eps.lo;
    X = sub(mul(m1, m1), pt(eps.hi)); X.hi = X.lo;
    Xm2q = sub(X, mul(pt(2.0), Q));
    if (Xm2q.lo <= 0.0) return 1e300;
    Xm2q.hi = Xm2q.lo;
    sX = isqrt(X);
    u = add(pt(1.0), divp(mul(pt(2.0), pt(eps.hi)), add(m1, pt(sX.lo))));
    u = add(u, divp(q2, mul(pt(2.0), mul(X, pt(sX.lo)))));
    u = add(u, divp(mul(pt(15.0 / 32.0), mul(q2, q2)), mul(mul(mul(Xm2q, Xm2q), Xm2q), pt(isqrt(Xm2q).lo))));
    return u.hi;
}

static int cmpd(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b; return x < y ? -1 : (x > y ? 1 : 0);
}

#define MAXL 8192
static double Lbuf[MAXL];
static int last_mt; static double last_tail;
static double Ecell(double q0, double d, double Etarget, int *jarg) {
    double qhi = iv_add_ru(q0, d), best = -1e300; int m, f, j, nL = 0;
    for (m = 1; m < 4000; m++) if (Utail(m, qhi) <= Etarget) break;
    if (m >= 4000) { fail_flag = 1; return 1e300; }
    last_mt = m; last_tail = Utail(m, qhi);
    best = last_tail; *jarg = -1;
    for (f = 0; f < 4; f++) {
        int N = 2, i; double lo, xmax, lprev;
        while (nb(f, N) < m + 6) N++;
        xmax = nb(f, N) * nb(f, N) - 2.0 * q0 - 1.0;
        lo = -2.0 * q0 - 1.0;
        if (count(f, N, q0, lo) != 0) { fail_flag = 2; return 1e300; }
        lprev = lo;
        for (i = 0; nb(f, i) <= m + 3; i++) {
            double a = lprev, b = xmax; int it;
            for (it = 0; it < 200 && b - a > 1e-10 * (1.0 + iv_fabs(a)); it++) {
                double mid = 0.5 * (a + b); int c = count(f, N, q0, mid);
                if (c >= 0 && c <= i) a = mid; else b = mid;
            }
            if (nL >= MAXL) { fail_flag = 3; return 1e300; }
            Lbuf[nL++] = a; lprev = a;
        }
        for (i = 0; i < 2 * m + 2; i++) { if (nL >= MAXL) { fail_flag = 3; return 1e300; } Lbuf[nL++] = lprev; }
    }
    qsort(Lbuf, (size_t)nL, sizeof(double), cmpd);
    for (j = 0; j <= 2 * m; j++) {
        double b = iv_sub_rd(Lbuf[j], iv_mul_ru(4.0, d)), v = iv_sub_ru((double)(j + 1), Flow(b, q0));
        if (v > best) { best = v; *jarg = j; }
    }
    return best;
}

static double Ewin; static long ncell; static double binmax[4096]; static int binj[4096]; static int binoff; static double dsmall;
static double Etar, dminv;
static void cell(double qa, double qb) {
    double q0 = 0.5 * (qa + qb), d = 0.5 * (qb - qa); int ja; double e = Ecell(q0, d, Etar, &ja); int bn;
    ncell++;
    if (e > Etar && d > dminv) { cell(qa, q0); cell(q0, qb); return; }
    if (d < dsmall) dsmall = d;
    if (e > Ewin) Ewin = e;
    bn = (int)iv_floor(qa) - binoff;
    if (bn >= 0 && bn < 4096 && e > binmax[bn]) { binmax[bn] = e; binj[bn] = ja; }
}

int main(int argc, char **argv) {
    double Q0 = argc > 1 ? atof(argv[1]) : 160.0;
    int Qs = argc > 4 ? atoi(argv[4]) : 0;
    int i, nb_; double e0; int j0;
    Etar = argc > 2 ? atof(argv[2]) : 1.05;
    dminv = argc > 3 ? atof(argv[3]) : 1.0 / 1024.0;

    iv_init_rounding();
    PI = iv_pi_iv();
    init_cos();
    IV_PRINTF("pass5_all_q_lemma_b_cert (zero-libm)  window q in [%d, %.4f]  Etarget=%.4f  dmin=%.3e  NR=%d\n", Qs, Q0, Etar, dminv, NR);
    e0 = Ecell(0.0, 0.0, Etar, &j0);
    IV_PRINTF("sharpness q=0: max_j (j+1) - F(a_j,0) <= %.12f (j=%d)\n", e0, j0);

    Ewin = -1e300; ncell = 0; dsmall = 1e300;
    for (i = 0; i < 4096; i++) { binmax[i] = -1e300; binj[i] = -9; }
    nb_ = (int)iv_ceil(Q0);
    if (Qs < 0 || Qs >= nb_ || nb_ - Qs > 4096) { IV_PRINTF("bad window\n"); return 1; }
    binoff = Qs;
    for (i = Qs; i < nb_; i++) cell((double)i, (double)(i + 1));
    if (fail_flag) { IV_PRINTF("FAILURE flag %d\n", fail_flag); return 1; }
    IV_PRINTF("cells=%ld  smallest half-width=%.3e  (last tail m_t=%d, U=%.6f)\n", ncell, dsmall, last_mt, last_tail);
    IV_PRINTF("CERTIFIED E_row on [%d, %d]: sup_{%d<=q<=%d} sup_b (M(b,q) - F(b,q)) <= %.9f\n", Qs, nb_, Qs, nb_, iv_hi9(Ewin));
    return 0;
}
