/* pass5_all_q_lemma_b_cert.c : Pass 5, Lemma B (per-row Mathieu phase bound) on a q-window
 * [Qs, Q1] that is joined to the Pass 4 certified window [0, 64]; delta_0 = c_row/E_row and the windowed
 * thin-ring Polya theorem (Theorem W) on the joined window [0, Q1].
 * Pass 5 changes against pass4_lemma_b_thin_ring_cert.c: start point Qs (argument 4), cells only on
 * [Qs, Q1], joined bound E = max(E_pass4(0..64), E_pass5(Qs..Q1)) when Qs <= 64, the bin table is
 * written as an absolute q range, and the Theorem W window uses Q1.  The certification core
 * (count, Flow, Utail, Ecell, cell) is unchanged.
 * Chunked runs: arguments 5 and 6 (Eext, Qext) pass a bound Eext CERTIFIED by other runs of this
 * program on [Q1, Qext] (chunks with integer end points, so the cells tile [Qs, Qext]); the joined
 * statement then covers [0, Qext] with E = max(E_pass4 + 1e-9, E_this_run, Eext + 1e-9) (the 1e-9 pad
 * covers the round to nearest 9-decimal printouts of the other runs).
 *
 * Angular operator  L_q = -d^2/deta^2 + 2q cos(2 eta) on 2pi-periodic functions (eigenvalues a_j(q)).
 *   M(b,q) = #{j : a_j(q) <= b},   F(b,q) = (1/pi) int_0^{2pi} sqrt(b - 2q cos 2eta)_+ deta.
 *   E_row(Q0) := sup_{0 <= q <= Q0} sup_b (M(b,q) - F(b,q)) = sup_q max_j ((j+1) - F(a_(j)(q), q)).
 * Method.
 *   (1) Four Mathieu families (ce even, ce odd, se odd, se even) as Jacobi matrices in the normalized
 *       cos/sin basis; interval LDL^T Sturm count of A - x with a Haynsworth (Schur) pad for the
 *       truncated tail: last pivot minus s, s in [0, q^2/(d_N - x - 2q)]  (needs d_N - x - 2q > 0).
 *       Certified lower bound l_i of the i-th family eigenvalue: largest x found with count(x) <= i.
 *       Each family is resolved up to basis index m+3 (truncation index >= m+6), then padded with
 *       copies of its last certified value; merged order statistics of these lists bound the merged
 *       a_(j) from below for every j <= 2m (padding never enters those positions).
 *   (2) Cells [q0-d, q0+d] (dyadic): a_(j)(q) >= a_(j)(q0) - 2d (Weyl), F(b,q) >= F(b-2d,q0), so
 *       (j+1) - F(a_(j)(q),q) <= (j+1) - F(l_j - 4d, q0).  F lower bound: monotone lower Riemann sum
 *       (exact factor 2/NR) or the Taylor bound Flo2 when b > 2q.
 *   (3) Tail lemma (proved in the note): for m >= 1, 4m+8 > 2q, 2m+3 >= 2q, X_m > 2q:
 *       a_(2m+1)(q) >= X_m = (m+1)^2 - q^2/(4m+8-2q), and for every j >= 2m_t+1
 *       (j+1) - F(a_(j)) <= U(m_t,q) = 1 + 2eps/((m+1)+sqrt X) + q^2/(2X^1.5) + (15/32)q^4/(X-2q)^3.5,
 *       U decreasing in m, increasing in q.
 *   (4) delta_0(mu2) = c_row(mu2)/E_row with c_row from the Pass 3 constant c0, and Theorem W:
 *       h (W - N) >= R (c_row(mu2) - E_row h) - 2 c0^2 - (pi^2/2) h tanh(mu2) R^2,  R = k h cosh(mu2)/pi,
 *       valid for q = k^2/4 <= Q0; N = 0 when R < 1.
 * Arithmetic: round to nearest, each op widened outward by 1 ulp (sqrt IEEE exact),
 * libm sinh/cosh/sin/cos/tanh widened by 4 ulps (glibc < 4 ulp assumed).
 * Build: cc -std=c99 -O0|-O2 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -lm
 * Usage: ./a.out Q1 Etarget dmin Qs [Eext Qext]   (defaults 128 1.05 1/1024 64, no Eext)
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
static iv mul(iv a, iv b) {
    double p[4]; int i; iv r;
    p[0] = a.lo * b.lo; p[1] = a.lo * b.hi; p[2] = a.hi * b.lo; p[3] = a.hi * b.hi;
    r.lo = p[0]; r.hi = p[0];
    for (i = 1; i < 4; i++) { if (p[i] < r.lo) r.lo = p[i]; if (p[i] > r.hi) r.hi = p[i]; }
    r.lo = dn1(r.lo); r.hi = up1(r.hi); return r;
}
static iv divp(iv a, iv b) { iv inv; inv.lo = dn1(1.0 / b.hi); inv.hi = up1(1.0 / b.lo); return mul(a, inv); }
static iv isqrt(iv a) { iv r; r.lo = a.lo <= 0 ? 0.0 : dn1(sqrt(a.lo)); r.hi = up1(sqrt(a.hi)); return r; }

static iv PI;
static int fail_flag = 0;

/* ---------- Mathieu families ---------- */
static double nb(int f, int i) { return f == 0 ? 2.0 * i : (f == 3 ? 2.0 * i + 2.0 : 2.0 * i + 1.0); }

/* certified number of eigenvalues < x of family f (infinite operator), truncation N >= 2;
   -1 if a pivot straddles 0, -2 if the pad condition fails */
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
            if (den.lo <= 0) return -2;
            s.lo = 0.0; s.hi = divp(q2, den).hi; t = sub(t, s);
        }
        if (t.lo <= 0 && t.hi >= 0) return -1;
        if (t.hi < 0) neg++;
        p = t;
    }
    return neg;
}

/* ---------- phase function lower bounds ---------- */
#define NR 8192
static double cu[NR]; /* upper bounds of cos(2 t_i), t_i = i (pi/2)/NR */
static void init_cos(void) {
    iv h = divp(mul(PI, pt(0.5)), pt((double)NR)); int i;
    for (i = 0; i < NR; i++) {
        double t = mul(h, pt((double)i)).lo, c;
        if (t < 0) t = 0;
        c = up4(cos(2.0 * t)); if (c > 1.0) c = 1.0;
        cu[i] = c;
    }
}
/* Taylor lower bound, b > 2q >= 0 ; also returns remainder upper bound */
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
        if (a.lo <= 0) continue;            /* integrand >= 0: dropping it keeps a lower bound */
        s = add(s, pt(isqrt(a).lo));
    }
    return mul(s, divp(pt(2.0), pt((double)NR))).lo;
}
static double Flow(double b, double q) {
    double rem, f2;
    if (b <= -2.0 * q) return 0.0;
    if (b > 2.0 * q && dn1(b - 2.0 * q) > 0) {
        f2 = flo2(b, q, &rem);
        if (rem < 1e-6) return f2;
        { double fr = riem(b, q); return fr > f2 ? fr : f2; }
    }
    return riem(b, q);
}

/* ---------- tail bound U(m,q) (upper), conditions checked; returns 1e300 if not applicable ---------- */
static double Utail(int m, double q) {
    iv Q = pt(q), q2 = mul(Q, Q), m1 = pt(m + 1.0), den = sub(pt(4.0 * m + 8.0), mul(pt(2.0), Q)), eps, X, sX, Xm2q, u;
    if (den.lo <= 0) return 1e300;
    if (2.0 * m + 3.0 < 2.0 * q) return 1e300;
    eps = divp(q2, den); eps.lo = 0.0 > eps.lo ? 0.0 : eps.lo;
    X = sub(mul(m1, m1), pt(eps.hi)); X.hi = X.lo; /* use the lower bound of X everywhere */
    Xm2q = sub(X, mul(pt(2.0), Q));
    if (Xm2q.lo <= 0) return 1e300;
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
/* certified upper bound on (j+1) - F(a_(j)(q), q) over all j, all q in [q0-d, q0+d] */
static double Ecell(double q0, double d, double Etarget, int *jarg) {
    double qhi = q0 + d, best = -1e300; int m, f, j, nL = 0;
    for (m = 1; m < 4000; m++) if (Utail(m, qhi) <= Etarget) break;
    if (m >= 4000) { fail_flag = 1; return 1e300; }
    last_mt = m; last_tail = Utail(m, qhi);
    best = last_tail; *jarg = -1;
    for (f = 0; f < 4; f++) {
        int N = 2, i, ni = 0; double lo, xmax, lprev;
        while (nb(f, N) < m + 6) N++;
        xmax = nb(f, N) * nb(f, N) - 2.0 * q0 - 1.0;
        lo = -2.0 * q0 - 1.0;
        if (count(f, N, q0, lo) != 0) { fail_flag = 2; return 1e300; }
        lprev = lo;
        for (i = 0; nb(f, i) <= m + 3; i++) {
            double a = lprev, b = xmax; int it;
            for (it = 0; it < 200 && b - a > 1e-10 * (1.0 + fabs(a)); it++) {
                double mid = 0.5 * (a + b); int c = count(f, N, q0, mid);
                if (c >= 0 && c <= i) a = mid; else b = mid;
            }
            if (nL >= MAXL) { fail_flag = 3; return 1e300; }
            Lbuf[nL++] = a; lprev = a; ni++;
        }
        for (i = 0; i < 2 * m + 2; i++) { if (nL >= MAXL) { fail_flag = 3; return 1e300; } Lbuf[nL++] = lprev; }
    }
    qsort(Lbuf, nL, sizeof(double), cmpd);
    for (j = 0; j <= 2 * m; j++) {
        double b = dn1(Lbuf[j] - 4.0 * d), v = up1((j + 1.0) - Flow(b, q0));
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
    bn = (int)floor(qa) - binoff;
    if (bn >= 0 && bn < 4096 && e > binmax[bn]) { binmax[bn] = e; binj[bn] = ja; }
}

/* I(mu) = 4 int_0^{pi/2} sqrt(sinh^2 mu + sin^2 eta), Riemann lower/upper (Pass 3 routine) */
static iv Ig(double mu, int M) {
    iv sh, s2, lo = pt(0.0), hi = pt(0.0), h, half, r; int i;
    sh.lo = dn4(sinh(mu)); sh.hi = up4(sinh(mu)); if (mu == 0.0) { sh.lo = 0; sh.hi = 0; }
    s2 = mul(sh, sh);
    half = mul(PI, pt(0.5));
    h = divp(half, pt((double)M));
    for (i = 0; i < M; i++) {
        iv t0 = mul(h, pt((double)i)), t1 = mul(h, pt((double)(i + 1)));
        double sl = dn4(sin(t0.lo)), su = up4(sin(t1.hi));
        iv sinl, sinu, gl, gu;
        if (sl < 0) sl = 0;
        if (su > 1) su = 1;
        sinl = pt(sl); sinu = pt(su);
        gl = isqrt(add(s2, mul(sinl, sinl)));
        gu = isqrt(add(s2, mul(sinu, sinu)));
        lo = add(lo, pt(gl.lo)); hi = add(hi, pt(gu.hi));
    }
    r.lo = mul(mul(lo, h), pt(4.0)).lo; r.hi = mul(mul(hi, h), pt(4.0)).hi;
    return r;
}

int main(int argc, char **argv) {
    double Q0 = argc > 1 ? atof(argv[1]) : 128.0;
    int Qs = argc > 4 ? atoi(argv[4]) : 64;
    double Eext = argc > 6 ? atof(argv[5]) : 0.0; int Qext = argc > 6 ? atoi(argv[6]) : 0;
    const double EP4 = 1.049995408; /* Pass 4 CERTIFIED E_row on [0, 64] (pass4_lemma_b_thin_ring_cert 64 1.05) */
    const double C0LO = 0.381007808258, C0HI = 0.381007808344;
    double mus[6] = {0.01, 0.1, 0.5, 1.0, 2.0, 3.0};
    double shp[6][2] = {{1.8, 2.0}, {1.7, 2.0}, {2.8, 3.0}, {2.6, 3.0}, {0.9, 1.0}, {0.5, 1.5}};
    iv E, c0, twoc0sq, kwin; int i, nb_; double e0; int j0;
    Etar = argc > 2 ? atof(argv[2]) : 1.05;
    dminv = argc > 3 ? atof(argv[3]) : 1.0 / 1024.0;
    PI.lo = 3.141592653589793; PI.hi = up1(3.141592653589793);
    init_cos();
    c0.lo = C0LO; c0.hi = C0HI;
    twoc0sq = mul(pt(2.0), mul(c0, c0));

    printf("pass5_all_q_lemma_b_cert  window q in [%d, %.4f]  Etarget=%.4f  dmin=%.3e  NR=%d\n", Qs, Q0, Etar, dminv, NR);
    e0 = Ecell(0.0, 0.0, Etar, &j0);
    printf("sharpness q=0: max_j (j+1) - F(a_j,0) <= %.12f (j=%d); exact value is 1 (j=0, b=0), so E_row >= 1 is necessary\n", e0, j0);

    Ewin = -1e300; ncell = 0; dsmall = 1e300;
    for (i = 0; i < 4096; i++) { binmax[i] = -1e300; binj[i] = -9; }
    nb_ = (int)ceil(Q0);
    if (Qs < 0 || Qs >= nb_ || nb_ - Qs > 4096) { printf("bad window\n"); return 1; }
    binoff = Qs;
    for (i = Qs; i < nb_; i++) cell((double)i, (double)(i + 1));
    if (fail_flag) { printf("FAILURE flag %d\n", fail_flag); return 1; }
    printf("cells=%ld  smallest half-width=%.3e  (last tail m_t=%d, U=%.6f)\n", ncell, dsmall, last_mt, last_tail);
    printf("  q-bin      max cell bound   argmax j (-1 = tail)\n");
    for (i = Qs; i < nb_; i++) printf("  [%3d,%3d]  %.9f      %d\n", i, i + 1, binmax[i - Qs], binj[i - Qs]);
    printf("CERTIFIED E_row on the Pass 5 window: sup_{%d<=q<=%d} sup_b (M(b,q) - F(b,q)) <= %.9f\n", Qs, nb_, Ewin);
    if (Qs > 64) { printf("window does not join Pass 4 [0,64]; no joined statement\n"); return 0; }
    /* EP4 and Eext are 9-decimal printouts rounded to nearest, so each may sit up to 5e-10 below the
       bound its run certified: both are padded by 1e-9 (rounded up) before the join.  The joined bound
       is printed padded the same way, so the printed number is >= E.hi. */
    E.lo = 1.0; E.hi = up1(EP4 + 1e-9);
    if (Ewin > E.hi) E.hi = Ewin;
    if (Qext > nb_) {
        printf("joined with chunk bound Eext=%.9f CERTIFIED on [%d,%d] by separate runs\n", Eext, nb_, Qext);
        if (up1(Eext + 1e-9) > E.hi) E.hi = up1(Eext + 1e-9);
        nb_ = Qext;
    }
    printf("CERTIFIED E_row (joined with Pass 4 [0,64] <= %.9f, printed bounds padded by 1e-9): sup_{0<=q<=%d} sup_b (M(b,q) - F(b,q)) <= %.9f   (and >= 1 at q = 0)\n", EP4, nb_, up1(E.hi + 1e-9));

    printf("delta_0(mu2) = c_row(mu2)/E_row  (c_row = c0 I(mu2)/cosh mu2, c0 >= %.12f)\n", C0LO);
    for (i = 0; i < 6; i++) {
        iv I = Ig(mus[i], 200000), ch, crow, d0;
        ch.lo = dn4(cosh(mus[i])); ch.hi = up4(cosh(mus[i]));
        crow = divp(mul(pt(C0LO), I), ch);
        d0 = divp(pt(crow.lo), pt(E.hi));
        printf("  mu2=%-5.2f  c_row >= %.9f   CERTIFIED delta_0 >= %.9f\n", mus[i], crow.lo, d0.lo);
    }

    kwin = mul(pt(2.0), isqrt(pt((double)nb_)));
    printf("Theorem W window: q = k^2/4 <= %d, i.e. k <= %.6f\n", nb_, kwin.lo);
    printf("  shape (mu1,mu2)  h       R(kwin)   RHS(R=1)     RHS(R=Rmax)   verdict\n");
    for (i = 0; i < 6; i++) {
        double mu1 = shp[i][0], mu2 = shp[i][1];
        iv h = sub(pt(mu2), pt(mu1)), ch, th, I, crow, a, bq, Rm, r1, r2;
        ch.lo = dn4(cosh(mu2)); ch.hi = up4(cosh(mu2));
        th.lo = dn4(tanh(mu2)); th.hi = up4(tanh(mu2));
        I = Ig(mu2, 200000);
        crow = divp(mul(pt(C0LO), I), ch);
        a = sub(pt(crow.lo), mul(pt(E.hi), h));                       /* c_row - E h (lower) */
        bq = mul(mul(mul(mul(PI, PI), pt(0.5)), h), th);              /* (pi^2/2) h tanh */
        Rm = divp(mul(mul(pt(kwin.lo), h), ch), PI);                  /* R at k = kwin */
        r1 = sub(sub(a, twoc0sq), bq);                                /* RHS at R = 1 */
        r2 = sub(sub(mul(Rm, a), twoc0sq), mul(bq, mul(Rm, Rm)));     /* RHS at R = Rmax */
        {
            /* Concavity: RHS(R) = R a - 2c0^2 - bq R^2 is concave, so RHS(1) >= 0 and RHS(Rc) >= 0
               give RHS >= 0 on [1, Rc].  Rc = candidate root (floating point), then checked in
               interval arithmetic; certified k range is k <= kc = pi Rc / (h cosh mu2) (lower). */
            double Rc = 0.0, kc = 0.0;
            iv rc;
            const char *v;
            if (Rm.hi < 1.0) v = "VACUOUS (R<1 on window: N=0, Polya trivially)";
            else if (r1.lo >= 0 && r2.lo >= 0) { v = "CERTIFIED N<=W for all k<=kwin"; kc = kwin.lo; }
            else if (r1.lo >= 0 && a.lo > 0) {
                double disc = a.lo * a.lo - 4.0 * bq.hi * twoc0sq.hi;
                Rc = disc > 0 ? 0.999 * (a.lo + sqrt(disc)) / (2.0 * bq.hi) : 1.0;
                if (Rc > Rm.lo) Rc = Rm.lo;
                rc = sub(sub(mul(pt(Rc), a), twoc0sq), mul(bq, mul(pt(Rc), pt(Rc))));
                if (Rc >= 1.0 && rc.lo >= 0) {
                    iv kk = divp(mul(pt(Rc), PI), mul(h, ch));
                    kc = kk.lo; v = "CERTIFIED N<=W for k<=k_cert (sub-window)";
                } else v = "not closed by Theorem W";
            } else v = "not closed by Theorem W";
            printf("  (%.2f,%.2f)      %.3f   %.6f  %+.6f    %+.6f     k_cert=%.6f  %s\n", mu1, mu2, h.hi, Rm.hi,
                   r1.lo, Rm.hi < 1.0 ? 0.0 : r2.lo, kc, v);
        }
    }
    return 0;
}
