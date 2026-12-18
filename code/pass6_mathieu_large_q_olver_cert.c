/* pass6_mathieu_large_q_olver_cert.c : Pass 6, Lemma B for q >= 160 (uniform in q) by a
 * Prufer phase error control in the three regimes of the angular Mathieu equation, joined with the
 * Pass 5 window q <= 160 into an all-q bound on E_row, and the all-q delta_0 = c_row/E_row table.
 *
 * Angular operator  L_q = -d^2/deta^2 + 2q cos(2 eta) on 2pi-periodic functions (eigenvalues a_j(q)).
 *   M(b,q) = #{j : a_j(q) <= b},   F(b,q) = (1/pi) int_0^{2pi} sqrt(b - 2q cos 2eta)_+ deta.
 *   E_row(Q0) := sup_{0 <= q <= Q0} sup_b (M(b,q) - F(b,q)).
 * Notation: alpha = b/q, u = b - 2q cos 2eta = q v, v = alpha - 2 cos 2eta, beta = 2 - alpha,
 *   gamma = 2 + alpha, sigma = sqrt q >= sqrt 160, sin 2eta = sqrt((beta+v)(gamma-v))/2.
 * Error functional (proved in the note, section 1): for every lambda > 0 with lambda < gamma,
 *   H = sigma Jhat(lambda) + sigma^{-1} max_G fhat,   fhat = sin 2eta / v^{3/2},  G = {v >= lambda},
 *   Jhat(lambda) = (1/2) int_{v<lambda, v>=0} (sqrt lambda - sqrt v)/sqrt((beta+v)(gamma-v)) dv,
 *   librating  (-2 < alpha < 2):  M - F <= 2 + (4/pi) H   (Neumann cut at the barrier tops),
 *   rotating   (alpha >= 2):      M - F <= 1 + (4/pi) H   (rotation number, Haupt zero count),
 *   alpha <= -2: M = F = 0.
 * Regimes and their bounds of H (uniform in sigma >= sqrt 160):
 *   A  alpha in (-2, 0]  (Airy, analytic):  H <= 2/sqrt(6 sqrt 2).
 *   B  alpha in [0, 2)   (Airy to Weber, beta in (0,2]):  lambda = beta r, Y = sigma beta,
 *        H <= Y i(r)/(2 sqrt(gamma - lambda)) + sqrt(gamma) sqrt(1+r)/(2 Y r^{3/2}),
 *        i(r) = sqrt(r(1+r)) - 2 sqrt r + asinh sqrt r <= min(r, r^{3/2}/3),
 *        lambda <= r min(beta, Y/sqrt160).  Covered by NS beta slabs x (Weber tail Y <= Ybot,
 *        geometric Y cells, Airy tail Y >= Ytop); one r per cell, monotone in Y on the cell.
 *   R  alpha >= 2 (separatrix and Liouville-Green): lambda = kappa/sigma,
 *        H <= kappa/(2 sqrt(4 - kappa/sqrt160)) + 1/kappa;   for alpha - 2 >= 1/4 also
 *        H <= (2/(3 sqrt 3))/((alpha-2) sqrt 160)  (Z empty).
 * Arithmetic: round to nearest, each op widened outward by 1 ulp (sqrt IEEE exact),
 * libm log/exp/asinh/cbrt widened by 4 ulps (glibc < 4 ulp assumed).  The choice of r, c, d, kappa
 * is made in plain double; only the bounds are certified.
 * Build: cc -std=c99 -O0|-O2 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -lm
 * Usage: ./a.out [NS RATIO]   (defaults 256 slabs, Y cell ratio 1.001)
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
static iv iasinh(iv a) { iv r; r.lo = dn4(asinh(a.lo)); r.hi = up4(asinh(a.hi)); return r; } /* increasing */
static iv icbrt(iv a) { iv r; r.lo = dn4(cbrt(a.lo)); r.hi = up4(cbrt(a.hi)); return r; }     /* increasing */
static double mind(double a, double b) { return a < b ? a : b; }

static iv PI, S160, FOURPI; /* pi, sqrt 160, 4/pi */
static long nfail = 0;

/* upper bound of i(r) = int_0^r (sqrt r - sqrt t)/sqrt(1+t) dt for a double r > 0 */
static double ihi(double r) {
    iv R = pt(r), sr = isqrt(R), f, r32;
    f = sub(add(isqrt(mul(R, add(R, pt(1.0)))), iasinh(sr)), mul(pt(2.0), sr));
    r32 = divp(mul(R, sr), pt(3.0));
    return mind(mind(f.hi, r32.hi), r);
}
/* plain double objective of a B cell (for choosing r only) */
static double hB(double r, double Ya, double Yb, double bb, double ghi) {
    double lam = r * mind(bb, Yb / 12.649110640673518), g2 = 4.0 - bb - lam, sr = sqrt(r), i;
    if (g2 <= 0) return 1e300;
    i = sqrt(r * (1 + r)) - 2 * sr + asinh(sr);
    if (r < 1e-3) i = r * sr / 3;
    return Yb * i / (2 * sqrt(g2)) + ghi * sqrt(1 + r) / (2 * Ya * r * sr);
}
static double pick_r(double Ya, double Yb, double bb, double ghi) {
    double a = -30, b = 30, gr = 0.6180339887498949, x1, x2, f1, f2; int it;
    x1 = b - gr * (b - a); x2 = a + gr * (b - a);
    f1 = hB(exp(x1), Ya, Yb, bb, ghi); f2 = hB(exp(x2), Ya, Yb, bb, ghi);
    for (it = 0; it < 70; it++) {
        if (f1 < f2) { b = x2; x2 = x1; f2 = f1; x1 = b - gr * (b - a); f1 = hB(exp(x1), Ya, Yb, bb, ghi); }
        else { a = x1; x1 = x2; f1 = f2; x2 = a + gr * (b - a); f2 = hB(exp(x2), Ya, Yb, bb, ghi); }
    }
    return exp(0.5 * (a + b));
}
/* certified upper bound of H on the B cell beta in [ba,bb], Y in [Ya,Yb] with parameter r */
static double HBcell(double ba, double bb, double Ya, double Yb, double r) {
    iv R = pt(r), lam, g2, glo, ghi, t1, t2, r32;
    lam = mul(R, pt(mind(bb, divp(pt(Yb), S160).hi)));
    g2 = sub(sub(pt(4.0), pt(bb)), lam);
    if (g2.lo <= 0) { nfail++; return INFINITY; }
    glo = isqrt(g2); ghi = isqrt(sub(pt(4.0), pt(ba)));
    t1 = divp(mul(pt(Yb), pt(ihi(r))), mul(pt(2.0), pt(glo.lo)));
    r32 = mul(R, isqrt(R));
    t2 = divp(mul(pt(ghi.hi), isqrt(add(pt(1.0), R))), mul(mul(pt(2.0), pt(Ya)), pt(r32.lo)));
    return add(t1, t2).hi;
}
/* Weber tail Y in (0, Ybot]: r = c/Y, lambda <= c/sqrt160 */
static double HBweber(double ba, double bb, double Ybot, double c) {
    iv C = pt(c), lam = divp(C, S160), g2 = sub(sub(pt(4.0), pt(bb)), lam), glo, ghi, t1, t2;
    if (g2.lo <= 0) { nfail++; return INFINITY; }
    glo = isqrt(g2); ghi = isqrt(sub(pt(4.0), pt(ba)));
    t1 = divp(C, mul(pt(2.0), pt(glo.lo)));
    t2 = divp(mul(pt(ghi.hi), isqrt(add(pt(1.0), divp(pt(Ybot), C)))), mul(pt(2.0), C));
    return add(t1, t2).hi;
}
/* Airy tail Y in [Ytop, inf): r = (d/Y)^{2/3} <= (d/Ytop)^{2/3}, lambda <= bb (d/Ytop)^{2/3} */
static double HBairy(double ba, double bb, double Ytop, double d) {
    iv D = pt(d), q = divp(D, pt(Ytop)), r = icbrt(mul(q, q)), lam = mul(pt(bb), r), g2, glo, ghi, t1, t2;
    g2 = sub(sub(pt(4.0), pt(bb)), lam);
    if (g2.lo <= 0) { nfail++; return INFINITY; }
    glo = isqrt(g2); ghi = isqrt(sub(pt(4.0), pt(ba)));
    t1 = divp(D, mul(pt(6.0), pt(glo.lo)));
    t2 = divp(mul(pt(ghi.hi), isqrt(add(pt(1.0), r))), mul(pt(2.0), D));
    return add(t1, t2).hi;
}
static double Elib(double H) { return add(pt(2.0), mul(FOURPI, pt(H))).hi; }
static double Erot(double H) { return add(pt(1.0), mul(FOURPI, pt(H))).hi; }
static double lo9(double x) { return floor(dn1(x * 1e9)) / 1e9; }
static double hi9(double x) { return ceil(up1(x * 1e9)) / 1e9; }

/* ADVISORY: midpoint quadrature of i(r) and of Jhat */
static double i_quad(double r) {
    int n = 200000, k; double s = 0, h = r / n, t;
    for (k = 0; k < n; k++) { t = (k + 0.5) * h; s += (sqrt(r) - sqrt(t)) / sqrt(1 + t); }
    return s * h;
}
static double J_quad(double beta, double lam) { /* (1/2) int_{max(0,-beta)}^{lam} (sqrt lam - sqrt v)/sqrt((beta+v)(gamma-v)) dv */
    int n = 400000, k; double v0 = beta < 0 ? -beta : 0, s = 0, v, w, g = 4 - beta;
    if (lam <= v0) return 0;
    for (k = 0; k < n; k++) { /* v = v0 + w^2 style substitution removes the edge singularity */
        w = (k + 0.5) / n; v = v0 + (lam - v0) * w * w;
        s += (sqrt(lam) - sqrt(v)) / sqrt((beta + v) * (g - v)) * 2 * w * (lam - v0);
    }
    return 0.5 * s / n;
}

int main(int argc, char **argv) {
    int NS = argc > 1 ? atoi(argv[1]) : 256, s, worst_s = -1;
    double RATIO = argc > 2 ? atof(argv[2]) : 1.001;
    const double Ybot = 1.0 / 1024.0, Ytop = 65536.0, EP5 = 1.049995410;
    iv HA; double EA, HBmax = 0, HBlib = 0, HBsep = 0, worstY = 0, HR, ER, HF, EF;
    double Elibr, Esep, Elarge, Eall; long ncells = 0;
    static const double mus[6] = { 0.01, 0.1, 0.5, 1.0, 2.0, 3.0 };
    static const double crow[6] = { 1.524443754, 1.548263696, 1.809840843, 2.118242365, 2.351081654, 2.388026982 };

    PI.lo = 3.141592653589793; PI.hi = up1(3.141592653589793);
    S160 = isqrt(pt(160.0));
    FOURPI = divp(pt(4.0), PI);
    if (NS < 8 || NS % 8 != 0 || !(RATIO > 1.0)) { printf("bad arguments\n"); return 1; }
    printf("Pass 6 large-q Lemma B certifier: NS=%d beta slabs, Y cell ratio %.6f, Y tails at %.9g and %.9g\n",
           NS, RATIO, Ybot, Ytop);

    /* Regime A: alpha in (-2, 0] */
    HA = divp(pt(2.0), isqrt(mul(pt(6.0), isqrt(pt(2.0)))));
    EA = Elib(HA.hi);
    printf("[A] alpha in (-2,0]  (Airy, analytic): H <= %.9f   E <= %.9f\n", hi9(HA.hi), hi9(EA));

    /* Regime B: alpha in [0, 2), beta = 2 - alpha in (0, 2], NS slabs of width 2/NS */
    for (s = 0; s < NS; s++) {
        double ba = 2.0 * s / NS, bb = 2.0 * (s + 1) / NS, ghi = sqrt(4.0 - ba), glo0, c, d, Ya, Yb, r, H, Hs = 0, Hw, Hai;
        glo0 = sqrt(4.0 - bb - 2.0 / 12.649110640673518);
        c = sqrt(glo0 * ghi); d = sqrt(3.0 * sqrt(4.0 - bb) * ghi);
        Hw = HBweber(ba, bb, Ybot, c); if (Hw > Hs) { Hs = Hw; }
        Ya = Ybot;
        while (Ya < Ytop) {
            Yb = Ya * RATIO;
            r = pick_r(Ya, Yb, bb, ghi);
            H = HBcell(ba, bb, Ya, Yb, r); ncells++;
            if (H > Hs) Hs = H;
            if (H > HBmax) { HBmax = H; worst_s = s; worstY = Ya; }
            Ya = Yb;
        }
        Hai = HBairy(ba, bb, Ya, d); if (Hai > Hs) Hs = Hai; /* tail starts at the last cell end Ya >= Ytop */
        if (Hw > HBmax) { HBmax = Hw; worst_s = s; worstY = 0; }
        if (Hai > HBmax) { HBmax = Hai; worst_s = s; worstY = Ya; }
        if (bb <= 0.25) { if (Hs > HBsep) HBsep = Hs; } else { if (Hs > HBlib) HBlib = Hs; }
        if (s < 2 || s == NS / 8 - 1 || s == NS / 8 || s == NS / 2 || s == NS - 1)
            printf("  slab beta in [%.6f,%.6f]: Weber tail H <= %.9f, Airy tail H <= %.9f, slab max H <= %.9f\n",
                   ba, bb, hi9(Hw), hi9(Hai), hi9(Hs));
    }
    printf("[B] alpha in [0,2): %ld Y cells over %d slabs, max H <= %.9f (slab %d, Y from %.6g; Y=0 means Weber tail)\n",
           ncells, NS, hi9(HBmax), worst_s, worstY);
    printf("    B part beta >= 1/4 (librating): H <= %.9f  E <= %.9f\n", hi9(HBlib), hi9(Elib(HBlib)));
    printf("    B part beta <= 1/4 (separatrix, librating side): H <= %.9f  E <= %.9f\n", hi9(HBsep), hi9(Elib(HBsep)));

    /* Regime R: alpha >= 2, kappa = 2 */
    {
        iv K = pt(2.0), den = sub(pt(4.0), divp(K, S160)), h;
        if (den.lo <= 0) nfail++;
        h = add(divp(K, mul(pt(2.0), isqrt(den))), divp(pt(1.0), K));
        HR = h.hi; ER = Erot(HR);
        h = divp(divp(pt(2.0), mul(pt(3.0), isqrt(pt(3.0)))), mul(pt(0.25), S160));
        HF = h.hi; EF = Erot(HF);
    }
    printf("[R] alpha >= 2 (rotating, kappa = 2): H <= %.9f   E <= %.9f\n", hi9(HR), hi9(ER));
    printf("    alpha >= 9/4 (Liouville-Green, Z empty): H <= %.9f   E <= %.9f\n", hi9(HF), hi9(EF));

    Elibr = EA; if (Elib(HBlib) > Elibr) Elibr = Elib(HBlib);
    Esep = Elib(HBsep); if (ER > Esep) Esep = ER;
    Elarge = Elibr; if (Esep > Elarge) Elarge = Esep; if (ER > Elarge) Elarge = ER; if (EA > Elarge) Elarge = EA;
    if (Elib(HBmax) > Elarge) Elarge = Elib(HBmax);
    Eall = Elarge > EP5 ? Elarge : EP5;

    printf("\nCoverage of alpha = b/q (q >= 160), zero gaps:\n");
    printf("  (-inf,-2]          M = F = 0                              E <= 0\n");
    printf("  (-2, 0]            regime A (librating, Airy)             E <= %.9f\n", hi9(EA));
    printf("  [0, 7/4]           regime B slabs beta in [1/4, 2]        E <= %.9f\n", hi9(Elib(HBlib)));
    printf("  [7/4, 2)           regime B slabs beta in (0, 1/4]        E <= %.9f\n", hi9(Elib(HBsep)));
    printf("  [2, inf)           regime R kappa = 2                     E <= %.9f\n", hi9(ER));
    printf("  [9/4, inf)         regime R far (Z empty)                 E <= %.9f\n", hi9(EF));
    printf("Regime maxima: librating alpha in (-2, 7/4] E <= %.9f; separatrix |alpha-2| <= 1/4 E <= %.9f; rotating alpha >= 9/4 E <= %.9f\n",
           hi9(Elibr), hi9(Esep), hi9(EF < ER ? EF : ER));

    printf("\nADVISORY checks (quadrature vs closed form / majorants):\n");
    {
        static const double rs[4] = { 1e-2, 0.5, 3.0, 40.0 };
        int k;
        for (k = 0; k < 4; k++) {
            double r = rs[k], fo = sqrt(r * (1 + r)) - 2 * sqrt(r) + asinh(sqrt(r));
            printf("  i(%g): quad %.9e  closed %.9e  certified upper %.9e\n", r, i_quad(r), fo, ihi(r));
        }
        /* Jhat vs majorants: case A, case B, rotating */
        {
            double beta = 3.0, g = 1.0, th = 0.4, lam = th * g;
            printf("  case A beta=3 lambda=0.4: Jhat quad %.9e <= majorant %.9e\n", J_quad(beta, lam),
                   g * pow(th, 1.5) / (6 * sqrt(beta) * sqrt(1 - th)));
            beta = 0.1; lam = 0.3;
            printf("  case B beta=0.1 lambda=0.3: Jhat quad %.9e <= majorant %.9e\n", J_quad(beta, lam),
                   beta * (sqrt(3.0 * 4.0) - 2 * sqrt(3.0) + asinh(sqrt(3.0))) / (2 * sqrt(4 - beta - lam)));
            beta = -0.05; lam = 0.2;
            printf("  rotating eps=0.05 lambda=0.2: Jhat quad %.9e <= majorant %.9e\n", J_quad(beta, lam),
                   lam / (2 * sqrt(4 - lam)));
        }
    }

    printf("\nfailures (lambda >= gamma in some cell or tail): %ld\n", nfail);
    if (nfail) { printf("NOT CERTIFIED\n"); return 2; }
    printf("CERTIFIED E_row for q >= 160: sup_{q>=160} sup_b (M(b,q) - F(b,q)) <= %.9f\n", hi9(Elarge));
    printf("CERTIFIED E_row for all q (Pass 5 window q <= 160 gives <= %.9f): sup_{q>=0} sup_b (M - F) <= %.9f\n",
           EP5, hi9(Eall));
    printf("delta_0(mu2) = c_row(mu2)/E_row for all q (c_row lower ends from Pass 5 section 1.4):\n");
    for (s = 0; s < 6; s++) {
        iv dd = divp(pt(crow[s]), pt(up1(hi9(Eall))));
        printf("  mu2=%-5.2f  c_row >= %.9f   CERTIFIED delta_0 (all q, all k) >= %.9f\n", mus[s], crow[s], lo9(dd.lo));
    }
    return 0;
}
