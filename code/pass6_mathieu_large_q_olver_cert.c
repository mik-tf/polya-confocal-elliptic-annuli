/* pass6_mathieu_large_q_olver_cert.c  (v2.0 zero-libm directed-rounding upgrade)
 *
 * Certifies Lemma B for q >= 160 (uniform in q) by Prufer phase error control across
 * regimes A, B, R of the angular Mathieu equation, producing the 5-regime error table E_R
 * and global E_row <= 3.292826966.
 *
 * Arithmetic: zero-libm hardware IEEE-754 directed rounding via iv_zerolibm.h.
 * Build: gcc -std=c99 -O0|-O2 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -fno-builtin
 */
#include <stdio.h>
#include <stdlib.h>
#include "iv_zerolibm.h"

#define IV_PRINTF(...) do { iv_set_nearest(); printf(__VA_ARGS__); iv_set_upward(); } while (0)

static IV_INL double up1(double x) { return iv_bit_up1(x); }
static IV_INL iv pt(double a) { return iv_pt(a); }
static IV_INL iv add(iv a, iv b) { return iv_add(a, b); }
static IV_INL iv sub(iv a, iv b) { return iv_sub(a, b); }
static IV_INL iv mul(iv a, iv b) { return iv_mul(a, b); }
static IV_INL iv divp(iv a, iv b) { return iv_div(a, b); }
static IV_INL iv isqrt(iv a) { return iv_sqrt(a); }
static IV_INL iv iasinh(iv a) { return iv_asinh_pos(a); }
static IV_INL iv icbrt(iv a) { return iv_cbrt(a); }
static IV_INL double lo9(double x) { return iv_lo9(x); }
static IV_INL double hi9(double x) { return iv_hi9(x); }
static IV_INL double mind(double a, double b) { return a < b ? a : b; }

static iv PI, S160, FOURPI;
static long nfail = 0;

static double ihi(double r) {
    iv R = pt(r), sr = isqrt(R), f, r32;
    f = sub(add(isqrt(mul(R, add(R, pt(1.0)))), iasinh(sr)), mul(pt(2.0), sr));
    r32 = divp(mul(R, sr), pt(3.0));
    return mind(mind(f.hi, r32.hi), r);
}
/* uncertified fast heuristic for r (only feeds certified interval HBcell; zero libm) */
static double fast_exp2(double x) {
    int m; double f, p;
    if (x > 100.0) x = 100.0;
    if (x < -100.0) x = -100.0;
    m = (int)iv_floor(x);
    f = x - (double)m;
    p = 1.0 + f * (0.69314718 + f * (0.24022651 + f * (0.05550411 + f * 0.00961813)));
    return iv_ldexp_ru(p, m);
}
static double hB(double r, double Ya, double Yb, double bb, double ghi) {
    double lam = r * mind(bb, Yb / 12.649110640673518), g2 = 4.0 - bb - lam;
    double sr, i;
    if (g2 <= 0.0) return 1e300;
    sr = iv_sqrt_ru(r);
    /* tight fast upper approx to i(r) for choosing r only */
    if (r < 0.05) i = r * sr / 3.0;
    else if (r > 20.0) i = r;
    else i = iv_sqrt_ru(r * (1.0 + r)) - 2.0 * sr + iv_asinh_pos(pt(sr)).hi;
    return Yb * i / (2.0 * iv_sqrt_rd(g2)) + ghi * iv_sqrt_ru(1.0 + r) / (2.0 * Ya * r * sr);
}
static double pick_r(double Ya, double Yb, double bb, double ghi) {
    /* optimize in log2(r) on [-40, 40] with 28 golden-section steps (only chooses r) */
    double a = -40.0, b = 40.0, gr = 0.6180339887498949, x1, x2, f1, f2; int it;
    x1 = b - gr * (b - a); x2 = a + gr * (b - a);
    f1 = hB(fast_exp2(x1), Ya, Yb, bb, ghi); f2 = hB(fast_exp2(x2), Ya, Yb, bb, ghi);
    for (it = 0; it < 28; it++) {
        if (f1 < f2) { b = x2; x2 = x1; f2 = f1; x1 = b - gr * (b - a); f1 = hB(fast_exp2(x1), Ya, Yb, bb, ghi); }
        else { a = x1; x1 = x2; f1 = f2; x2 = a + gr * (b - a); f2 = hB(fast_exp2(x2), Ya, Yb, bb, ghi); }
    }
    return fast_exp2(0.5 * (a + b));
}
static double HBcell(double ba, double bb, double Ya, double Yb, double r) {
    iv R = pt(r), lam, g2, glo, ghi, t1, t2, r32;
    lam = mul(R, pt(mind(bb, divp(pt(Yb), S160).hi)));
    g2 = sub(sub(pt(4.0), pt(bb)), lam);
    if (g2.lo <= 0.0) { nfail++; return IV_INF_VAL; }
    glo = isqrt(g2); ghi = isqrt(sub(pt(4.0), pt(ba)));
    t1 = divp(mul(pt(Yb), pt(ihi(r))), mul(pt(2.0), pt(glo.lo)));
    r32 = mul(R, isqrt(R));
    t2 = divp(mul(pt(ghi.hi), isqrt(add(pt(1.0), R))), mul(mul(pt(2.0), pt(Ya)), pt(r32.lo)));
    return add(t1, t2).hi;
}
static double HBweber(double ba, double bb, double Ybot, double c) {
    iv C = pt(c), lam = divp(C, S160), g2 = sub(sub(pt(4.0), pt(bb)), lam), glo, ghi, t1, t2;
    if (g2.lo <= 0.0) { nfail++; return IV_INF_VAL; }
    glo = isqrt(g2); ghi = isqrt(sub(pt(4.0), pt(ba)));
    t1 = divp(C, mul(pt(2.0), pt(glo.lo)));
    t2 = divp(mul(pt(ghi.hi), isqrt(add(pt(1.0), divp(pt(Ybot), C)))), mul(pt(2.0), C));
    return add(t1, t2).hi;
}
static double HBairy(double ba, double bb, double Ytop, double d) {
    iv D = pt(d), q = divp(D, pt(Ytop)), r = icbrt(mul(q, q)), lam = mul(pt(bb), r), g2, glo, ghi, t1, t2;
    g2 = sub(sub(pt(4.0), pt(bb)), lam);
    if (g2.lo <= 0.0) { nfail++; return IV_INF_VAL; }
    glo = isqrt(g2); ghi = isqrt(sub(pt(4.0), pt(ba)));
    t1 = divp(D, mul(pt(6.0), pt(glo.lo)));
    t2 = divp(mul(pt(ghi.hi), isqrt(add(pt(1.0), r))), mul(pt(2.0), D));
    return add(t1, t2).hi;
}
static double Elib(double H) { return add(pt(2.0), mul(FOURPI, pt(H))).hi; }
static double Erot(double H) { return add(pt(1.0), mul(FOURPI, pt(H))).hi; }

int main(int argc, char **argv) {
    int NS = argc > 1 ? atoi(argv[1]) : 256, s, worst_s = -1;
    double RATIO = argc > 2 ? atof(argv[2]) : 1.001;
    const double Ybot = 1.0 / 1024.0, Ytop = 65536.0, EP5 = 1.049995410;
    iv HA; double EA, HBmax = 0, HBlib = 0, HBsep = 0, worstY = 0, HR, ER, HF, EF;
    double Elibr, Esep, Elarge, Eall; long ncells = 0;
    static const double mus[6] = { 0.01, 0.1, 0.5, 1.0, 2.0, 3.0 };
    static const double crow[6] = { 1.524443754, 1.548263696, 1.809840843, 2.118242365, 2.351081654, 2.388026982 };

    iv_init_rounding();
    PI = iv_pi_iv();
    S160 = isqrt(pt(160.0));
    FOURPI = divp(pt(4.0), PI);
    if (NS < 8 || NS % 8 != 0 || !(RATIO > 1.0)) { IV_PRINTF("bad arguments\n"); return 1; }
    IV_PRINTF("Pass 6 large-q Lemma B certifier (zero-libm): NS=%d beta slabs, Y cell ratio %.6f, Y tails at %.9g and %.9g\n",
              NS, RATIO, Ybot, Ytop);

    HA = divp(pt(2.0), isqrt(mul(pt(6.0), isqrt(pt(2.0)))));
    EA = Elib(HA.hi);
    IV_PRINTF("[A] alpha in (-2,0]  (Airy, analytic): H <= %.9f   E <= %.9f\n", hi9(HA.hi), hi9(EA));

    for (s = 0; s < NS; s++) {
        double ba = 2.0 * s / NS, bb = 2.0 * (s + 1) / NS, ghi = iv_sqrt_ru(4.0 - ba), glo0, c, d, Ya, Yb, r, H, Hs = 0, Hw, Hai;
        glo0 = iv_sqrt_rd(4.0 - bb - 2.0 / 12.649110640673518);
        c = iv_sqrt_ru(glo0 * ghi); d = iv_sqrt_ru(3.0 * iv_sqrt_ru(4.0 - bb) * ghi);
        Hw = HBweber(ba, bb, Ybot, c); if (Hw > Hs) { Hs = Hw; }
        Ya = Ybot;
        while (Ya < Ytop) {
            Yb = iv_mul_ru(Ya, RATIO);
            r = pick_r(Ya, Yb, bb, ghi);
            H = HBcell(ba, bb, Ya, Yb, r); ncells++;
            if (H > Hs) Hs = H;
            if (H > HBmax) { HBmax = H; worst_s = s; worstY = Ya; }
            Ya = Yb;
        }
        Hai = HBairy(ba, bb, Ya, d); if (Hai > Hs) Hs = Hai;
        if (Hw > HBmax) { HBmax = Hw; worst_s = s; worstY = 0; }
        if (Hai > HBmax) { HBmax = Hai; worst_s = s; worstY = Ya; }
        if (bb <= 0.25) { if (Hs > HBsep) HBsep = Hs; } else { if (Hs > HBlib) HBlib = Hs; }
        if (s < 2 || s == NS / 8 - 1 || s == NS / 8 || s == NS / 2 || s == NS - 1)
            IV_PRINTF("  slab beta in [%.6f,%.6f]: Weber tail H <= %.9f, Airy tail H <= %.9f, slab max H <= %.9f\n",
                      ba, bb, hi9(Hw), hi9(Hai), hi9(Hs));
    }
    IV_PRINTF("[B] alpha in [0,2): %ld Y cells over %d slabs, max H <= %.9f (slab %d, Y from %.6g; Y=0 means Weber tail)\n",
              ncells, NS, hi9(HBmax), worst_s, worstY);
    IV_PRINTF("    B part beta >= 1/4 (librating): H <= %.9f  E <= %.9f\n", hi9(HBlib), hi9(Elib(HBlib)));
    IV_PRINTF("    B part beta <= 1/4 (separatrix, librating side): H <= %.9f  E <= %.9f\n", hi9(HBsep), hi9(Elib(HBsep)));

    {
        iv K = pt(2.0), den = sub(pt(4.0), divp(K, S160)), h;
        if (den.lo <= 0.0) nfail++;
        h = add(divp(K, mul(pt(2.0), isqrt(den))), divp(pt(1.0), K));
        HR = h.hi; ER = Erot(HR);
        h = divp(divp(pt(2.0), mul(pt(3.0), isqrt(pt(3.0)))), mul(pt(0.25), S160));
        HF = h.hi; EF = Erot(HF);
    }
    IV_PRINTF("[R] alpha >= 2 (rotating, kappa = 2): H <= %.9f   E <= %.9f\n", hi9(HR), hi9(ER));
    IV_PRINTF("    alpha >= 9/4 (Liouville-Green, Z empty): H <= %.9f   E <= %.9f\n", hi9(HF), hi9(EF));

    Elibr = EA; if (Elib(HBlib) > Elibr) Elibr = Elib(HBlib);
    Esep = Elib(HBsep); if (ER > Esep) Esep = ER;
    Elarge = Elibr; if (Esep > Elarge) Elarge = Esep; if (ER > Elarge) Elarge = ER; if (EA > Elarge) Elarge = EA;
    if (Elib(HBmax) > Elarge) Elarge = Elib(HBmax);
    Eall = Elarge > EP5 ? Elarge : EP5;

    IV_PRINTF("\nCoverage of alpha = b/q (q >= 160), zero gaps:\n");
    IV_PRINTF("  (-inf,-2]          M = F = 0                              E <= 0\n");
    IV_PRINTF("  (-2, 0]            regime A (librating, Airy)             E <= %.9f\n", hi9(EA));
    IV_PRINTF("  [0, 7/4]           regime B slabs beta in [1/4, 2]        E <= %.9f\n", hi9(Elib(HBlib)));
    IV_PRINTF("  [7/4, 2)           regime B slabs beta in (0, 1/4]        E <= %.9f\n", hi9(Elib(HBsep)));
    IV_PRINTF("  [2, inf)           regime R kappa = 2                     E <= %.9f\n", hi9(ER));
    IV_PRINTF("  [9/4, inf)         regime R far (Z empty)                 E <= %.9f\n", hi9(EF));

    IV_PRINTF("\nfailures (lambda >= gamma in some cell or tail): %ld\n", nfail);
    if (nfail) { IV_PRINTF("NOT CERTIFIED\n"); return 2; }
    IV_PRINTF("CERTIFIED E_row for q >= 160: sup_{q>=160} sup_b (M(b,q) - F(b,q)) <= %.9f\n", hi9(Elarge));
    IV_PRINTF("CERTIFIED E_row for all q (Pass 5 window q <= 160 gives <= %.9f): sup_{q>=0} sup_b (M - F) <= %.9f\n",
              EP5, hi9(Eall));
    for (s = 0; s < 6; s++) {
        iv dd = divp(pt(crow[s]), pt(up1(hi9(Eall))));
        IV_PRINTF("  mu2=%-5.2f  c_row >= %.9f   CERTIFIED delta_0 (all q, all k) >= %.9f\n", mus[s], crow[s], lo9(dd.lo));
    }
    return 0;
}
