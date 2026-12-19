/* pass14_box_langer_tail_cert.c  (v2.0 zero-libm directed-rounding upgrade)
 *
 * Continuous 2D box large-frequency Langer tail certificate (Theorem 4).
 * Input: boxes mu1 in [m1lo, m1hi], h = mu2 - mu1 in [hlo, hhi]
 * (command line: quadruples m1lo m1hi hlo hhi).
 *
 * A CERTIFIED line certifies that for EVERY (mu1, mu2) with mu1 in [m1lo, m1hi]
 * and mu2 - mu1 in [hlo, hhi],
 *     W_{mu1, mu2}(k) - N_{mu1, mu2}(k) >= c' k - R1 k^(1/3) - R0 > 0
 * for every k >= K*.
 *
 * Arithmetic: zero-libm hardware IEEE-754 directed rounding via iv_zerolibm.h
 * (FE_UPWARD MXCSR + negation trick, hardware sqrtsd, certified Taylor/monotonicity
 * enclosures for exp, log, sinh, cosh, sin, cbrt).  ZERO libm.so.6 linkage.
 * Decimal CLI box endpoints are widened 1 ulp outward so non-dyadic decimal boxes
 * are strictly contained inside the certified interval box.
 *
 * Build (MT-401, zero-libm, FMA=0):
 *   gcc -std=c99 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -fno-builtin
 *       -Wall -Wno-unused-function -O0|-O2 pass14_box_langer_tail_cert.c -o tail_cert
 */
#include <stdio.h>
#include <stdlib.h>
#include "iv_zerolibm.h"

#define IV_PRINTF(...) do { iv_set_nearest(); printf(__VA_ARGS__); iv_set_upward(); } while (0)

static IV_INL double dn1(double x) { return iv_bit_dn1(x); }
static IV_INL double up1(double x) { return iv_bit_up1(x); }
static IV_INL iv pt(double a) { return iv_pt(a); }
static IV_INL iv mk(double a, double b) { return iv_mk(a, b); }
static IV_INL iv add(iv a, iv b) { return iv_add(a, b); }
static IV_INL iv sub(iv a, iv b) { return iv_sub(a, b); }
static IV_INL iv mul(iv a, iv b) { return iv_mul(a, b); }
static IV_INL iv divp(iv a, iv b) { return iv_div(a, b); }
static IV_INL iv isinh(iv a) { return iv_sinh(a); }
static IV_INL iv icosh_pos(iv a) { return iv_cosh_pos(a); }
static IV_INL iv ilog(iv a) { return iv_log(a); }
static IV_INL iv iexp(iv a) { return iv_exp(a); }
static IV_INL iv isqrt(iv a) { return iv_sqrt(a); }
static IV_INL iv isq(iv a) { return iv_sqr(a); }
static IV_INL double lo9(double x) { return iv_lo9(x); }
static IV_INL double hi9(double x) { return iv_hi9(x); }

static long nfail = 0;
static int LBAD = 0;
static iv PI;
static const double TAU_TP = 0.255761394;      /* Pass 7 zero-libm CERTIFIED Airy turning constant */
/* Pass 6 zero-libm CERTIFIED angular regime table (q >= 160; Pass 5 gives 1.049995410 <= every entry for q <= 160). */
#define NR 5
static const double A_BR[NR] = { -2.0, 0.0, 1.75, 2.0, 2.25 };
static const double E_R[NR]  = { 2.874192327, 3.292826966, 3.287270635, 2.286207596, 1.154973783 };

/* ---- I(mu): increasing integrand on [0, pi/2], Riemann sums ---- */
#define NQ 16384
static double SL2[NQ], SU2[NQ], WLO, WHI;
static void quad_init(void)
{
  int j;
  for (j = 0; j < NQ; j++) {
    double el = iv_div_rd(iv_mul_rd((double)j, PI.lo), 2.0 * NQ);
    double eh = iv_div_ru(iv_mul_ru((double)(j + 1), PI.hi), 2.0 * NQ);
    iv sl_iv, cl_iv, su_iv, cu_iv;
    double sl, su;
    if (el <= 0.0) sl = 0.0;
    else { iv_sincos_pt_q1(el, &sl_iv, &cl_iv); sl = sl_iv.lo; }
    if (sl < 0.0) sl = 0.0;
    if (eh >= 1.5707963267948965) su = 1.0;
    else { iv_sincos_pt_q1(eh, &su_iv, &cu_iv); su = su_iv.hi; if (su > 1.0) su = 1.0; }
    SL2[j] = iv_mul_rd(sl, sl); SU2[j] = iv_mul_ru(su, su);
  }
  WLO = iv_div_rd(iv_mul_rd(4.0, PI.lo), 2.0 * NQ);
  WHI = iv_div_ru(iv_mul_ru(4.0, PI.hi), 2.0 * NQ);
}
static double I_lo(double mu)
{
  double s = mu <= 0.0 ? 0.0 : isinh(pt(mu)).lo, s2, sum = 0.0; int j;
  if (s < 0.0) s = 0.0;
  s2 = iv_mul_rd(s, s);
  for (j = 0; j < NQ; j++) sum = iv_add_rd(sum, iv_sqrt_rd(iv_add_rd(s2, SL2[j])));
  return iv_mul_rd(sum, WLO);
}
static double I_hi(double mu)
{
  double s = isinh(pt(mu)).hi, s2 = iv_mul_ru(s, s), sum = 0.0; int j;
  for (j = 0; j < NQ; j++) sum = iv_add_ru(sum, iv_sqrt_ru(iv_add_ru(s2, SU2[j])));
  return iv_mul_ru(sum, WHI);
}
static double Aa_lo(double al)
{
  double sum = 0.0, t; int j;
  for (j = 0; j < NQ; j++) {
    t = iv_add_rd(iv_sub_rd(al, 2.0), iv_mul_rd(4.0, SL2[j]));
    if (t > 0.0) sum = iv_add_rd(sum, iv_sqrt_rd(t));
  }
  return iv_div_rd(sum, (double)NQ);
}
static double Aa_hi(double al)
{
  double sum = 0.0, t; int j;
  for (j = 0; j < NQ; j++) {
    t = iv_add_ru(iv_sub_ru(al, 2.0), iv_mul_ru(4.0, SU2[j]));
    if (t > 0.0) sum = iv_add_ru(sum, iv_sqrt_ru(t));
  }
  return iv_div_ru(sum, (double)NQ);
}
#define NP 20000
static iv P_enc(double mu1, double mu2, double al)
{
  double sl = 0.0, sh = 0.0; int i;
  iv h = sub(pt(mu2), pt(mu1)), w = divp(h, pt((double)NP));
  for (i = 0; i < NP; i++) {
    iv ma = add(pt(mu1), mul(pt((double)i), w)), mb = add(pt(mu1), mul(pt((double)(i + 1)), w));
    iv ca = sub(mul(pt(2.0), icosh_pos(mul(pt(2.0), ma))), pt(al));
    iv cb = sub(mul(pt(2.0), icosh_pos(mul(pt(2.0), mb))), pt(al));
    if (ca.lo > 0.0) sl = iv_add_rd(sl, iv_sqrt_rd(ca.lo));
    if (cb.hi > 0.0) sh = iv_add_ru(sh, iv_sqrt_ru(cb.hi));
  }
  {
    iv r = mk(sl, sh);
    r = mul(r, w);
    return divp(r, mul(pt(2.0), PI));
  }
}

static double M1L, M1H, M2L, M2H;
static iv P_box(double al)
{
  return mk(P_enc(M1H, M2L, al).lo, P_enc(M1L, M2H, al).hi);
}
static int NLOW;

#define NA 4000
static double AL[NA + 1], AAL[NA + 1], AAH[NA + 1], TOL[NA + 1], TOH[NA + 1];
static iv I1, I2, C1, C2, LL, HH, DS;

static void tauO(double al, double *lo, double *hi)
{
  iv num = sub(C2, pt(al)), den = sub(C1, pt(al)), r;
  if (!(den.lo > 0.0)) { *lo = 0.0; *hi = IV_INF_VAL; return; }
  if (!(num.hi > 0.0)) { *lo = 0.0; *hi = 0.0; return; }
  if (!(num.lo > 0.0)) num.lo = 1e-300;
  r = divp(ilog(divp(num, den)), mul(pt(4.0), PI));
  *lo = r.lo < 0.0 ? 0.0 : r.lo; *hi = r.hi;
}
static void setup(double m1lo, double m1hi, double hlo, double hhi)
{
  int i; iv step, M1 = mk(m1lo, m1hi), M2;
  M2 = add(M1, mk(hlo, hhi));
  M1L = m1lo; M1H = m1hi; M2L = M2.lo; M2H = M2.hi;
  I1 = mk(I_lo(m1lo), I_hi(m1hi)); I2 = mk(I_lo(M2.lo), I_hi(M2.hi));
  C1 = mul(pt(2.0), icosh_pos(mul(pt(2.0), M1)));
  C2 = mul(pt(2.0), icosh_pos(mul(pt(2.0), M2)));
  DS = sub(isinh(M2), isinh(M1));
  HH = mk(hlo, hhi);
  step = divp(sub(pt(C2.hi), pt(-2.0)), pt((double)NA));
  AL[0] = -2.0;
  for (i = 1; i < NA; i++) {
    double a = add(pt(-2.0), mul(pt((double)i), step)).lo;
    if (a <= AL[i - 1]) a = up1(AL[i - 1]);
    AL[i] = a;
  }
  AL[NA] = C2.hi;
  for (i = 0; i <= NA; i++) {
    AAL[i] = Aa_lo(AL[i]); AAH[i] = Aa_hi(AL[i]);
    tauO(AL[i], &TOL[i], &TOH[i]);
  }
  AAL[0] = 0.0; AAH[0] = 0.0;
  NLOW = NA - 1;
  while (NLOW > 1 && !(AL[NLOW] < C2.lo)) NLOW--;
  {
    iv acc = pt(0.0); double eprev = 0.0;
    for (i = 0; i < NR; i++) {
      iv d = sub(pt(E_R[i]), pt(eprev)), p = P_box(A_BR[i]);
      acc = add(acc, mul(p, d));
      if (i == 0) {
        iv ex = divp(DS, PI);
        IV_PRINTF("Q1 P(-2) in [%.9f, %.9f]  Delta/pi in [%.9f, %.9f]\n", lo9(p.lo), hi9(p.hi), lo9(ex.lo), hi9(ex.hi));
        if (p.hi < ex.lo || ex.hi < p.lo) nfail++;
      } else
        IV_PRINTF("Q1 P(%g) in [%.9f, %.9f]\n", A_BR[i], lo9(p.lo), hi9(p.hi));
      eprev = E_R[i];
    }
    LL = acc;
  }
}
static iv tau_int(double tT)
{
  double up, lo, t, tprev, sp; int i;
  tprev = TOH[1] < tT ? TOH[1] : tT;
  up = 0.0;
  for (i = 1; i < NA; i++) {
    t = TOH[i + 1] < tT ? TOH[i + 1] : tT;
    if (t < tprev) t = tprev;
    up = iv_add_rd(up, iv_mul_rd(AAL[i], iv_sub_rd(t, tprev)));
    tprev = t;
  }
  up = iv_sub_ru(iv_mul_ru(tprev, AAH[NA]), up);
  sp = TOL[0] < tT ? TOL[0] : tT;
  lo = 0.0;
  for (i = 1; i < NLOW; i++) {
    t = TOL[i] < tT ? TOL[i] : tT;
    if (t < sp) t = sp;
    lo = iv_add_ru(lo, iv_mul_ru(AAH[i], iv_sub_ru(t, sp)));
    sp = t;
  }
  lo = iv_sub_rd(iv_mul_rd(sp, AAL[NLOW]), lo);
  if (lo < 0.0) lo = 0.0;
  return mk(lo, up);
}
static iv c_avg(double tT)
{
  iv t = tau_int(tT);
  return sub(sub(divp(I2, mul(pt(2.0), PI)), t), LL);
}

/* ================= PART L: sharp radial turning constant ================= */
#define NT 40
#define NU 64
#define NCELL 128
static iv WU[4][NU];
static iv TWO3, M13, THIRD, FOUR9;
static void langer_init(void)
{
  int i, j, e;
  TWO3 = divp(pt(2.0), pt(3.0));
  M13 = divp(pt(-1.0), pt(3.0));
  THIRD = divp(pt(1.0), pt(3.0));
  FOUR9 = divp(pt(4.0), pt(9.0));
  for (j = 0; j < 4; j++)
    for (i = 0; i < NU; i++) {
      iv pa = pt(1.0), pb = pt(1.0);
      for (e = 0; e < 3 + 2 * j; e++) { pa = mul(pa, pt((double)i / NU)); pb = mul(pb, pt((double)(i + 1) / NU)); }
      WU[j][i] = divp(sub(pb, pa), pt((double)(3 + 2 * j)));
      if (WU[j][i].lo < 0.0) WU[j][i].lo = 0.0;
    }
}
static iv horner(const iv *d, iv s, double tail)
{
  int n; iv r = d[NT - 1];
  for (n = NT - 2; n >= 0; n--) r = add(mul(r, s), d[n]);
  return add(r, mk(-tail, tail));
}
static void langer(double mu1, double mu2, double xs0, double *delta, double *zmax, double *phimax, long *nbox)
{
  int nxs = 0, nx, ix, jx, i, j, n, m, bad = 0;
  iv h = sub(pt(mu2), pt(mu1)), wx, cm[NT + 4], d[4][NT];
  double minphi = IV_INF_VAL, zm = -IV_INF_VAL, pm = -IV_INF_VAL;
  nx = (int)iv_ceil(iv_sub_ru(iv_mul_ru(h.hi, (double)NCELL), 1e-9)); if (nx < 1) nx = 1;
  wx = divp(h, pt((double)nx));
  while (xs0 + (double)nxs / NCELL < mu2) nxs++;
  *nbox = 0;
  for (ix = 0; ix < nxs; ix++) {
    iv X = mk(xs0 + (double)ix / NCELL, xs0 + (double)(ix + 1) / NCELL);
    iv A = mul(pt(2.0), icosh_pos(mul(pt(2.0), X))), B = mul(pt(2.0), isinh(mul(pt(2.0), X))), wp = pt(1.0);
    double tail = iv_mul_ru(1e-18, A.hi);
    for (m = 1; m < NT + 4; m++) { wp = divp(mul(wp, pt(2.0)), pt((double)m)); cm[m] = mul(wp, (m % 2) ? B : A); }
    for (j = 0; j < 4; j++)
      for (n = 0; n < NT; n++) {
        double pr = 1.0; int l;
        for (l = 1; l <= j; l++) pr *= (double)(n + l);
        d[j][n] = mul(cm[n + 1 + j], pt(pr));
      }
    for (jx = 0; jx < nx; jx++) {
      double xa = add(pt(mu1), mul(pt((double)jx), wx)).lo, xb = add(pt(mu1), mul(pt((double)(jx + 1)), wx)).hi;
      iv T = mk(iv_sub_rd(xa, X.hi), iv_sub_ru(xb, X.lo)), L[4], P, P1, P2, P3, Lm13, Lm43, Lm73, ze, z1, z2, z3, S, phi, r2;
      if (T.lo < -2.0 || T.hi > 2.0) { bad++; continue; }
      for (j = 0; j < 4; j++) L[j] = pt(0.0);
      for (i = 0; i < NU; i++) {
        iv s = mul(T, mk((double)(i * i) / (NU * NU), (double)((i + 1) * (i + 1)) / (NU * NU)));
        iv g0 = horner(d[0], s, tail), g1 = horner(d[1], s, tail), g2 = horner(d[2], s, tail), g3 = horner(d[3], s, tail);
        iv G0, G1, G2, G3, tG;
        if (!(g0.lo > 0.0)) { bad++; break; }
        G0 = isqrt(g0); tG = mul(pt(2.0), G0);
        G1 = divp(g1, tG);
        G2 = divp(sub(g2, mul(pt(2.0), isq(G1))), tG);
        G3 = divp(sub(g3, mul(pt(6.0), mul(G1, G2))), tG);
        L[0] = add(L[0], mul(G0, WU[0][i])); L[1] = add(L[1], mul(G1, WU[1][i]));
        L[2] = add(L[2], mul(G2, WU[2][i])); L[3] = add(L[3], mul(G3, WU[3][i]));
      }
      for (j = 0; j < 4; j++) L[j] = mul(pt(3.0), L[j]);
      if (!(L[0].lo > 0.0)) { bad++; continue; }
      P = iexp(mul(TWO3, ilog(L[0])));
      Lm13 = iexp(mul(M13, ilog(L[0]))); Lm43 = divp(Lm13, L[0]); Lm73 = divp(Lm43, L[0]);
      P1 = mul(TWO3, mul(Lm13, L[1]));
      P2 = mul(TWO3, sub(mul(Lm13, L[2]), mul(THIRD, mul(Lm43, isq(L[1])))));
      P3 = mul(TWO3, add(sub(mul(Lm13, L[3]), mul(Lm43, mul(L[1], L[2]))), mul(FOUR9, mul(Lm73, mul(isq(L[1]), L[1])))));
      ze = mul(T, P); z1 = add(P, mul(T, P1)); z2 = add(mul(pt(2.0), P1), mul(T, P2)); z3 = add(mul(pt(3.0), P2), mul(T, P3));
      if (!(z1.lo > 0.0)) { bad++; continue; }
      {
        iv fT = mul(T, horner(d[0], T, tail)), zz = mul(ze, isq(z1));
        if (zz.hi < fT.lo || fT.hi < zz.lo) bad++;
      }
      r2 = divp(z2, z1);
      S = sub(divp(z3, z1), mul(pt(1.5), isq(r2)));
      phi = divp(S, mul(pt(2.0), isq(z1)));
      if (phi.lo < minphi) minphi = phi.lo;
      if (phi.hi > pm) pm = phi.hi;
      if (ze.hi > zm) zm = ze.hi;
      (*nbox)++;
    }
  }
  LBAD = bad;
  *delta = minphi < 0.0 ? -minphi : 0.0;
  *zmax = zm; *phimax = pm;
}
static double tau_T(double k, double delta, double zmax)
{
  iv lam = pt(k / 2.0), r;
  r = isqrt(add(pt(zmax), divp(pt(delta), isq(lam))));
  r = divp(mul(pt(delta), r), mul(PI, lam));
  return add(pt(TAU_TP), r).hi;
}

/* ================= PART R: finite R_tail ================= */
static double MU1, MU2, TSTAR;
static double agm_lo(double x, double y)
{
  int i;
  for (i = 0; i < 40; i++) { double a = iv_mul_rd(iv_add_rd(x, y), 0.5), g = iv_sqrt_rd(iv_mul_rd(x, y)); x = a; y = g; }
  return x < y ? x : y;
}
static double agm_hi(double x, double y)
{
  int i;
  for (i = 0; i < 40; i++) { double a = iv_mul_ru(iv_add_ru(x, y), 0.5), g = iv_sqrt_ru(iv_mul_ru(x, y)); x = a; y = g; }
  return x > y ? x : y;
}
static double a_lo(double al)
{
  if (al > 2.0) {
    double r = iv_sqrt_ru(iv_div_ru(iv_sub_ru(al, 2.0), iv_add_rd(al, 2.0))), s = iv_sqrt_ru(iv_add_ru(al, 2.0));
    if (r > 1.0) r = 1.0;
    return iv_div_rd(1.0, iv_mul_ru(iv_mul_ru(2.0, s), agm_hi(1.0, r)));
  } else {
    double y = iv_mul_ru(iv_sqrt_ru(iv_sub_ru(2.0, al)), 0.5);
    if (y > 1.0) y = 1.0;
    return iv_div_rd(1.0, iv_mul_ru(4.0, agm_hi(1.0, y)));
  }
}
static double a_hi(double al)
{
  if (al > 2.0) {
    double r = iv_sqrt_rd(iv_div_rd(iv_sub_rd(al, 2.0), iv_add_ru(al, 2.0))), s = iv_sqrt_rd(iv_add_rd(al, 2.0));
    return iv_div_ru(1.0, iv_mul_rd(iv_mul_rd(2.0, s), agm_lo(1.0, r)));
  } else {
    double y = iv_mul_rd(iv_sqrt_rd(iv_sub_rd(2.0, al)), 0.5);
    if (y > 1.0) y = 1.0;
    return iv_div_ru(1.0, iv_mul_rd(4.0, agm_lo(1.0, y)));
  }
}
static double fb(double al, double v, int up)
{
  if (up) {
    double x = iv_add_rd(al, iv_mul_rd(v, v)), dd = iv_mul_rd(iv_sub_rd(x, 2.0), iv_add_rd(x, 2.0));
    if (!(dd > 0.0)) return IV_INF_VAL;
    return iv_div_ru(1.0, iv_sqrt_rd(dd));
  } else {
    double x = iv_add_ru(al, iv_mul_ru(v, v)), dd = iv_mul_ru(iv_sub_ru(x, 2.0), iv_add_ru(x, 2.0));
    return iv_div_rd(1.0, iv_sqrt_ru(dd));
  }
}
#define NB 4000
static iv b_enc(double al)
{
  iv d1 = sub(C1, pt(al)), v1, v2 = isqrt(sub(C2, pt(al)));
  double su = 0.0, sl = 0.0, a, b, prev; int i;
  if (d1.hi <= 0.0) v1 = pt(0.0); else v1 = isqrt(mk(d1.lo > 0.0 ? d1.lo : 0.0, d1.hi));
  a = v1.lo; b = v2.hi; prev = a;
  for (i = 0; i < NB; i++) {
    double nx = (i == NB - 1) ? b : iv_add_rd(a, iv_mul_rd(iv_sub_rd(b, a), iv_div_rd((double)(i + 1), (double)NB)));
    if (nx < prev) nx = prev;
    if (nx > b) nx = b;
    su = iv_add_ru(su, iv_mul_ru(fb(al, prev, 1), iv_sub_ru(nx, prev)));
    prev = nx;
  }
  a = v1.hi; b = v2.lo; prev = a;
  if (b > a)
    for (i = 0; i < NB; i++) {
      double nx = (i == NB - 1) ? b : iv_add_rd(a, iv_mul_rd(iv_sub_rd(b, a), iv_div_rd((double)(i + 1), (double)NB)));
      if (nx < prev) nx = prev;
      if (nx > b) nx = b;
      sl = iv_add_rd(sl, iv_mul_rd(fb(al, nx, 0), iv_sub_rd(nx, prev)));
      prev = nx;
    }
  return mk(iv_div_rd(sl, iv_mul_ru(4.0, PI.hi)), iv_div_ru(su, iv_mul_rd(4.0, PI.lo)));
}
static iv tauOp(double al)
{
  iv d1 = sub(C1, pt(al)), d2 = sub(C2, pt(al)), r;
  if (!(d1.lo > 0.0)) return mk(0.0, IV_INF_VAL);
  r = divp(sub(divp(pt(1.0), d1), divp(pt(1.0), d2)), mul(pt(4.0), PI));
  if (r.lo < 0.0) r.lo = 0.0;
  return r;
}
#define NG 32768
static int ng;
static double GP[NG], GAL[NG], GAH[NG], GBL[NG], GBH[NG], GTL[NG], GTH[NG], GPL[NG], GPH[NG], BM, ST, CAVG, SQ2L, SQ2H;
static int ABOVE[NG];
static void gpush(double x) { if (ng >= NG || (ng > 0 && !(x > GP[ng - 1]))) { nfail++; return; } GP[ng++] = x; }
static const double P2R[8] = {
  1.0, 0.9170040432046712, 0.8408964152537145, 0.7711054127039704,
  0.7071067811865476, 0.6484197773255048, 0.5946035575013605, 0.5452538663326288
};
static double p2(int j) { return iv_ldexp_rd(P2R[j & 7], -(j >> 3)); }
static int C1D;
static void gc(double x)
{
  if (!C1D && x >= C1.lo) {
    int jj;
    for (jj = 4; jj <= 14; jj++) { double y = iv_sub_rd(C1.lo, iv_ldexp_ru(1.0, -jj)); if (ng == 0 || y > GP[ng - 1]) gpush(y); }
    gpush(C1.lo); gpush(C1.hi); C1D = 1;
  }
  if (!C1D) { gpush(x); return; }
  if (x <= C1.hi || x > C2.lo - 1.0) return;
  gpush(x);
}
static void grid_build(void)
{
  int i, j;
  ng = 0; C1D = 0;
  for (i = 0; i <= 300; i++) gc(-2.0 + (double)i / 100.0);
  for (j = 1; j <= 80; j++) gc(2.0 - p2(j));
  for (j = 80; j >= 0; j--) gc(2.0 + p2(j));
  for (i = 1;; i++) { double x = 3.0 + (double)i / 100.0; if (C1D && x > C2.lo - 1.0) break; gc(x); }
  for (i = 0; i < ng; i++) {
    iv b = b_enc(GP[i]), tp = tauOp(GP[i]);
    GAL[i] = a_lo(GP[i]); GAH[i] = a_hi(GP[i]);
    if (GP[i] == -2.0) { GAL[i] = 0.25; GAH[i] = 0.25; }
    GBL[i] = b.lo; GBH[i] = b.hi;
    tauO(GP[i], &GTL[i], &GTH[i]);
    GPL[i] = tp.lo; GPH[i] = tp.hi;
    ABOVE[i] = (i > 0 && ABOVE[i - 1]) || GTL[i] > TSTAR;
    if (!(GBL[i] > 0.0)) nfail++;
  }
  BM = b_enc(C1.lo).hi;
}
static int idx_of(double x) { int i; for (i = 0; i < ng; i++) if (GP[i] == x) return i; return -1; }
static int mid_tv(double K, int i0, int i1, double *tv)
{
  int i;
  for (i = i0; i < i1; i++) {
    double supa = GAH[i] > GAH[i + 1] ? GAH[i] : GAH[i + 1];
    double ta = iv_sub_ru(GAH[i + 1], GAL[i]), tb2 = iv_sub_ru(GAH[i], GAL[i + 1]), TVa = ta > tb2 ? ta : tb2, TVb, bmin, tmax, TVt, D, term;
    if (TVa < 0.0) TVa = 0.0;
    if (GP[i + 1] <= C1.lo || GP[i] >= C1.hi) {
      double u1 = iv_sub_ru(GBH[i + 1], GBL[i]), u2 = iv_sub_ru(GBH[i], GBL[i + 1]);
      TVb = u1 > u2 ? u1 : u2; if (TVb < 0.0) TVb = 0.0;
    } else TVb = iv_add_ru(iv_sub_ru(BM, GBL[i]), iv_sub_ru(BM, GBL[i + 1]));
    bmin = GBL[i] < GBL[i + 1] ? GBL[i] : GBL[i + 1];
    if (ABOVE[i]) { tmax = 0.0; TVt = 0.0; }
    else if (GTH[i + 1] < TSTAR) { tmax = GPH[i + 1]; TVt = iv_sub_ru(GPH[i + 1], GPL[i]); }
    else { tmax = GPH[i + 1]; TVt = iv_mul_ru(2.0, GPH[i + 1]); }
    D = iv_sub_rd(bmin, iv_div_ru(tmax, K));
    if (!(D > 0.0)) return 0;
    term = iv_add_ru(iv_div_ru(iv_mul_ru(supa, iv_add_ru(TVb, iv_div_ru(TVt, K))), iv_mul_rd(D, D)), iv_div_ru(TVa, D));
    *tv = iv_add_ru(*tv, term);
  }
  return 1;
}
typedef struct { int ok; double mid, jump, cz0, Rz, D0, R1a, R1b, eps0, eps1, R0, R1, cp, f; } RC;
static double CZ0[16];
static RC compute(double K, int m, int iT)
{
  RC r; double eta = iv_ldexp_rd(1.0, -m), amax, base0, base1; int iL = idx_of(2.0 - eta), iR = idx_of(2.0 + eta), j, il, ir;
  iv l;
  r.ok = 1; r.mid = 0.0; r.Rz = IV_INF_VAL; r.D0 = 0.0;
  if (iL < 0 || iR < 0 || !mid_tv(K, 0, iL, &r.mid) || !mid_tv(K, iR, iT, &r.mid)) { r.ok = 0; return r; }
  r.jump = iv_div_ru(GAH[0], iv_sub_rd(GBL[0], iv_div_ru(GPH[0], K)));
  r.cz0 = CZ0[m];
  amax = GAH[iL] > GAH[iR] ? GAH[iL] : GAH[iR];
  for (j = 1; j <= 8; j++) {
    double D0 = (double)j / 8.0, xl = iv_sub_rd(iv_sub_rd(2.0, eta), D0), xr = iv_add_ru(iv_add_ru(2.0, eta), D0), den;
    for (il = iL; il > 0 && GP[il] > xl; il--) ;
    for (ir = iR; ir < ng - 1 && GP[ir] < xr; ir++) ;
    if (GP[il] > xl || GP[ir] < xr || !(GP[ir] < C1.lo)) continue;
    den = iv_sub_rd(iv_mul_rd(K, GBL[il]), GPH[ir]);
    if (!(den > 0.0) || iv_div_ru(1.0, den) > D0) continue;
    r.Rz = iv_div_ru(amax, iv_sub_rd(GBL[il], iv_div_ru(GPH[ir], K))); r.D0 = D0; break;
  }
  if (!iv_isfinite(r.Rz)) r.ok = 0;
  base0 = iv_mul_ru(iv_mul_ru(iv_mul_ru(6.0, PI.hi), SQ2H), iv_sub_ru(0.5, TSTAR));
  l = iexp(mul(TWO3, ilog(pt(iv_div_ru(base0, K))))); r.eps0 = l.hi;
  if (!(TSTAR < 0.5) || r.eps0 > iv_mul_rd(iv_mul_rd(2.0, SQ2L), HH.lo) || iv_sub_rd(C2.lo, r.eps0) < C1.hi) r.ok = 0;
  r.R1a = iv_mul_ru(iv_mul_ru(0.5, a_hi(iv_sub_rd(C2.lo, r.eps0))), iexp(mul(TWO3, ilog(pt(base0)))).hi);
  {
    double aT = GP[iT], sqT = isqrt(sub(mul(pt(aT), pt(aT)), pt(4.0))).lo;
    base1 = iv_mul_rd(iv_mul_rd(iv_mul_rd(6.0, PI.lo), sqT), iv_sub_rd(1.0, TSTAR));
    r.eps1 = iexp(mul(TWO3, ilog(pt(iv_div_rd(base1, K))))).lo;
    r.R1b = iv_mul_ru(iv_mul_ru(iv_mul_ru(0.125, a_hi(aT)), iv_mul_ru(iv_mul_ru(4.0, PI.hi), SQ2H)), iexp(mul(M13, ilog(pt(base1)))).hi);
    if (!(aT >= C1.hi)) r.ok = 0;
  }
  r.R1 = iv_add_ru(r.R1a, r.R1b);
  r.R0 = iv_add_ru(iv_add_ru(iv_div_ru(iv_add_ru(r.mid, r.jump), 8.0), ST), r.Rz);
  r.cp = iv_sub_rd(CAVG, r.cz0);
  {
    iv c3iv = iv_cbrt(pt(K));
    double c3 = c3iv.hi, c3l = c3iv.lo;
    r.f = iv_sub_rd(iv_sub_rd(iv_mul_rd(r.cp, K), iv_mul_ru(r.R1, c3)), r.R0);
    if (!(r.cp > iv_div_ru(r.R1, iv_mul_rd(3.0, iv_mul_rd(c3l, c3l))))) r.ok = 0;
  }
  return r;
}

static long sfail_before;
static void run_map(double m1lo, double m1hi, double hlo, double hhi)
{
  double mu1, mu2;
  double delta = 0, zmax = 0, phimax = 0, tT = IV_INF_VAL, tc = -1, tbad = -1, tl, x0 = -1, bx = -1;
  double bdelta = 0, bzmax = 0; long nbox; int j, jmax; iv c;
  const char *st = "NOT-CERTIFIED";
  double Kst = -1, cp = 0, R1 = 0, R0 = 0;
  /* Widen non-dyadic decimal CLI box endpoints outward by 1 ulp */
  double em1lo = dn1(m1lo), em1hi = up1(m1hi), ehlo = dn1(hlo), ehhi = up1(hhi);
  sfail_before = nfail;
  IV_PRINTF("== box mu1 in [%.6f, %.6f], h in [%.6f, %.6f] ==\n", m1lo, m1hi, hlo, hhi);
  setup(em1lo, em1hi, ehlo, ehhi);
  mu1 = M1L; mu2 = M2H;
  MU1 = mu1; MU2 = mu2;
  for (tl = 0.0; tl <= 4.0; tl += 1.0 / 64.0) {
    if (c_avg(tl).lo > 0.0) tc = tl;
    if (c_avg(tl).hi < 0.0) { tbad = tl; break; }
  }
  if (tc >= 0.0) {
    double a = tc, b = tbad > 0.0 ? tbad : 4.0;
    while (b - a > 1e-6) { double m = 0.5 * (a + b); if (c_avg(m).lo > 0.0) a = m; else b = m; }
    tc = a;
  }
  IV_PRINTF("Q3 c_avg > 0 certified for every tau <= %.6f\n", tc);
  if (tc < TAU_TP) goto out;
  jmax = 0;
  for (j = 1; (double)j / 64.0 < M2L; j++) {
    double am = iv_mul_rd(2.0, icosh_pos(pt(2.0 * ((double)j / 64.0))).lo), lo, hi;
    tauO(am, &lo, &hi);
    if (hi <= tc) jmax = j; else break;
  }
  for (j = jmax; j >= 1; j--) {
    double xs0 = (double)j / 64.0, am, lo, hi, t;
    if (mu2 - xs0 > 2.0) break;
    LBAD = 0;
    langer(mu1, mu2, xs0, &delta, &zmax, &phimax, &nbox);
    if (LBAD) { IV_PRINTF("L  x0=%.6f: %d failed boxes, rejected\n", xs0, LBAD); continue; }
    t = tau_T(65.0, delta, zmax);
    am = iv_mul_rd(2.0, icosh_pos(pt(2.0 * xs0)).lo);
    tauO(am, &lo, &hi);
    IV_PRINTF("L  x0=%.6f boxes=%ld delta <= %.9f Zmax <= %.9f tau_T(65) <= %.9f tau_O(alpha_min) <= %.9f %s\n",
              xs0, nbox, hi9(delta), hi9(zmax), hi9(t), hi9(hi), hi <= t ? "ok" : "rows below not covered");
    if (hi <= t) { x0 = xs0; tT = t; bdelta = delta; bzmax = zmax; break; }
  }
  if (x0 < 0.0) goto out;
  bx = x0;
  TSTAR = tT;
  c = c_avg(tT); CAVG = c.lo;
  IV_PRINTF("Q2 c_avg(tau*) in [%.9f, %.9f]\n", lo9(c.lo), hi9(c.hi));
  if (!(c.lo > 0.0)) goto out;
  {
    int m, i, iT; double K; RC best; double Pl;
    iv s2 = isqrt(sub(mul(C2, C2), pt(4.0)));
    SQ2L = s2.lo; SQ2H = s2.hi;
    ST = 0.0;
    for (i = 0; i < NR; i++) {
      double dE = E_R[i] - (i ? E_R[i - 1] : 0.0), lo, hi;
      tauO(A_BR[i], &lo, &hi);
      if (hi > tT) hi = tT;
      if (dE > 0.0) ST = iv_add_ru(ST, iv_mul_ru(dE, hi)); else ST = iv_add_ru(ST, iv_mul_ru(-dE, iv_add_ru(1.0, hi)));
    }
    for (m = 6; m <= 10; m++) {
      double eta = iv_ldexp_rd(1.0, -m);
      CZ0[m] = iv_mul_ru(0.5, iv_sub_ru(Aa_hi(2.0 + eta), Aa_lo(2.0 - eta)));
    }
    ng = 0;
    grid_build();
    iT = ng - 1;
    Pl = P_box(GP[iT]).lo;
    best.ok = 0;
    for (K = 65.0; K <= 200000.0; K = K < 1000.0 ? K + 1.0 : iv_ceil(iv_mul_ru(K, 1.01))) {
      for (m = 6; m <= 10; m++) {
        RC r = compute(K, m, iT);
        if (r.ok && !(iv_add_rd(iv_mul_rd(K, Pl), tT) >= 1.0)) r.ok = 0;
        if (r.ok && r.f > 0.0) { best = r; break; }
      }
      if (best.ok) {
        Kst = K; cp = lo9(best.cp); R1 = hi9(best.R1); R0 = hi9(best.R0);
        IV_PRINTF("R  CERTIFIED: W - N >= %.9f k - %.9f k^(1/3) - %.9f > 0 for every k >= %.0f (eta = 2^-%d)\n", cp, R1, R0, K, m);
        break;
      }
    }
    if (best.ok && nfail == sfail_before) st = "CERTIFIED";
  }
out:
  if (nfail != sfail_before) st = "NOT-CERTIFIED(internal-check)";
  IV_PRINTF("BOX mu1=[%.6f,%.6f] h=[%.6f,%.6f] x0=%.6f delta=%.6f tau*=%.6f tc=%.6f K*=%.0f c'=%.6f R1=%.6f R0=%.6f %s\n",
            m1lo, m1hi, hlo, hhi, bx, hi9(bdelta), x0 < 0.0 ? -1.0 : hi9(tT), tc, Kst, cp, R1, R0, st);
  (void)bzmax;
}

int main(int argc, char **argv)
{
  int i, nquad = (argc - 1) / 4;
  double *args = NULL;
  if (argc < 5 || (argc - 1) % 4 != 0) { printf("usage: %s m1lo m1hi hlo hhi [...]\n", argv[0]); return 1; }
  /* Parse all CLI arguments in default FE_TONEAREST before enabling FE_UPWARD */
  args = (double *)malloc((size_t)(argc - 1) * sizeof(double));
  if (!args) return 2;
  for (i = 0; i < argc - 1; i++) args[i] = atof(argv[i + 1]);

  iv_init_rounding();
  PI = iv_pi_iv();
  quad_init();
  langer_init();
  IV_PRINTF("pass14_box_langer_tail_cert (zero-libm): NQ=%d NP=%d NA=%d NT=%d NU=%d NCELL=%d NB=%d tau_TP=%.9f\n", NQ, NP, NA, NT, NU, NCELL, NB, TAU_TP);
  for (i = 0; i < nquad; i++) {
    double a = args[4 * i], b = args[4 * i + 1], c = args[4 * i + 2], d = args[4 * i + 3];
    if (!(a > 0.0 && a <= b && c > 0.0 && c <= d)) { IV_PRINTF("bad box\n"); nfail++; continue; }
    run_map(a, b, c, d);
  }
  IV_PRINTF("nfail = %ld\n", nfail);
  free(args);
  return 0;
}
