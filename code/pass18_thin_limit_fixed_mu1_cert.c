/* pass18_thin_limit_fixed_mu1_cert.c  (v2.0 zero-libm directed-rounding upgrade)
 *
 * Thin confocal ring theorem with the INNER radius fixed (Theorem 3).
 *
 * Certifies, for rings (mu1, mu1 + h) with mu1 in [ma, mb] and 0 < h <= H,
 * Polya's inequality N(k) <= W(k) for EVERY k >= 0 and EVERY h in (0, delta_0]:
 *   - Theorem W (frozen-width lattice count, c0 >= 0.381007808258, E_row <= 3.292826966)
 *     for k <= K_W(h);
 *   - Radial turning-point bound H_rad(tau*(H)) from the convex chord bound + windowed
 *     Olver/Langer bound (tau_TP <= 0.255761394, ratio-1.1 q-cells on [1e-3, 1e16] + tail);
 *   - Theorem W'' for k >= k_0(h);
 *   - Cell monotonicity on (0, h_min] (h K_W(h) nonincreasing, h k_0(h) nondecreasing)
 *     covering the full thin limit h -> 0+.
 *
 * Arithmetic: zero-libm hardware IEEE-754 directed rounding via iv_zerolibm.h
 * (FE_UPWARD MXCSR + negation trick, hardware sqrtsd, certified Taylor/monotonicity
 * enclosures for sinh, cosh, tanh, sin, cbrt).  ZERO libm.so.6 linkage.
 *
 * Build (MT-401, zero-libm, FMA=0):
 *   gcc -std=c99 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -fno-builtin
 *       -Wall -Wno-unused-function -O0|-O2 pass18_thin_limit_fixed_mu1_cert.c -o thin_cert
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
static IV_INL iv icbrt(iv a) { return iv_cbrt(a); }
static IV_INL iv isinh(iv a) { return iv_sinh(a); }
static IV_INL iv icosh_pos(iv a) { return iv_cosh_pos(a); }
static IV_INL iv itanh(iv a) { return iv_tanh_pos(a); }
static IV_INL double mag(iv a) { return iv_mag(a); }
static IV_INL double lo9(double x) { return iv_lo9(x); }
static IV_INL double hi9(double x) { return iv_hi9(x); }

static long nfail = 0;
static iv PI, C1, C2, SQ3;
static const double TAU_TP = 0.255761394;   /* Pass 7 zero-libm CERTIFIED upper bound */

/* ------------------------------------------------------------------ */
/* Ai(x), Bi(x), x >= 0, by interval Maclaurin series (as in Pass 7). */
/* ------------------------------------------------------------------ */
static iv tail_of(iv t) { double m = iv_mul_ru(2.0, mag(t)); return iv_mk(-m, m); }
#define KSER 70
static iv airy_ai(double x)
{
  iv z = pt(x), z3 = mul(mul(z, z), z), t, s, f, g;
  int k;
  double r = iv_div_ru(iv_mul_ru(iv_mul_ru(x, x), x), iv_mul_rd(3.0 * KSER, 3.0 * KSER));
  if (!(r < 0.5)) nfail++;
  t = pt(1.0); s = t;
  for (k = 1; k <= KSER; k++) { t = mul(t, divp(z3, pt((double)((3*k-1)*(3*k))))); s = add(s, t); }
  t = mul(t, divp(z3, pt((double)((3*KSER+2)*(3*KSER+3)))));
  f = add(s, tail_of(t));
  t = z; s = t;
  for (k = 1; k <= KSER; k++) { t = mul(t, divp(z3, pt((double)((3*k)*(3*k+1))))); s = add(s, t); }
  t = mul(t, divp(z3, pt((double)((3*KSER+3)*(3*KSER+4)))));
  g = add(s, tail_of(t));
  return sub(mul(C1, f), mul(C2, g));
}
static iv airy_bi(double x)
{
  iv z = pt(x), z3 = mul(mul(z, z), z), t, s, f, g;
  int k;
  double r = iv_div_ru(iv_mul_ru(iv_mul_ru(x, x), x), iv_mul_rd(3.0 * KSER, 3.0 * KSER));
  if (!(r < 0.5)) nfail++;
  t = pt(1.0); s = t;
  for (k = 1; k <= KSER; k++) { t = mul(t, divp(z3, pt((double)((3*k-1)*(3*k))))); s = add(s, t); }
  t = mul(t, divp(z3, pt((double)((3*KSER+2)*(3*KSER+3)))));
  f = add(s, tail_of(t));
  t = z; s = t;
  for (k = 1; k <= KSER; k++) { t = mul(t, divp(z3, pt((double)((3*k)*(3*k+1))))); s = add(s, t); }
  t = mul(t, divp(z3, pt((double)((3*KSER+3)*(3*KSER+4)))));
  g = add(s, tail_of(t));
  return mul(SQ3, add(mul(C1, f), mul(C2, g)));
}

/* ------------------------------------------------------------------ */
/* Part 1: tau*(H) = sup_q min(chord, windowed), CERTIFIED.           */
/* ------------------------------------------------------------------ */
#define NZ 5
#define NL 41
static const double ZF[NZ] = { 1.5, 2.0, 2.5, 3.0, 4.0 };
static iv PHIP[NZ];   /* upper bounds of phi_s/pi */
#define Q0 1e-3
#define QBIG 1e16
typedef struct { double H, S1, S2, C, sh1; } ring;   /* S1, sh1 lower; S2, C upper */

static ring ring_box(double ma, double mb, double H)
{
  ring r; double top = iv_add_ru(mb, H);
  r.H = H;
  r.sh1 = isinh(pt(iv_mul_rd(2.0, ma))).lo;
  r.S1 = iv_mul_rd(4.0, r.sh1);
  r.S2 = iv_mul_ru(4.0, isinh(pt(iv_mul_ru(2.0, top))).hi);
  r.C = icosh_pos(pt(iv_mul_ru(2.0, top))).hi;
  return r;
}

static double chord_hi(const ring *r, double qh)
{
  iv t = mul(isqrt(mul(pt(qh), pt(r->C))), mul(pt(r->H), pt(r->H)));
  return add(pt(TAU_TP), divp(t, pt(4.0))).hi;
}

static double tauL_hi(const ring *r, double ql, double qh, double l, int iz, int tail,
                      iv S1q, iv cS1, iv cS2_2, iv cS2h_2, iv S1qh)
{
  iv Z = pt(ZF[iz]), sZ = isqrt(Z), Q = pt(qh), CC = pt(r->C), x, m1, Rt, D, kp, CW, E, sU, den, tot;
  double lf, lf_lo, d0, U, H = r->H;
  int kzero, ezero;
  lf = divp(mul(Z, cS2_2), S1q).hi;
  lf_lo = divp(mul(Z, cS2h_2), S1qh).lo;
  d0 = lf < H ? lf : H;
  U = iv_add_ru(l, lf);
  if (tail && !(U < H)) return 1e300;
  if (U > H) U = H;
  kzero = (!tail && lf_lo >= H);
  ezero = (!tail && l >= H);
  x = divp(mul(mul(pt(2.0), CC), pt(U)), pt(r->sh1));
  m1.lo = x.lo < 1.0 ? x.lo : 1.0; m1.hi = x.hi < 1.0 ? x.hi : 1.0;
  Rt = add(divp(pt(0.3125), mul(mul(Z, Z), sZ)),
           divp(mul(mul(pt(2.0), Q), CC), mul(mul(S1q, cS1), mul(Z, sZ))));
  if (!(Rt.hi <= sZ.lo)) return 1e300;
  D = add(divp(m1, mul(pt(4.0), Z)), Rt);
  if (kzero) kp = pt(0.0);
  else {
    if (!(D.hi < sZ.lo)) return 1e300;
    den = sub(pt(1.0), divp(D, sZ));
    if (!(den.lo > 0.0)) return 1e300;
    kp = PHIP[iz];
  }
  sU = isqrt(pt(U));
  CW = add(divp(mul(mul(pt(d0), pt(U)), sU), pt(3.0)), divp(mul(mul(mul(pt(U), pt(U)), sU), pt(1.0)), pt(15.0)));
  CW = mul(CW, divp(mul(mul(pt(16.0), Q), CC), mul(PI, isqrt(S1q))));
  if (ezero) E = pt(0.0);
  else {
    x = mul(S1q, pt(l));
    E = divp(mul(mul(pt(5.0), pt(r->S2)), Q), mul(mul(pt(24.0), PI), mul(x, isqrt(x))));
  }
  tot = add(add(add(pt(0.25), kp), CW), E);
  return tot.hi;
}

static double best_cell(const ring *r, double ql, double qh, int tail, double best)
{
  int iz, e; double l, v;
  iv S1q = mul(pt(r->S1), pt(ql)), S2l = mul(pt(r->S2), pt(ql));
  iv S1qh = mul(pt(r->S1), pt(qh)), S2h = mul(pt(r->S2), pt(qh));
  iv cS1 = icbrt(S1q), cS2 = icbrt(S2l), cS2h = icbrt(S2h);
  iv cS2_2 = mul(cS2, cS2), cS2h_2 = mul(cS2h, cS2h);
  for (iz = 0; iz < NZ; iz++)
    for (e = 0, l = r->H; e < NL; e++, l = iv_div_rd(l, 1.25)) {
      v = tauL_hi(r, ql, qh, l, iz, tail, S1q, cS1, cS2_2, cS2h_2, S1qh);
      if (v < best) best = v;
    }
  return best;
}

static long nwin, ncell;
static double qworst;
static double tstar(const ring *r, double cap)
{
  double worst = chord_hi(r, Q0), ql, qh, b;
  qworst = 0.0; nwin = 0; ncell = 1;
  for (ql = Q0; ql < QBIG; ql = qh) {
    double ch;
    qh = iv_mul_ru(ql, 1.1); if (qh > QBIG) qh = QBIG;
    ch = chord_hi(r, qh);
    b = best_cell(r, ql, qh, 0, ch);
    ncell++; if (b < ch) nwin++;
    if (b > worst) { worst = b; qworst = ql; }
    if (worst > cap) return worst;
  }
  b = best_cell(r, QBIG, QBIG, 1, 1e300);
  ncell++;
  if (b > worst) { worst = b; qworst = QBIG; }
  return worst;
}

/* ------------------------------------------------------------------ */
/* Part 2: Theorem W'' scan, run at tau = tau*(H).                    */
/* ------------------------------------------------------------------ */
#define NQ 8192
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
static double J2_hi(double mu)
{
  double s = isinh(pt(mu)).hi, s2 = iv_mul_ru(s, s), sum = 0.0; int j;
  for (j = 0; j < NQ; j++) sum = iv_add_ru(sum, iv_sqrt_ru(iv_sqrt_ru(iv_add_ru(s2, SU2[j]))));
  return iv_mul_ru(sum, WHI);
}
static double L_hi(double mu)
{
  double s = mu <= 0.0 ? 0.0 : isinh(pt(mu)).lo, s2, sum = 0.0; int j;
  if (!(s > 0.0)) { nfail++; return 1e300; }
  s2 = iv_mul_rd(s, s);
  for (j = 0; j < NQ; j++) {
    double den = iv_sqrt_rd(iv_add_rd(s2, SL2[j]));
    if (!(den > 0.0)) { nfail++; return 1e300; }
    sum = iv_add_ru(sum, iv_div_ru(1.0, den));
  }
  return iv_mul_ru(sum, WHI);
}

static iv EROW, TWOC0SQ, C0;

static double KW_lo(double mtop, iv crow, double h)
{
  iv a = sub(crow, mul(EROW, pt(h)));
  iv b = mul(mul(divp(mul(PI, PI), pt(2.0)), pt(h)), itanh(pt(mtop)));
  iv abc = sub(sub(a, b), TWOC0SQ), disc, Rp, K;
  a.hi = a.lo; b.lo = b.hi;
  if (!(abc.lo >= 0.0)) return -1.0;
  disc = sub(mul(a, a), mul(pt(4.0), mul(b, TWOC0SQ)));
  if (!(disc.lo > 0.0)) return -1.0;
  Rp = divp(add(a, isqrt(disc)), mul(pt(2.0), b));
  K = divp(mul(PI, Rp), mul(pt(h), icosh_pos(pt(mtop))));
  return K.lo;
}

static double thr_hi(double tau, double ha, double hb, double mb, double I1lo,
                     double I2hi, double J2hi, double L1hi, double *alo)
{
  iv t = pt(tau), top = pt(iv_add_ru(mb, hb)), s2 = isinh(top), s1 = isinh(pt(mb));
  iv sh2top = isinh(mul(pt(2.0), top)), al, be, ga, eta, k0;
  s1.hi = s1.lo; s2.lo = s2.hi;
  al = divp(sub(sub(mul(pt(0.5), pt(I1lo)), mul(t, pt(I2hi))), mul(EROW, sub(s2, s1))), PI);
  be = divp(mul(isqrt(pt(2.0)), pt(J2hi)), mul(pt(3.0), isqrt(mul(mul(pt(3.0), PI), pt(ha)))));
  ga = add(mul(EROW, t), mul(isqrt(divp(sh2top, pt(ha))), pt(L1hi)));
  eta = divp(mul(PI, pt(L1hi)), mul(pt(2.0), mul(pt(ha), pt(ha))));
  *alo = al.lo;
  if (!(al.lo > 0.0)) return 1e300;
  al.hi = al.lo;
  k0 = add(add(divp(mul(be, be), mul(al, al)), divp(mul(pt(2.0), ga), al)),
           isqrt(divp(mul(pt(2.0), eta), al)));
  return k0.hi;
}

static double MA, MB, DH, I1L, L1H;

static iv cell_consts(double ha, double hb, double *I2h, double *J2h)
{
  double bot = iv_add_rd(MA, ha), top = iv_add_ru(MB, hb); iv c;
  *I2h = I_hi(top); *J2h = J2_hi(top);
  c = divp(mul(C0, pt(I_lo(bot))), icosh_pos(pt(top)));
  c.hi = c.lo;
  return c;
}

static double CR1;
static int first_cell(double tau, double hmin, double *kw, double *thr)
{
  double a, I2h, J2h; iv crow = cell_consts(0.0, hmin, &I2h, &J2h);
  CR1 = crow.lo;
  *kw = KW_lo(iv_add_ru(MB, hmin), crow, hmin);
  *thr = thr_hi(tau, hmin, hmin, MB, I1L, I2h, J2h, L1H, &a);
  if (*kw < 0.0) return 0;
  return *thr <= *kw;
}

static double HMIN, KW1, TH1, LASTKW, LASTTHR;
static double scan_del(double tau, double hstop)
{
  double hmin = 0.0, del, a, I2h, J2h, p09 = 1.0; int j, m, ok = 0;
  int nmax = (int)iv_floor(iv_add_ru(iv_div_ru(hstop, DH), 0.5));
  iv crow;
  for (j = 0; j < 80; j++) {
    hmin = iv_mul_rd(DH, p09);
    if (first_cell(tau, hmin, &KW1, &TH1)) { ok = 1; break; }
    p09 = iv_mul_rd(p09, 0.9);
  }
  if (!ok) return 0.0;
  HMIN = hmin;
  del = hmin;
  for (m = (hmin < DH ? 1 : 2); m <= nmax; m++) {
    double hb = iv_mul_ru((double)m, DH), ha = iv_mul_rd((double)(m - 1), DH), thr, kw;
    if (ha < hmin) ha = hmin;
    crow = cell_consts(ha, hb, &I2h, &J2h);
    thr = thr_hi(tau, ha, hb, MB, I1L, I2h, J2h, L1H, &a);
    kw = KW_lo(iv_add_ru(MB, hb), crow, hb);
    LASTKW = kw; LASTTHR = thr;
    if (kw < 0.0 || !(thr <= kw)) break;
    del = hb;
  }
  return del;
}

static void set_box(double ma, double mb)
{
  MA = ma; MB = mb; I1L = I_lo(ma); L1H = L_hi(ma);
}

static double ladder(double ma, double mb, int verbose, double *tb)
{
  double best = 0.0, tbest = 0.0, t, del, H; int m, fails = 0;
  ring r;
  for (m = 1; m <= 400 && fails < 8; m++) {
    H = iv_mul_ru((double)m, DH);
    r = ring_box(ma, mb, H);
    t = tstar(&r, 0.5);
    if (t > 0.5) break;
    set_box(ma, mb);
    del = scan_del(t, H);
    if (verbose && (m % 20 == 0 || del < H))
      IV_PRINTF("  H=%.6f tau*<=%.9f covered to %.9f (first cell %.3e: kw>=%.4e thr<=%.4e; last cell kw>=%.6e thr<=%.6e)\n",
                H, hi9(t), lo9(del), HMIN, KW1, TH1, LASTKW, LASTTHR);
    if (del >= H) { best = del; tbest = t; fails = 0; } else fails++;
  }
  *tb = tbest;
  return best;
}

int main(int argc, char **argv)
{
  int iz, i, nbox = 0;
  double t, d, step, lo, hi, dmin = 1e300, arg_lo = 0.4, arg_hi = 0.8;
  /* Parse CLI args in FE_TONEAREST before enabling FE_UPWARD */
  if (argc >= 3) { arg_lo = atof(argv[1]); arg_hi = atof(argv[2]); }
  step = argc >= 4 ? atof(argv[3]) : 0.01;

  iv_init_rounding();
  PI = iv_pi_iv();
  C1 = iv_mk(0.3550280538878171, 0.3550280538878174);
  C2 = iv_mk(0.2588194037928066, 0.2588194037928070);
  SQ3 = isqrt(pt(3.0));
  EROW = pt(up1(3.292826966));
  TWOC0SQ = pt(up1(0.290333900038));
  C0 = pt(dn1(0.381007808258));
  DH = 2.5e-4;
  IV_PRINTF("pass18_thin_limit_fixed_mu1_cert (zero-libm): tau_TP<=%.9f, q-cells ratio 1.1 on [%g,%g] + tail, dh=%g\n",
            TAU_TP, Q0, QBIG, DH);
  for (iz = 0; iz < NZ; iz++) {
    iv A = airy_ai(ZF[iz]), B = airy_bi(ZF[iz]), Z = pt(ZF[iz]);
    if (!(A.lo > 0.0 && B.lo > 0.0)) nfail++;
    PHIP[iz] = divp(A, mul(mul(mul(pt(4.0), PI), mul(Z, isqrt(Z))), B));
  }
  quad_init();
  /* Part A: the point mu1 = 0.5 (exact dyadic) */
  IV_PRINTF("A mu1=0.5 (point box), ladder:\n");
  d = ladder(0.5, 0.5, 1, &t);
  IV_PRINTF("A mu1=0.5 delta0=%.9f tau*<=%.9f -> all k, all h in (0, %.9f]: %s\n",
            lo9(d), hi9(t), lo9(d), d >= 0.03025 ? "REACHES Pass 17 start 0.03025" : "SHORT of 0.03025");
  /* sanity: c_row(0.5) value as Pass 4 */
  set_box(0.5, 0.5);
  { double a2, b2; iv c = cell_consts(0.0, 0.0, &a2, &b2);
    IV_PRINTF("A check c_row(0.5) >= %.9f (Pass 4: 1.809840844)\n", lo9(c.lo)); }
  /* Part B: continuous mu1 boxes [lo, lo + step] covering [arg_lo, arg_hi] */
  for (lo = arg_lo, i = 0; lo < arg_hi - 1e-12; i++) {
    lo = iv_add_rd(arg_lo, iv_mul_rd((double)i, step)); if (lo >= arg_hi - 1e-12) break;
    hi = iv_add_ru(arg_lo, iv_mul_ru((double)(i + 1), step)); if (hi > arg_hi) hi = arg_hi;
    d = ladder(dn1(lo), up1(hi), 0, &t);
    nbox++;
    if (d < dmin) dmin = d;
    IV_PRINTF("B mu1 in [%.4f,%.4f] delta0=%.9f tau*<=%.9f\n", lo, hi, lo9(d), hi9(t));
  }
  IV_PRINTF("B %d boxes on [%.4f,%.4f]: min delta0=%.9f\n", nbox, arg_lo, arg_hi, lo9(dmin));
  IV_PRINTF("nfail = %ld\n", nfail);
  return 0;
}
