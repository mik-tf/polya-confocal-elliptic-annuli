/* pass11_averaged_wpp_rtail_cert.c  (v2.0 zero-libm directed-rounding upgrade)
 *
 * Certified leading coefficient of the row-averaged Theorem W''_avg on confocal
 * elliptic annuli (0.5, 1.5) and (0.1, 1.0).
 * Arithmetic: zero-libm hardware IEEE-754 directed rounding via iv_zerolibm.h.
 * Build: gcc -std=c99 -O0|-O2 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -fno-builtin
 */
#include <stdio.h>
#include "iv_zerolibm.h"

#define IV_PRINTF(...) do { iv_set_nearest(); printf(__VA_ARGS__); iv_set_upward(); } while (0)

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
static IV_INL double lo9(double x) { return iv_lo9(x); }
static IV_INL double hi9(double x) { return iv_hi9(x); }

static long nfail = 0;
static iv PI;
static const double TAU_TP = 0.255761394;
static const double TAU_STAR = 30.675772354;
static const double E_P6 = 3.292826966;
#define NR 5
static const double A_BR[NR] = { -2.0, 0.0, 1.75, 2.0, 2.25 };
static const double E_R[NR]  = { 2.874192327, 3.292826966, 3.287270635, 2.286207596, 1.154973783 };

#define NQ 16384
static double SL2[NQ], SU2[NQ], WLO, WHI;
static void quad_init(void)
{
  int j;
  for (j = 0; j < NQ; j++) {
    double el = iv_div_rd(iv_mul_rd((double)j, PI.lo), 2.0 * NQ);
    double eh = iv_div_ru(iv_mul_ru((double)(j + 1), PI.hi), 2.0 * NQ);
    iv s0, c0, s1, c1; double sl, su;
    if (el <= 0.0) sl = 0.0; else { iv_sincos_pt_q1(el, &s0, &c0); sl = s0.lo; }
    if (eh >= 1.5707963267948965) su = 1.0; else { iv_sincos_pt_q1(eh, &s1, &c1); su = s1.hi; if (su > 1.0) su = 1.0; }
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

#define NA 4000
static double AL[NA + 1], AAL[NA + 1], AAH[NA + 1], TOL[NA + 1], TOH[NA + 1];
static iv I1, I2, C1, C2, LL, HH, DS;

static void tauO(double al, double *lo, double *hi)
{
  iv num = sub(C2, pt(al)), den = sub(C1, pt(al)), r;
  if (!(den.lo > 0.0)) { *lo = 0.0; *hi = IV_INF_VAL; return; }
  r = divp(ilog(divp(num, den)), mul(pt(4.0), PI));
  *lo = r.lo < 0.0 ? 0.0 : r.lo; *hi = r.hi;
}
static void setup(double mu1, double mu2)
{
  int i; iv step;
  I1 = mk(I_lo(mu1), I_hi(mu1)); I2 = mk(I_lo(mu2), I_hi(mu2));
  C1 = mul(pt(2.0), icosh_pos(mul(pt(2.0), pt(mu1))));
  C2 = mul(pt(2.0), icosh_pos(mul(pt(2.0), pt(mu2))));
  DS = sub(isinh(pt(mu2)), isinh(pt(mu1)));
  HH = sub(pt(mu2), pt(mu1));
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
  {
    iv acc = pt(0.0); double eprev = 0.0;
    for (i = 0; i < NR; i++) {
      iv d = sub(pt(E_R[i]), pt(eprev)), p = P_enc(mu1, mu2, A_BR[i]);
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
  for (i = 1; i < NA - 1; i++) {
    t = TOL[i] < tT ? TOL[i] : tT;
    if (t < sp) t = sp;
    lo = iv_add_ru(lo, iv_mul_ru(AAH[i], iv_sub_ru(t, sp)));
    sp = t;
  }
  lo = iv_sub_rd(iv_mul_rd(sp, AAL[NA - 1]), lo);
  if (lo < 0.0) lo = 0.0;
  return mk(lo, up);
}
static iv c_avg(double tT)
{
  iv t = tau_int(tT);
  return sub(sub(divp(I2, mul(pt(2.0), PI)), t), LL);
}
static void run(double mu1, double mu2)
{
  iv c, w;
  double tl, th, tok, tbad;
  IV_PRINTF("== annulus (mu1, mu2) = (%g, %g) ==\n", mu1, mu2);
  setup(mu1, mu2);
  IV_PRINTF("Q1 I(mu1) in [%.9f, %.9f]  I(mu2) in [%.9f, %.9f]\n", lo9(I1.lo), hi9(I1.hi), lo9(I2.lo), hi9(I2.hi));
  {
    double al = C1.lo, a1l = Aa_lo(al), a1h = Aa_hi(C1.hi);
    iv ex = divp(I1, PI);
    IV_PRINTF("Q1 Aa(c1) in [%.9f, %.9f]  I(mu1)/pi in [%.9f, %.9f]\n", lo9(a1l), hi9(a1h), lo9(ex.lo), hi9(ex.hi));
    if (a1h < ex.lo || ex.hi < a1l) nfail++;
    if (!(AAH[NA] >= divp(I2, PI).lo && AAL[NA] <= divp(I2, PI).hi)) nfail++;
  }
  IV_PRINTF("Q1 L (regime weighted angular loss) in [%.9f, %.9f]; constant E_row would give E*Delta/pi <= %.9f\n",
            lo9(LL.lo), hi9(LL.hi), hi9(divp(mul(pt(E_P6), DS), PI).hi));
  {
    iv t4 = tau_int(0.25), r4 = divp(I2, mul(pt(4.0), PI));
    IV_PRINTF("Q1 int min(tau_O, 1/4) dAa in [%.9f, %.9f]  vs pure Maslov int (1/4) dAa = I(mu2)/(4pi) in [%.9f, %.9f]\n",
              lo9(t4.lo), hi9(t4.hi), lo9(r4.lo), hi9(r4.hi));
    if (t4.hi > r4.hi) nfail++;
  }
  c = c_avg(0.25);
  IV_PRINTF("Q2 c_avg(tau_T=1/4)    in [%.9f, %.9f]  %s\n", lo9(c.lo), hi9(c.hi), c.lo > 0.0 ? "POSITIVE (certified)" : "not certified positive");
  c = c_avg(TAU_TP);
  IV_PRINTF("Q2 c_avg(tau_T=tau_TP) in [%.9f, %.9f]  %s\n", lo9(c.lo), hi9(c.hi), c.lo > 0.0 ? "POSITIVE (certified)" : "not certified positive");
  c = c_avg(TAU_STAR);
  IV_PRINTF("Q2 c_avg(tau_T=tau*(h=1)=%.9f) <= %.9f  %s\n", TAU_STAR, hi9(c.hi), c.hi < 0.0 ? "NEGATIVE (certified obstruction)" : "sign open");
  w = divp(sub(sub(mul(pt(0.5), I1), mul(pt(0.25), I2)), mul(pt(E_P6), DS)), PI);
  IV_PRINTF("Q2 for comparison Pass 9 W'' alpha(tau=1/4, E_row=%.9f) <= %.9f\n", E_P6, hi9(w.hi));
  tok = -1; tbad = -1;
  for (tl = 0.0; tl <= 4.0; tl += 1.0 / 64.0) {
    if (c_avg(tl).lo > 0.0) tok = tl;
    if (c_avg(tl).hi < 0.0) { tbad = tl; break; }
  }
  if (tok >= 0.0) {
    double a = tok, b = tbad > 0.0 ? tbad : 4.0;
    while (b - a > 1e-6) {
      double m = 0.5 * (a + b);
      if (c_avg(m).lo > 0.0) a = m; else b = m;
    }
    tok = a; th = tbad;
    if (th > 0.0) IV_PRINTF("Q3 c_avg > 0 certified for every tau_T <= %.6f; c_avg < 0 certified at tau_T = %.6f\n", tok, th);
    else IV_PRINTF("Q3 c_avg > 0 certified for every tau_T <= %.6f (no sign change found up to 4)\n", tok);
  }
  {
    iv e = sub(iexp(mul(pt(1.0), PI)), pt(1.0));
    iv ke = divp(e, mul(HH, isqrt(sub(C2, C1))));
    IV_PRINTF("Q4 envelope threshold at tau_T = 1/4: k_e <= %.9f\n", hi9(ke.hi));
  }
}

int main(void)
{
  iv_init_rounding();
  PI = iv_pi_iv();
  quad_init();
  IV_PRINTF("pass11_averaged_wpp_rtail_cert (zero-libm): NQ=%d NP=%d NA=%d tau_TP=%.9f tau*(h=1)=%.9f\n", NQ, NP, NA, TAU_TP, TAU_STAR);
  run(0.5, 1.5);
  run(0.1, 1.0);
  IV_PRINTF("nfail = %ld\n", nfail);
  return 0;
}
