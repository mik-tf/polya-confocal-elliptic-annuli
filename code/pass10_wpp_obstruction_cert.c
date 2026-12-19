/* pass10_wpp_obstruction_cert.c  (v2.0 zero-libm directed-rounding upgrade)
 *
 * Certified obstruction for Theorem W'' on thick confocal annuli, e.g. (0.5, 1.5).
 * Arithmetic: zero-libm hardware IEEE-754 directed rounding via iv_zerolibm.h.
 * Build: gcc -std=c99 -O0|-O2 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -fno-builtin
 */
#include <stdio.h>
#include "iv_zerolibm.h"

#define IV_PRINTF(...) do { iv_set_nearest(); printf(__VA_ARGS__); iv_set_upward(); } while (0)

static IV_INL iv pt(double a) { return iv_pt(a); }
static IV_INL iv mk(double a, double b) { return iv_mk(a, b); }
static IV_INL iv sub(iv a, iv b) { return iv_sub(a, b); }
static IV_INL iv mul(iv a, iv b) { return iv_mul(a, b); }
static IV_INL iv divp(iv a, iv b) { return iv_div(a, b); }
static IV_INL iv isinh(iv a) { return iv_sinh(a); }
static IV_INL double lo9(double x) { return iv_lo9(x); }
static IV_INL double hi9(double x) { return iv_hi9(x); }

static long nfail = 0;
static iv PI;
static const double TAU_TP = 0.255761394;
static const double E_P6 = 3.292826966;
static const double E_P5 = 1.049995;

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
static double alpha_hi(double mu1, double mu2, double tau, double E)
{
  iv I1 = mk(I_lo(mu1), I_hi(mu1)), I2 = mk(I_lo(mu2), I_hi(mu2));
  iv ds = sub(isinh(pt(mu2)), isinh(pt(mu1)));
  iv num = sub(sub(mul(pt(0.5), I1), mul(pt(tau), I2)), mul(pt(E), ds));
  return divp(num, PI).hi;
}
static double alpha_lo(double mu1, double mu2, double tau, double E)
{
  iv I1 = mk(I_lo(mu1), I_hi(mu1)), I2 = mk(I_lo(mu2), I_hi(mu2));
  iv ds = sub(isinh(pt(mu2)), isinh(pt(mu1)));
  iv num = sub(sub(mul(pt(0.5), I1), mul(pt(tau), I2)), mul(pt(E), ds));
  return divp(num, PI).lo;
}

int main(void)
{
  static const double MU1[6] = { 0.1, 0.25, 0.5, 1.0, 2.0, 3.0 };
  double I1l, I1h, I2l, I2h, a;
  int i;
  iv_init_rounding();
  PI = iv_pi_iv();
  quad_init();
  IV_PRINTF("pass10_wpp_obstruction_cert (zero-libm): NQ=%d, tau_TP<=%.9f\n", NQ, TAU_TP);

  I1l = I_lo(0.5); I1h = I_hi(0.5); I2l = I_lo(1.5); I2h = I_hi(1.5);
  IV_PRINTF("P1 I(0.5) in [%.9f, %.9f]  I(1.5) in [%.9f, %.9f]\n", lo9(I1l), hi9(I1h), lo9(I2l), hi9(I2h));
  if (!(I1l <= I1h && I2l <= I2h)) nfail++;

  a = alpha_hi(0.5, 1.5, 0.25, 0.0);
  IV_PRINTF("P2 for ALL tau>=1/4, E_row>=0: alpha(0.5,1.5) <= %.9f  %s\n", hi9(a), a < 0.0 ? "(< 0: W'' gives no R_tail)" : "(not negative)");
  if (!(a < 0.0)) nfail++;
  {
    iv r = divp(mk(I1l, I1h), mul(pt(2.0), mk(I2l, I2h)));
    IV_PRINTF("P2 alpha>0 even at E_row=0 needs tau < I(0.5)/(2 I(1.5)) <= %.9f  (radial tau >= 0.25 always)\n", hi9(r.hi));
    if (!(r.hi < 0.25)) nfail++;
  }
  IV_PRINTF("P2 alpha <= %.9f at Pass 9 inputs (tau_TP, E_row=%.9f)\n", hi9(alpha_hi(0.5, 1.5, TAU_TP, E_P6)), E_P6);
  IV_PRINTF("P2 alpha <= %.9f at (tau=0.25, E_row=0) [best conceivable]\n", hi9(alpha_hi(0.5, 1.5, 0.25, 0.0)));

  for (i = 0; i < 6; i++) {
    double m1 = MU1[i], step = 1.0 / 4096.0, m2, imp = -1, ok5 = -1, ok6 = -1;
    for (m2 = m1 + step; m2 <= m1 + 4.0; m2 += step) {
      if (alpha_lo(m1, m2, TAU_TP, E_P5) > 0.0) ok5 = m2;
      if (alpha_lo(m1, m2, TAU_TP, E_P6) > 0.0) ok6 = m2;
      if (alpha_hi(m1, m2, 0.25, 0.0) < 0.0) { imp = m2; break; }
    }
    IV_PRINTF("P3 mu1=%-4g W'' impossible for mu2>=%.6f (h>=%.6f); alpha>0 certified up to mu2=%.6f [tau_TP,E=1.05] and %.6f [tau_TP,E=3.29]\n",
              m1, imp, imp - m1, ok5, ok6);
    if (imp < 0.0) nfail++;
  }
  IV_PRINTF("nfail = %ld\n", nfail);
  return 0;
}
