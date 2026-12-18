/* pass10_wpp_obstruction_cert.c
 *
 * Pass 10: certified obstruction for Theorem W'' on thick confocal
 * annuli, in particular (mu1, mu2) = (0.5, 1.5).
 *
 * Theorem W'' (Pass 9): W - N >= alpha k - beta sqrt(k) - gamma with
 *     alpha = [ I(mu1)/2 - tau I(mu2) - E_row (sinh mu2 - sinh mu1) ] / pi.
 * alpha is decreasing in tau and in E_row.  The radial input has the form
 * N_rad <= psi + tau with tau = 1/4 + phi_s/pi + C_W + E/pi >= 1/4 (Pass 8/9),
 * and E_row >= 0.  Hence for every admissible (tau, E_row)
 *     alpha <= [ I(mu1)/2 - I(mu2)/4 ] / pi,
 * which is negative as soon as I(mu2) > 2 I(mu1).
 *
 * Parts:
 *  P1  two-sided enclosures of I(0.5), I(1.5) (perimeters, focal distance 1).
 *  P2  rigorous UPPER bounds of alpha at (0.5, 1.5): for all tau >= 1/4 and
 *      E_row >= 0; at Pass 9 inputs (tau_TP, E_row = 3.292826966), at the
 *      Pass 10 mission targets (tau = 0.25, E_row = 1.5), and the largest tau
 *      for which alpha > 0 could hold even with E_row = 0.
 *      (Pass 9 printed alpha from I(mu1) lower / I(mu2) upper, which is a lower
 *      bound of alpha; the upper bounds here use the correct sides.)
 *  P3  map of the W'' region: for mu1 in a list, a certified mu2_imp such that
 *      alpha < 0 for every mu2 >= mu2_imp and every tau >= 1/4, E_row >= 0,
 *      and the largest grid mu2 at which alpha > 0 is certified at
 *      tau = tau_TP with E_row = 1.049995 (Pass 5, q <= 160) and with
 *      E_row = 3.292826966 (Pass 6, all q).
 *
 * Build: gcc -std=c99 -ffp-contract=off -frounding-math -fno-fast-math
 *        -mno-fma -Wall -O0|-O2 pass10_wpp_obstruction_cert.c -lm
 * ASSUMPTION: glibc sinh, sin within 4 ulp (sqrt exact); every libm result is
 * widened by 4 ulp; +,*,/ results widened by 1 ulp (round to nearest).
 */
#include <stdio.h>
#include <math.h>

typedef struct { double lo, hi; } iv;
static double dn1(double x) { return nextafter(x, -INFINITY); }
static double up1(double x) { return nextafter(x, INFINITY); }
static double dn4(double x) { return dn1(dn1(dn1(dn1(x)))); }
static double up4(double x) { return up1(up1(up1(up1(x)))); }
static iv pt(double a) { iv r; r.lo = a; r.hi = a; return r; }
static iv mk(double a, double b) { iv r; r.lo = a; r.hi = b; return r; }
static iv add(iv a, iv b) { iv r; r.lo = dn1(a.lo + b.lo); r.hi = up1(a.hi + b.hi); return r; }
static iv sub(iv a, iv b) { iv r; r.lo = dn1(a.lo - b.hi); r.hi = up1(a.hi - b.lo); return r; }
static iv mul(iv a, iv b) { double p[4]; int i; iv r; p[0]=a.lo*b.lo; p[1]=a.lo*b.hi; p[2]=a.hi*b.lo; p[3]=a.hi*b.hi; r.lo=p[0]; r.hi=p[0]; for(i=1;i<4;i++){if(p[i]<r.lo)r.lo=p[i]; if(p[i]>r.hi)r.hi=p[i];} r.lo=dn1(r.lo); r.hi=up1(r.hi); return r; }
static iv divp(iv a, iv b) { iv inv; inv.lo = dn1(1.0 / b.hi); inv.hi = up1(1.0 / b.lo); return mul(a, inv); }
static iv isinh(iv a) { iv r; r.lo = dn4(sinh(a.lo)); r.hi = up4(sinh(a.hi)); return r; }
static double lo9(double x) { return floor(dn1(x * 1e9)) / 1e9; }
static double hi9(double x) { return ceil(up1(x * 1e9)) / 1e9; }
#define MPI_D 3.14159265358979323846
static long nfail = 0;
static iv PI;
static const double TAU_TP = 0.255761394;   /* Pass 7 certified, K = 0 Weber */
static const double E_P6 = 3.292826966;     /* Pass 6, all q */
static const double E_P5 = 1.049995;        /* Pass 5, q <= 160 only */

/* I(mu) = int_0^{2pi} sqrt(sinh^2 mu + sin^2 eta) d eta = 4 int_0^{pi/2}.
 * The integrand is increasing in eta on [0, pi/2]: lower/upper Riemann sums. */
#define NQ 16384
static double SL2[NQ], SU2[NQ], WLO, WHI;
static void quad_init(void)
{
  int j;
  for (j = 0; j < NQ; j++) {
    double el = dn1(dn1((double)j * PI.lo) / (2.0 * NQ));
    double eh = up1(up1((double)(j + 1) * PI.hi) / (2.0 * NQ));
    double sl = el <= 0 ? 0.0 : dn4(sin(el)), su;
    if (sl < 0) sl = 0;
    if (eh > 1.5707963) su = 1.0; else { su = up4(sin(eh)); if (su > 1.0) su = 1.0; }
    SL2[j] = dn1(sl * sl); SU2[j] = up1(su * su);
  }
  WLO = dn1(dn1(4.0 * PI.lo) / (2.0 * NQ));
  WHI = up1(up1(4.0 * PI.hi) / (2.0 * NQ));
}
static double I_lo(double mu)
{
  double s = mu <= 0 ? 0.0 : dn4(sinh(mu)), s2, sum = 0.0; int j;
  if (s < 0) s = 0;
  s2 = dn1(s * s);
  for (j = 0; j < NQ; j++) sum = dn1(sum + dn1(sqrt(dn1(s2 + SL2[j]))));
  return dn1(sum * WLO);
}
static double I_hi(double mu)
{
  double s = up4(sinh(mu)), s2 = up1(s * s), sum = 0.0; int j;
  for (j = 0; j < NQ; j++) sum = up1(sum + up1(sqrt(up1(s2 + SU2[j]))));
  return up1(sum * WHI);
}
/* rigorous upper bound of alpha (mu1, mu2 exact doubles) */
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
  PI.lo = MPI_D; PI.hi = up1(MPI_D);
  quad_init();
  printf("pass10_wpp_obstruction_cert: NQ=%d, tau_TP<=%.9f\n", NQ, TAU_TP);

  /* P1 */
  I1l = I_lo(0.5); I1h = I_hi(0.5); I2l = I_lo(1.5); I2h = I_hi(1.5);
  printf("P1 I(0.5) in [%.9f, %.9f]  I(1.5) in [%.9f, %.9f]\n", lo9(I1l), hi9(I1h), lo9(I2l), hi9(I2h));
  if (!(I1l <= I1h && I2l <= I2h)) nfail++;

  /* P2 */
  a = alpha_hi(0.5, 1.5, 0.25, 0.0);
  printf("P2 for ALL tau>=1/4, E_row>=0: alpha(0.5,1.5) <= %.9f  %s\n", hi9(a), a < 0 ? "(< 0: W'' gives no R_tail)" : "(not negative)");
  if (!(a < 0)) nfail++;
  {
    iv r = divp(mk(I1l, I1h), mul(pt(2.0), mk(I2l, I2h)));
    printf("P2 alpha>0 even at E_row=0 needs tau < I(0.5)/(2 I(1.5)) <= %.9f  (radial tau >= 0.25 always)\n", hi9(r.hi));
    if (!(r.hi < 0.25)) nfail++;
  }
  printf("P2 alpha <= %.9f at Pass 9 inputs (tau_TP, E_row=%.9f)\n", hi9(alpha_hi(0.5, 1.5, TAU_TP, E_P6)), E_P6);
  printf("P2 alpha <= %.9f at tau=0, E_row=%.9f (corrected side of Pass 9 line)\n", hi9(alpha_hi(0.5, 1.5, 0.0, E_P6)), E_P6);
  printf("P2 alpha <= %.9f at mission targets (tau=0.25, E_row=1.5)\n", hi9(alpha_hi(0.5, 1.5, 0.25, 1.5)));
  printf("P2 alpha <= %.9f at (tau=0.25, E_row=0) [best conceivable]\n", hi9(alpha_hi(0.5, 1.5, 0.25, 0.0)));

  /* P3: region map */
  for (i = 0; i < 6; i++) {
    double m1 = MU1[i], step = 1.0 / 4096.0, m2, imp = -1, ok5 = -1, ok6 = -1;
    for (m2 = m1 + step; m2 <= m1 + 4.0; m2 += step) {
      if (alpha_lo(m1, m2, TAU_TP, E_P5) > 0) ok5 = m2;
      if (alpha_lo(m1, m2, TAU_TP, E_P6) > 0) ok6 = m2;
      if (alpha_hi(m1, m2, 0.25, 0.0) < 0) { imp = m2; break; }
    }
    /* alpha_hi(.,.,1/4,0) is decreasing in mu2 (I increasing): certify by monotonicity
       of I(mu2) in mu2, so alpha < 0 for all mu2 >= imp */
    printf("P3 mu1=%-4g W'' impossible for mu2>=%.6f (h>=%.6f); alpha>0 certified up to mu2=%.6f [tau_TP,E=1.05] and %.6f [tau_TP,E=3.29]\n",
           m1, imp, imp - m1, ok5, ok6);
    if (imp < 0) nfail++;
  }
  printf("nfail = %ld\n", nfail);
  return 0;
}
