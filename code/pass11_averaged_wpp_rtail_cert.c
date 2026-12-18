/* pass11_averaged_wpp_rtail_cert.c
 *
 * Pass 11: certified leading coefficient of the row averaged
 * Theorem W''_avg on confocal elliptic annuli, tested on (0.5, 1.5) and
 * (0.1, 1.0).
 *
 * Notation (focal distance 1): q = k^2/4, V(mu) = 2q cosh 2mu, rows b = alpha q,
 * c1 = 2cosh 2mu1, c2 = 2cosh 2mu2, I(mu) = int_0^{2pi} sqrt(sinh^2 mu + sin^2 eta),
 *   P(alpha)  = (1/2pi) int_{mu1}^{mu2} sqrt((2cosh 2mu - alpha)_+) dmu   (psi = k P),
 *   Aa(alpha) = (1/2pi) int_0^{2pi} sqrt((alpha - 2cos 2eta)_+) deta     (A = k Aa),
 * so Aa(-2) = 0, Aa(c1) = I(mu1)/pi, Aa(c2) = I(mu2)/pi, P(-2) = Delta/pi.
 *
 * Theorem W''_avg (PASS11 doc, Sections 2 to 4): swap the order of counting,
 * N = sum_n N_ang(beta_n); bound N_ang by A + E(regime) (Pass 5/6) and sum the
 * angular Weyl term over n by exact Euler Maclaurin against the decreasing
 * radial envelope G = psi + tau(b).  Leading order:
 *   W - N >= c_avg k - o(k),
 *   c_avg = I(mu2)/(2pi) - int_{-2}^{c2} tau(alpha) dAa(alpha) - L,
 *   L     = sum_r P(a_r) (E_r - E_{r-1})   (Abel sum over the Pass 6 regimes).
 * Radial input tau(alpha) = min(tau_O(alpha), tau_T):
 *   tau_O(alpha) = (1/4pi) ln((c2 - alpha)/(c1 - alpha)) for alpha < c1
 *     (modified Pruefer, elementary, CERTIFIED for every row with no turning point),
 *   tau_T = hypothesis H(tau_T): N_rad(b) <= psi(b) + tau_T for every row.
 *
 * Parts:
 *  Q1  enclosures of I(mu1), I(mu2), P at the regime breakpoints, L, and the
 *      identity checks Aa(c1) = I(mu1)/pi, P(-2) = Delta/pi.
 *  Q2  certified lower bound of c_avg at tau_T = 1/4, tau_TP and the certified
 *      Pass 9 tau*(h=1) (upper bound printed there, it is negative), together
 *      with the Pass 9 W'' alpha at the same inputs.
 *  Q3  certified threshold: largest tau_T on a 1e-6 grid with c_avg > 0, and a
 *      tau_T with c_avg < 0 certified, bracketing the radial target.
 *  Q4  envelope threshold k_e (psi + tau decreasing in b for k >= k_e).
 *
 * Build: gcc -std=c99 -ffp-contract=off -frounding-math -fno-fast-math
 *        -mno-fma -Wall -O0|-O2 pass11_averaged_wpp_rtail_cert.c -lm
 * ASSUMPTION: glibc sinh, cosh, sin, log, exp within 4 ulp (sqrt exact); every
 * libm result is widened by 4 ulp; +,*,/ results widened by 1 ulp.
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
static iv icosh_pos(iv a) { iv r; r.lo = dn4(cosh(a.lo)); r.hi = up4(cosh(a.hi)); if (r.lo < 1.0) r.lo = 1.0; return r; } /* a >= 0 */
static iv ilog(iv a) { iv r; r.lo = dn4(log(a.lo)); r.hi = up4(log(a.hi)); return r; }
static iv iexp(iv a) { iv r; r.lo = dn4(exp(a.lo)); r.hi = up4(exp(a.hi)); return r; }
static iv isqrt(iv a) { iv r; r.lo = sqrt(a.lo < 0 ? 0 : a.lo); r.hi = sqrt(a.hi); return r; }
static double lo9(double x) { return floor(dn1(x * 1e9)) / 1e9; }
static double hi9(double x) { return ceil(up1(x * 1e9)) / 1e9; }
#define MPI_D 3.14159265358979323846
static long nfail = 0;
static iv PI;
static const double TAU_TP = 0.255761394;      /* Pass 7, Weber thin ring limit (advisory at h=1) */
static const double TAU_STAR = 30.675772354;   /* Pass 9, certified radial tau*(h = 1) */
static const double E_P6 = 3.292826966;        /* Pass 6, all q, constant E_row used by W'' */
/* Pass 6 regime table (q >= 160; Pass 5 gives 1.049995410 <= every entry for q <= 160).
 * Regime r covers alpha in [A_BR[r], A_BR[r+1]); E = 0 for alpha <= -2. */
#define NR 5
static const double A_BR[NR] = { -2.0, 0.0, 1.75, 2.0, 2.25 };
static const double E_R[NR]  = { 2.874192327, 3.292826966, 3.287270635, 2.286207596, 1.154973783 };

/* ---- I(mu): increasing integrand on [0, pi/2], Riemann sums (as Pass 10) ---- */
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
/* Aa(alpha) = (2/pi) int_0^{pi/2} sqrt((alpha - 2 + 4 sin^2 eta)_+) deta; the
 * integrand is increasing in eta, the cell width is pi/(2NQ), so (2/pi) * width = 1/NQ. */
static double Aa_lo(double al)
{
  double sum = 0.0, t; int j;
  for (j = 0; j < NQ; j++) {
    t = dn1(dn1(al - 2.0) + dn1(4.0 * SL2[j]));
    if (t > 0) sum = dn1(sum + dn1(sqrt(t)));
  }
  return dn1(sum / NQ);
}
static double Aa_hi(double al)
{
  double sum = 0.0, t; int j;
  for (j = 0; j < NQ; j++) {
    t = up1(up1(al - 2.0) + up1(4.0 * SU2[j]));
    if (t > 0) sum = up1(sum + up1(sqrt(t)));
  }
  return up1(sum / NQ);
}
/* P(alpha): integrand increasing in mu; mu grid of NP cells on [mu1, mu2]. */
#define NP 20000
static iv P_enc(double mu1, double mu2, double al)
{
  double sl = 0.0, sh = 0.0; int i;
  iv h = sub(pt(mu2), pt(mu1)), w = divp(h, pt((double)NP));
  for (i = 0; i < NP; i++) {
    iv ma = add(pt(mu1), mul(pt((double)i), w)), mb = add(pt(mu1), mul(pt((double)(i + 1)), w));
    iv ca = sub(mul(pt(2.0), icosh_pos(mul(pt(2.0), ma))), pt(al));
    iv cb = sub(mul(pt(2.0), icosh_pos(mul(pt(2.0), mb))), pt(al));
    if (ca.lo > 0) sl = dn1(sl + dn1(sqrt(ca.lo)));
    if (cb.hi > 0) sh = up1(sh + up1(sqrt(cb.hi)));
  }
  /* note: mb of the last cell may exceed mu2 by rounding; upper side stays valid */
  {
    iv r = mk(sl, sh);
    r = mul(r, w);
    return divp(r, mul(pt(2.0), PI));
  }
}

/* ---- per annulus data ---- */
#define NA 4000
static double AL[NA + 1], AAL[NA + 1], AAH[NA + 1], TOL[NA + 1], TOH[NA + 1];
static iv I1, I2, C1, C2, LL, HH, DS;

/* tau_O(alpha) enclosure, +inf if alpha may reach c1 */
static void tauO(double al, double *lo, double *hi)
{
  iv num = sub(C2, pt(al)), den = sub(C1, pt(al)), r;
  if (!(den.lo > 0)) { *lo = 0.0; *hi = INFINITY; return; }
  r = divp(ilog(divp(num, den)), mul(pt(4.0), PI));
  *lo = r.lo < 0 ? 0.0 : r.lo; *hi = r.hi;
}
static void setup(double mu1, double mu2)
{
  int i; iv step;
  I1 = mk(I_lo(mu1), I_hi(mu1)); I2 = mk(I_lo(mu2), I_hi(mu2));
  C1 = mul(pt(2.0), icosh_pos(mul(pt(2.0), pt(mu1))));
  C2 = mul(pt(2.0), icosh_pos(mul(pt(2.0), pt(mu2))));
  DS = sub(isinh(pt(mu2)), isinh(pt(mu1)));
  HH = sub(pt(mu2), pt(mu1));
  /* grid -2 = AL[0] < ... < AL[NA] = c2 upper (doubles, increasing) */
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
  AAL[0] = 0.0; AAH[0] = 0.0;  /* exact: alpha - 2cos2eta <= 0 at alpha = -2 */
  /* L = sum_r P(a_r) (E_r - E_{r-1}), E_{-1} = 0 */
  {
    iv acc = pt(0.0); double eprev = 0.0;
    for (i = 0; i < NR; i++) {
      iv d = sub(pt(E_R[i]), pt(eprev)), p = P_enc(mu1, mu2, A_BR[i]);
      acc = add(acc, mul(p, d));
      if (i == 0) {
        iv ex = divp(DS, PI);
        printf("Q1 P(-2) in [%.9f, %.9f]  Delta/pi in [%.9f, %.9f]\n", lo9(p.lo), hi9(p.hi), lo9(ex.lo), hi9(ex.hi));
        if (p.hi < ex.lo || ex.hi < p.lo) nfail++;
      } else
        printf("Q1 P(%g) in [%.9f, %.9f]\n", A_BR[i], lo9(p.lo), hi9(p.hi));
      eprev = E_R[i];
    }
    LL = acc;
  }
}
/* enclosure of int_{-2}^{c2} min(tau_O, tau_T) dAa.  tau = min(tau_O, tau_T) is
 * nondecreasing in alpha and Aa is nondecreasing with Aa(-2) = 0, so with grid
 * values t_i (running max of the upper value at alpha_i) the Stieltjes upper sum
 *   U = sum_{i<NA} t_{i+1} (A_{i+1} - A_i) = t_NA A_NA - sum_{0<i<NA} A_i (t_{i+1} - t_i)
 * dominates the integral (alpha_NA >= c2, tau >= 0); in the Abel form every
 * increment t_{i+1} - t_i is >= 0, so A_NA -> Aa_hi and A_i -> Aa_lo keep it upper.
 * Lower: s_i = running max of the lower value at alpha_i, cells i < M = NA - 1
 * (alpha_M < c2):  sum s_i (A_{i+1} - A_i) = s_{M-1} A_M - sum_{0<i<M} A_i (s_i - s_{i-1}). */
static iv tau_int(double tT)
{
  double up, lo, t, tprev, sp; int i;
  /* upper */
  tprev = TOH[1] < tT ? TOH[1] : tT;
  up = 0.0;
  for (i = 1; i < NA; i++) {
    t = TOH[i + 1] < tT ? TOH[i + 1] : tT;
    if (t < tprev) t = tprev;
    up = dn1(up + dn1(AAL[i] * dn1(t - tprev)));
    tprev = t;
  }
  up = up1(up1(tprev * AAH[NA]) - up);
  /* lower */
  sp = TOL[0] < tT ? TOL[0] : tT;
  lo = 0.0;
  for (i = 1; i < NA - 1; i++) {
    t = TOL[i] < tT ? TOL[i] : tT;
    if (t < sp) t = sp;
    lo = up1(lo + up1(AAH[i] * up1(t - sp)));
    sp = t;
  }
  lo = dn1(dn1(sp * AAL[NA - 1]) - lo);
  if (lo < 0) lo = 0;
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
  printf("== annulus (mu1, mu2) = (%g, %g) ==\n", mu1, mu2);
  setup(mu1, mu2);
  printf("Q1 I(mu1) in [%.9f, %.9f]  I(mu2) in [%.9f, %.9f]\n", lo9(I1.lo), hi9(I1.hi), lo9(I2.lo), hi9(I2.hi));
  {
    double al = C1.lo, a1l = Aa_lo(al), a1h = Aa_hi(C1.hi);
    iv ex = divp(I1, PI);
    printf("Q1 Aa(c1) in [%.9f, %.9f]  I(mu1)/pi in [%.9f, %.9f]\n", lo9(a1l), hi9(a1h), lo9(ex.lo), hi9(ex.hi));
    if (a1h < ex.lo || ex.hi < a1l) nfail++;
    if (!(AAH[NA] >= divp(I2, PI).lo && AAL[NA] <= divp(I2, PI).hi)) nfail++;
  }
  printf("Q1 L (regime weighted angular loss) in [%.9f, %.9f]; constant E_row would give E*Delta/pi <= %.9f\n",
         lo9(LL.lo), hi9(LL.hi), hi9(divp(mul(pt(E_P6), DS), PI).hi));
  {
    iv t4 = tau_int(0.25), r4 = divp(I2, mul(pt(4.0), PI));
    printf("Q1 int min(tau_O, 1/4) dAa in [%.9f, %.9f]  vs pure Maslov int (1/4) dAa = I(mu2)/(4pi) in [%.9f, %.9f]\n",
           lo9(t4.lo), hi9(t4.hi), lo9(r4.lo), hi9(r4.hi));
    if (t4.hi > r4.hi) nfail++;   /* min(tau_O, 1/4) <= 1/4 must show */
  }
  /* Q2 */
  c = c_avg(0.25);
  printf("Q2 c_avg(tau_T=1/4)    in [%.9f, %.9f]  %s\n", lo9(c.lo), hi9(c.hi), c.lo > 0 ? "POSITIVE (certified)" : "not certified positive");
  c = c_avg(TAU_TP);
  printf("Q2 c_avg(tau_T=tau_TP) in [%.9f, %.9f]  %s\n", lo9(c.lo), hi9(c.hi), c.lo > 0 ? "POSITIVE (certified)" : "not certified positive");
  c = c_avg(TAU_STAR);
  printf("Q2 c_avg(tau_T=tau*(h=1)=%.9f) <= %.9f  %s\n", TAU_STAR, hi9(c.hi), c.hi < 0 ? "NEGATIVE (certified obstruction)" : "sign open");
  w = divp(sub(sub(mul(pt(0.5), I1), mul(pt(0.25), I2)), mul(pt(E_P6), DS)), PI);
  printf("Q2 for comparison Pass 9 W'' alpha(tau=1/4, E_row=%.9f) <= %.9f\n", E_P6, hi9(w.hi));
  /* Q3: thresholds; c_avg is nonincreasing in tau_T */
  tok = -1; tbad = -1;
  for (tl = 0.0; tl <= 4.0; tl += 1.0 / 64) {
    if (c_avg(tl).lo > 0) tok = tl;
    if (c_avg(tl).hi < 0) { tbad = tl; break; }
  }
  if (tok >= 0) {
    double a = tok, b = tbad > 0 ? tbad : 4.0;
    while (b - a > 1e-6) {
      double m = 0.5 * (a + b);
      if (c_avg(m).lo > 0) a = m; else b = m;
    }
    tok = a;
    th = tbad;
    if (th > 0) printf("Q3 c_avg > 0 certified for every tau_T <= %.6f; c_avg < 0 certified at tau_T = %.6f\n", tok, th);
    else printf("Q3 c_avg > 0 certified for every tau_T <= %.6f (no sign change found up to 4)\n", tok);
    if (tok < 0.25) printf("Q3 NOTE: the Langer value 1/4 is NOT inside the positive range\n");
  } else {
    printf("Q3 c_avg > 0 not certified even at tau_T = 0\n");
    tok = 0;
  }
  /* Q4: psi + tau_O decreasing in b once k >= (e^{4 pi tau_T} - 1)/(h sqrt(c2 - c1)), tau_T = 1/4 */
  {
    iv e = sub(iexp(mul(pt(4.0 * 0.25), PI)), pt(1.0));
    iv ke = divp(e, mul(HH, isqrt(sub(C2, C1))));
    printf("Q4 envelope threshold at tau_T = 1/4: k_e <= %.9f\n", hi9(ke.hi));
  }
}

int main(void)
{
  PI.lo = MPI_D; PI.hi = up1(MPI_D);
  quad_init();
  printf("pass11_averaged_wpp_rtail_cert: NQ=%d NP=%d NA=%d tau_TP=%.9f tau*(h=1)=%.9f\n", NQ, NP, NA, TAU_TP, TAU_STAR);
  run(0.5, 1.5);
  run(0.1, 1.0);
  printf("nfail = %ld\n", nfail);
  return 0;
}
