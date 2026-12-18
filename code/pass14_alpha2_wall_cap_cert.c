/* pass14_box_langer_tail_cert.c  (Pass 14, Goal 1)
 *
 * CONTINUOUS 2D version of the Pass 13 tail certificate.  Input: boxes
 *   mu1 in [m1lo, m1hi],  h = mu2 - mu1 in [hlo, hhi]
 * (command line: quadruples m1lo m1hi hlo hhi).  Every shape quantity of Pass 13
 * is replaced by an enclosure valid for EVERY shape in the box:
 *   I2 = [I_lo(m1lo + hlo), I_hi(m1hi + hhi)]          (I increasing in mu)
 *   c1 = 2cosh2[m1lo, m1hi], c2 = 2cosh2[m2lo, m2hi], m2lo = m1lo + hlo, m2hi = m1hi + hhi
 *   Delta = sinh[m2lo, m2hi] - sinh[m1lo, m1hi],   h = [hlo, hhi]
 *   P(alpha) in [P on [m1hi, m2lo] lower sum, P on [m1lo, m2hi] upper sum]
 *     (integrand sqrt((2cosh2mu - alpha)_+) >= 0, every shape interval
 *      [mu1, mu2] contains [m1hi, m2lo] and lies in [m1lo, m2hi]).
 *   tau_O(alpha) = log((c2-alpha)/(c1-alpha))/(4pi) with interval c1, c2; for
 *     alpha inside [c2lo, c2hi] the lower end is 0.
 *   Langer: phi is enclosed on x* in [x0, m2hi] and x in [m1lo, m2hi], a superset
 *     of every shape's (x*, x) range; delta and Zmax are sups over it.
 *   The Abel lower Stieltjes sum of int min(tau_O, tau) dAa stops below c2lo.
 * Every Part R routine of Pass 12/13 (b_enc, tauOp, grid, mid_tv, compute) already
 * takes c1, c2 as intervals and uses the conservative end; it is unchanged.
 * A CERTIFIED line therefore means: for EVERY (mu1, mu2) with mu1 in [m1lo, m1hi],
 * mu2 - mu1 in [hlo, hhi]:  W - N >= c' k - R1 k^(1/3) - R0 > 0 for every k >= K*.
 * It is a statement for k >= K* only (finite R_tail uniform on the box).
 *
 * Pass 13 header follows.
 *
pass13_langer_2d_shape_map_cert.c  (Pass 13, Goal 2)
 *
 * Shape map of the Pass 12 certificate.  Every certification routine below the
 * driver is the Pass 12 code (pass12_sharp_radial_turning_rtail_cert.c) unchanged,
 * except that a Langer run with failed boxes now sets LBAD (and that x* cutoff is
 * rejected) instead of incrementing the global failure count.  E_R / A_BR is the
 * Pass 6 angular regime table: it depends on q only, not on the shape.
 *
 * For each shape (mu1, mu2) given on the command line (pairs), the driver
 *  1. runs setup (Q1: P(-2) must match Delta/pi), and finds by bisection the
 *     largest t_c on the 1/64 grid scan with c_avg(t) > 0 certified (as Q3);
 *  2. scans the Langer cutoff x0 = j/64 DOWNWARD from the largest x0 with
 *     tau_O(2cosh 2x0) <= t_c and mu2 - x0 <= 2 (the |t| <= 2 box condition),
 *     and accepts the first x0 with no failed box and
 *     tau_O(alpha_min) <= tau* := tau_T(65) (exactly the Pass 12 condition);
 *     with the first argument "cap" (Pass 14 wall mode), if no x0 passes it
 *     takes the x0 minimising tau* := max(tau_T(65), tau_O(alpha_min)) <= t_c:
 *     Langer rows have error <= tau_T <= tau*, rows below alpha_min have
 *     error <= tau_O(alpha) <= tau_O(alpha_min) <= tau* (tau_O increasing);
 *  3. with that tau*, requires c_avg(tau*) > 0 and runs PART R exactly as Pass 12
 *     (K from 65, eta = 2^-m, m = 6..10, K P(alpha_T) + tau* >= 1).
 * One line per shape:
 *   MAP mu1 mu2 h x0 delta tau* c_avg_lo K* c' R1 R0 status
 * status CERTIFIED means: W - N >= c' k - R1 k^(1/3) - R0 > 0 for every k >= K*,
 * i.e. a finite R_tail at that shape.  POINTWISE: each line is one exact shape.
 *
 * Original Pass 12 header follows.
 *
 pass12_sharp_radial_turning_rtail_cert.c  (Pass 12)
 *
 * Dirichlet Polya conjecture on confocal elliptic annuli, focal half distance 1,
 * q = k^2/4, lambda = k/2, c_i = 2 cosh 2 mu_i, rows b = alpha q, W = k^2 S/8.
 *
 * ROOT CAUSE OF tau*(h=1) = 30.68 (Pass 8/9): that constant is a sup over q of a
 * chord bound plus a Langer frame shear taken from a LINEAR chord model of the
 * exponential potential; it grows like sqrt(q) h^(5/2) and is meaningless at h = 1.
 *
 * PART L (sharp radial turning constant).  For a turning point x* (2cosh2x* = alpha)
 * write f = 2cosh2x - 2cosh2x*, zeta zeta'^2 = f, zeta(x*) = 0.  The radial equation
 * y'' + lambda^2 f y = 0 becomes W_zz + (lambda^2 zeta - phi) W = 0 with
 * phi = S/(2 zeta'^2), S = {zeta, x} = z3/z1 - (3/2)(z2/z1)^2 (Schwarzian).
 * With delta = max(0, -inf phi) Sturm comparison with the shifted Airy model gives
 *   N_rad(alpha q) <= k P(alpha) + tau_T(k),
 *   tau_T(k) = tau_TP + delta sqrt(Zmax + delta/lambda^2) / (pi lambda),
 * tau_TP = 0.255761394 >= tau_V = 0.089095536 (Pass 7 Airy constants).  phi is
 * enclosed on boxes (x* cell) x (x cell) of side 1/128 through the regular
 * representation zeta = t P(t), t = x - x*, P = Lambda^(2/3),
 * Lambda^(j)(t) = 3 int_0^1 u^(2+2j) G^(j)(t u^2) du, G = sqrt(g), g = f/t
 * (power series, 40 terms, tail <= 1e-18 A, |s| <= 2).  tau_T is decreasing in k,
 * so tau* := tau_T(65) is valid for every k >= 65 (Pass 5 covers k <= 64).
 *
 * PART C.  c_avg(tau*) = I2/(2pi) - int min(tau_O, tau*) dAa - L  (Pass 11).
 *
 * PART R (finite R_tail on (0.5, 1.5)).  Euler Maclaurin on H = k Aa o G^(-1),
 * G = kP + tau, H' = -F, F = k a/(k b - tau'), a = Aa', b = -P', gives for k >= K
 *   W - N >= (c_avg(tau*) - c_z) k - (R1a + R1b) k^(1/3) - R0,
 * R0 = (mid + jump)/8 + St.  Every constant is evaluated at K and is monotone in k,
 * K* is the smallest K found with a positive bound.  a by AGM (directed), b by
 * Riemann sums of the monotone integrand 1/sqrt((alpha+v^2)^2-4).
 *
 * PART O ((0.1, 1.0), information).  tau_O(2) and c_avg with tau = tau_O below
 * alpha = 2 and tau = 1/4 above (upper bound, lower Abel Stieltjes sum).
 *
 * Build: gcc -std=c99 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma
 *        -Wall -O0|-O2 pass12_sharp_radial_turning_rtail_cert.c -lm
 * ASSUMPTION: glibc sinh, cosh, sin, log, exp within 4 ulp (sqrt correctly rounded);
 * every libm result is widened by 4 ulp, sqrt and +,*,/ results by 1 ulp.
 */
#include <stdio.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>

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
static iv isqrt(iv a) { iv r; r.lo = a.lo > 0 ? dn1(sqrt(a.lo)) : 0.0; if (r.lo < 0) r.lo = 0.0; r.hi = up1(sqrt(a.hi)); return r; }
static double lo9(double x) { return floor(dn1(x * 1e9)) / 1e9; }
static double hi9(double x) { return ceil(up1(x * 1e9)) / 1e9; }
#define MPI_D 3.14159265358979323846
static long nfail = 0;
static int LBAD = 0;
static int CAP = 0;
static iv PI;
static const double TAU_TP = 0.255761394;      /* Pass 7, Airy turning constant */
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

/* Pass 14: P over a box of shapes */
static double M1L, M1H, M2L, M2H;
static iv P_box(double al)
{
  return mk(P_enc(M1H, M2L, al).lo, P_enc(M1L, M2H, al).hi);
}
static int NLOW;  /* Pass 14: lower Abel sum uses cells i < NLOW, AL[NLOW] < c2lo */

/* ---- per annulus data ---- */
#define NA 4000
static double AL[NA + 1], AAL[NA + 1], AAH[NA + 1], TOL[NA + 1], TOH[NA + 1];
static iv I1, I2, C1, C2, LL, HH, DS;

/* tau_O(alpha) enclosure, +inf if alpha may reach c1 */
static void tauO(double al, double *lo, double *hi)
{
  iv num = sub(C2, pt(al)), den = sub(C1, pt(al)), r;
  if (!(den.lo > 0)) { *lo = 0.0; *hi = INFINITY; return; }
  if (!(num.hi > 0)) { *lo = 0.0; *hi = 0.0; return; }   /* Pass 14: alpha >= c2 for every shape */
  if (!(num.lo > 0)) num.lo = 1e-300;                    /* Pass 14: lower end clamps to 0 below */
  r = divp(ilog(divp(num, den)), mul(pt(4.0), PI));
  *lo = r.lo < 0 ? 0.0 : r.lo; *hi = r.hi;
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
  NLOW = NA - 1;
  while (NLOW > 1 && !(AL[NLOW] < C2.lo)) NLOW--;
  /* L = sum_r P(a_r) (E_r - E_{r-1}), E_{-1} = 0 */
  {
    iv acc = pt(0.0); double eprev = 0.0;
    for (i = 0; i < NR; i++) {
      iv d = sub(pt(E_R[i]), pt(eprev)), p = P_box(A_BR[i]);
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
  for (i = 1; i < NLOW; i++) {
    t = TOL[i] < tT ? TOL[i] : tT;
    if (t < sp) t = sp;
    lo = up1(lo + up1(AAH[i] * up1(t - sp)));
    sp = t;
  }
  lo = dn1(dn1(sp * AAL[NLOW]) - lo);
  if (lo < 0) lo = 0;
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
static iv isq(iv a)
{
  iv r;
  if (a.lo >= 0) { r.lo = dn1(a.lo * a.lo); r.hi = up1(a.hi * a.hi); }
  else if (a.hi <= 0) { r.lo = dn1(a.hi * a.hi); r.hi = up1(a.lo * a.lo); }
  else { double m = -a.lo > a.hi ? -a.lo : a.hi; r.lo = 0.0; r.hi = up1(m * m); }
  return r;
}
static void langer_init(void)
{
  int i, j, e;
  TWO3 = mk(dn1(2.0 / 3.0), up1(2.0 / 3.0));
  M13 = mk(dn1(-1.0 / 3.0), up1(-1.0 / 3.0));
  THIRD = mk(dn1(1.0 / 3.0), up1(1.0 / 3.0));
  FOUR9 = mk(dn1(4.0 / 9.0), up1(4.0 / 9.0));
  for (j = 0; j < 4; j++)
    for (i = 0; i < NU; i++) {
      iv pa = pt(1.0), pb = pt(1.0);
      for (e = 0; e < 3 + 2 * j; e++) { pa = mul(pa, pt((double)i / NU)); pb = mul(pb, pt((double)(i + 1) / NU)); }
      WU[j][i] = divp(sub(pb, pa), pt((double)(3 + 2 * j)));
      if (WU[j][i].lo < 0) WU[j][i].lo = 0.0;
    }
}
static iv horner(const iv *d, iv s, double tail)
{
  int n; iv r = d[NT - 1];
  for (n = NT - 2; n >= 0; n--) r = add(mul(r, s), d[n]);
  return add(r, mk(-tail, tail));
}
/* boxes: x* in [xs0, mu2] (cells 1/NCELL), x in [mu1, mu2]; returns delta = max(0, -inf phi) */
static void langer(double mu1, double mu2, double xs0, double *delta, double *zmax, double *phimax, long *nbox)
{
  int nxs = 0, nx, ix, jx, i, j, n, m, bad = 0;
  iv h = sub(pt(mu2), pt(mu1)), wx, cm[NT + 4], d[4][NT];
  double minphi = INFINITY, zm = -INFINITY, pm = -INFINITY;
  nx = (int)ceil(h.hi * NCELL - 1e-9); if (nx < 1) nx = 1;
  wx = divp(h, pt((double)nx));
  while (xs0 + (double)nxs / NCELL < mu2) nxs++;
  *nbox = 0;
  for (ix = 0; ix < nxs; ix++) {
    iv X = mk(xs0 + (double)ix / NCELL, xs0 + (double)(ix + 1) / NCELL);
    iv A = mul(pt(2.0), icosh_pos(mul(pt(2.0), X))), B = mul(pt(2.0), isinh(mul(pt(2.0), X))), wp = pt(1.0);
    double tail = up1(1e-18 * A.hi);
    for (m = 1; m < NT + 4; m++) { wp = divp(mul(wp, pt(2.0)), pt((double)m)); cm[m] = mul(wp, (m % 2) ? B : A); }
    for (j = 0; j < 4; j++)
      for (n = 0; n < NT; n++) {
        double pr = 1.0; int l;
        for (l = 1; l <= j; l++) pr *= (double)(n + l);
        d[j][n] = mul(cm[n + 1 + j], pt(pr));
      }
    for (jx = 0; jx < nx; jx++) {
      double xa = add(pt(mu1), mul(pt((double)jx), wx)).lo, xb = add(pt(mu1), mul(pt((double)(jx + 1)), wx)).hi;
      iv T = mk(dn1(xa - X.hi), up1(xb - X.lo)), L[4], P, P1, P2, P3, Lm13, Lm43, Lm73, ze, z1, z2, z3, S, phi, r2;
      if (T.lo < -2.0 || T.hi > 2.0) { bad++; continue; }
      for (j = 0; j < 4; j++) L[j] = pt(0.0);
      for (i = 0; i < NU; i++) {
        iv s = mul(T, mk((double)(i * i) / (NU * NU), (double)((i + 1) * (i + 1)) / (NU * NU)));
        iv g0 = horner(d[0], s, tail), g1 = horner(d[1], s, tail), g2 = horner(d[2], s, tail), g3 = horner(d[3], s, tail);
        iv G0, G1, G2, G3, tG;
        if (!(g0.lo > 0)) { bad++; break; }
        G0 = isqrt(g0); tG = mul(pt(2.0), G0);
        G1 = divp(g1, tG);
        G2 = divp(sub(g2, mul(pt(2.0), isq(G1))), tG);
        G3 = divp(sub(g3, mul(pt(6.0), mul(G1, G2))), tG);
        L[0] = add(L[0], mul(G0, WU[0][i])); L[1] = add(L[1], mul(G1, WU[1][i]));
        L[2] = add(L[2], mul(G2, WU[2][i])); L[3] = add(L[3], mul(G3, WU[3][i]));
      }
      for (j = 0; j < 4; j++) L[j] = mul(pt(3.0), L[j]);
      if (!(L[0].lo > 0)) { bad++; continue; }
      P = iexp(mul(TWO3, ilog(L[0])));
      Lm13 = iexp(mul(M13, ilog(L[0]))); Lm43 = divp(Lm13, L[0]); Lm73 = divp(Lm43, L[0]);
      P1 = mul(TWO3, mul(Lm13, L[1]));
      P2 = mul(TWO3, sub(mul(Lm13, L[2]), mul(THIRD, mul(Lm43, isq(L[1])))));
      P3 = mul(TWO3, add(sub(mul(Lm13, L[3]), mul(Lm43, mul(L[1], L[2]))), mul(FOUR9, mul(Lm73, mul(isq(L[1]), L[1])))));
      ze = mul(T, P); z1 = add(P, mul(T, P1)); z2 = add(mul(pt(2.0), P1), mul(T, P2)); z3 = add(mul(pt(3.0), P2), mul(T, P3));
      if (!(z1.lo > 0)) { bad++; continue; }
      { /* sanity: zeta zeta'^2 must meet f = t g(t) */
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
  LBAD = bad;  /* Pass 13: a candidate x* cutoff with failed boxes is rejected */
  *delta = minphi < 0 ? -minphi : 0.0;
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
  for (i = 0; i < 40; i++) { double a = dn1(x + y) * 0.5, g = dn1(sqrt(dn1(x * y))); x = a; y = g; }
  return x < y ? x : y;
}
static double agm_hi(double x, double y)
{
  int i;
  for (i = 0; i < 40; i++) { double a = up1(x + y) * 0.5, g = up1(sqrt(up1(x * y))); x = a; y = g; }
  return x > y ? x : y;
}
/* a = Aa'(alpha), alpha != 2, alpha >= -2 */
static double a_lo(double al)
{
  if (al > 2.0) {
    double r = up1(sqrt(up1(up1(al - 2.0) / dn1(al + 2.0)))), s = up1(sqrt(up1(al + 2.0)));
    if (r > 1.0) r = 1.0;
    return dn1(1.0 / up1(up1(2.0 * s) * agm_hi(1.0, r)));
  } else {
    double y = up1(sqrt(up1(2.0 - al))) * 0.5;
    if (y > 1.0) y = 1.0;
    return dn1(1.0 / up1(4.0 * agm_hi(1.0, y)));
  }
}
static double a_hi(double al)
{
  if (al > 2.0) {
    double r = dn1(sqrt(dn1(dn1(al - 2.0) / up1(al + 2.0)))), s = dn1(sqrt(dn1(al + 2.0)));
    return up1(1.0 / dn1(dn1(2.0 * s) * agm_lo(1.0, r)));
  } else {
    double y = dn1(sqrt(dn1(2.0 - al))) * 0.5;
    if (y > 1.0) y = 1.0;
    return up1(1.0 / dn1(4.0 * agm_lo(1.0, y)));
  }
}
/* 1/sqrt((al+v^2)^2-4): decreasing in v >= 0 and in al (al + v^2 > 2) */
static double fb(double al, double v, int up)
{
  if (up) {
    double x = dn1(al + dn1(v * v)), dd = dn1(dn1(x - 2.0) * dn1(x + 2.0));
    if (!(dd > 0)) return INFINITY;
    return up1(1.0 / dn1(sqrt(dd)));
  } else {
    double x = up1(al + up1(v * v)), dd = up1(up1(x - 2.0) * up1(x + 2.0));
    return dn1(1.0 / up1(sqrt(dd)));
  }
}
#define NB 4000
/* b = -P'(alpha) = (1/4pi) int_{v1}^{v2} dv / sqrt((alpha+v^2)^2-4), v1 = sqrt((c1-alpha)_+), v2 = sqrt(c2-alpha) */
static iv b_enc(double al)
{
  iv d1 = sub(C1, pt(al)), v1, v2 = isqrt(sub(C2, pt(al)));
  double su = 0.0, sl = 0.0, a, b, prev; int i;
  if (d1.hi <= 0) v1 = pt(0.0); else v1 = isqrt(mk(d1.lo > 0 ? d1.lo : 0.0, d1.hi));
  a = v1.lo; b = v2.hi; prev = a;
  for (i = 0; i < NB; i++) {
    double nx = (i == NB - 1) ? b : a + (b - a) * (double)(i + 1) / NB;
    if (nx < prev) nx = prev;
    su = up1(su + up1(fb(al, prev, 1) * up1(nx - prev)));
    prev = nx;
  }
  a = v1.hi; b = v2.lo; prev = a;
  if (b > a)
    for (i = 0; i < NB; i++) {
      double nx = (i == NB - 1) ? b : a + (b - a) * (double)(i + 1) / NB;
      if (nx < prev) nx = prev;
      sl = dn1(sl + dn1(fb(al, nx, 0) * dn1(nx - prev)));
      prev = nx;
    }
  return mk(dn1(sl / up1(4.0 * PI.hi)), up1(su / dn1(4.0 * PI.lo)));
}
static iv tauOp(double al)
{
  iv d1 = sub(C1, pt(al)), d2 = sub(C2, pt(al)), r;
  if (!(d1.lo > 0)) return mk(0.0, INFINITY);
  r = divp(sub(divp(pt(1.0), d1), divp(pt(1.0), d2)), mul(pt(4.0), PI));
  if (r.lo < 0) r.lo = 0.0;
  return r;
}
#define NG 32768
static int ng;
static double GP[NG], GAL[NG], GAH[NG], GBL[NG], GBH[NG], GTL[NG], GTH[NG], GPL[NG], GPH[NG], BM, ST, CAVG, SQ2L, SQ2H;
static int ABOVE[NG];
static void gpush(double x) { if (ng >= NG || (ng > 0 && !(x > GP[ng - 1]))) { nfail++; return; } GP[ng++] = x; }
static double p2(int j) { return (j % 8 == 0) ? ldexp(1.0, -j / 8) : pow(2.0, -(double)j / 8.0); }
/* Pass 13: candidate points merged with c1 = [C1.lo, C1.hi] in increasing order;
 * points inside [C1.lo, C1.hi] are dropped, points above c1 stop at C2.lo - 1.
 * For C1.lo > 3 this is exactly the Pass 12 grid; it also allows c1 < 3. */
static int C1D;
static void gc(double x)
{
  if (!C1D && x >= C1.lo) {
    /* Pass 14 fix: extra nodes C1.lo - 2^-j (j = 4..14) below c1, so that some node
     * lies where tau_O > tau* even when a candidate point fell inside [C1.lo, C1.hi]
     * and was dropped.  Adding nodes only refines the partition (sound). */
    int jj;
    for (jj = 4; jj <= 14; jj++) { double y = C1.lo - ldexp(1.0, -jj); if (ng == 0 || y > GP[ng - 1]) gpush(y); }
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
    if (!(GBL[i] > 0)) nfail++;
  }
  BM = b_enc(C1.lo).hi;
}
static int idx_of(double x) { int i; for (i = 0; i < ng; i++) if (GP[i] == x) return i; return -1; }
/* TV bound of F = a/(b - tau'/K) over pieces [i0, i1]; 0 if D_min <= 0 */
static int mid_tv(double K, int i0, int i1, double *tv)
{
  int i;
  for (i = i0; i < i1; i++) {
    double supa = GAH[i] > GAH[i + 1] ? GAH[i] : GAH[i + 1];
    double ta = up1(GAH[i + 1] - GAL[i]), tb2 = up1(GAH[i] - GAL[i + 1]), TVa = ta > tb2 ? ta : tb2, TVb, bmin, tmax, TVt, D, term;
    if (TVa < 0) TVa = 0;
    if (GP[i + 1] <= C1.lo || GP[i] >= C1.hi) {
      double u1 = up1(GBH[i + 1] - GBL[i]), u2 = up1(GBH[i] - GBL[i + 1]);
      TVb = u1 > u2 ? u1 : u2; if (TVb < 0) TVb = 0;
    } else TVb = up1(up1(BM - GBL[i]) + up1(BM - GBL[i + 1]));
    bmin = GBL[i] < GBL[i + 1] ? GBL[i] : GBL[i + 1];
    if (ABOVE[i]) { tmax = 0.0; TVt = 0.0; }
    else if (GTH[i + 1] < TSTAR) { tmax = GPH[i + 1]; TVt = up1(GPH[i + 1] - GPL[i]); }
    else { tmax = GPH[i + 1]; TVt = up1(2.0 * GPH[i + 1]); }
    D = dn1(bmin - up1(tmax / K));
    if (!(D > 0)) return 0;
    term = up1(up1(up1(supa * up1(TVb + up1(TVt / K))) / dn1(D * D)) + up1(TVa / D));
    *tv = up1(*tv + term);
  }
  return 1;
}
typedef struct { int ok; double mid, jump, cz0, Rz, D0, R1a, R1b, eps0, eps1, R0, R1, cp, f; } RC;
static double CZ0[16];
static RC compute(double K, int m, int iT)
{
  RC r; double eta = ldexp(1.0, -m), amax, base0, base1; int iL = idx_of(2.0 - eta), iR = idx_of(2.0 + eta), j, il, ir;
  iv l;
  r.ok = 1; r.mid = 0.0; r.Rz = INFINITY; r.D0 = 0.0;
  if (iL < 0 || iR < 0 || !mid_tv(K, 0, iL, &r.mid) || !mid_tv(K, iR, iT, &r.mid)) { r.ok = 0; return r; }
  r.jump = up1(GAH[0] / dn1(GBL[0] - up1(GPH[0] / K)));
  r.cz0 = CZ0[m];
  amax = GAH[iL] > GAH[iR] ? GAH[iL] : GAH[iR];
  for (j = 1; j <= 8; j++) {
    double D0 = (double)j / 8.0, xl = 2.0 - eta - D0, xr = 2.0 + eta + D0, den;
    for (il = iL; il > 0 && GP[il] > xl; il--) ;
    for (ir = iR; ir < ng - 1 && GP[ir] < xr; ir++) ;
    if (GP[il] > xl || GP[ir] < xr || !(GP[ir] < C1.lo)) continue;
    den = dn1(dn1(K * GBL[il]) - GPH[ir]);
    if (!(den > 0) || up1(1.0 / den) > D0) continue;
    r.Rz = up1(amax / dn1(GBL[il] - up1(GPH[ir] / K))); r.D0 = D0; break;
  }
  if (!(r.Rz < INFINITY)) r.ok = 0;
  /* cell 0 */
  base0 = up1(up1(up1(6.0 * PI.hi) * SQ2H) * up1(0.5 - TSTAR));
  l = iexp(mul(TWO3, ilog(pt(up1(base0 / K))))); r.eps0 = l.hi;
  if (!(TSTAR < 0.5) || r.eps0 > dn1(2.0 * SQ2L * HH.lo) || dn1(C2.lo - r.eps0) < C1.hi) r.ok = 0;
  r.R1a = up1(up1(0.5 * a_hi(dn1(C2.lo - r.eps0))) * iexp(mul(TWO3, ilog(pt(base0)))).hi);
  /* tail [alpha_T, alpha_1] */
  {
    double aT = GP[iT], sqT = isqrt(sub(mul(pt(aT), pt(aT)), pt(4.0))).lo;
    base1 = dn1(dn1(dn1(6.0 * PI.lo) * sqT) * dn1(1.0 - TSTAR));
    r.eps1 = iexp(mul(TWO3, ilog(pt(dn1(base1 / K))))).lo;
    r.R1b = up1(up1(up1(0.125 * a_hi(aT)) * up1(up1(4.0 * PI.hi) * SQ2H)) * iexp(mul(M13, ilog(pt(base1)))).hi);
    if (!(aT >= C1.hi)) r.ok = 0;
  }
  r.R1 = up1(r.R1a + r.R1b);
  r.R0 = up1(up1(up1(up1(r.mid + r.jump) / 8.0) + ST) + r.Rz);
  r.cp = dn1(CAVG - r.cz0);
  {
    double c3 = up1(cbrt(K)), c3l = dn1(cbrt(K));
    r.f = dn1(dn1(dn1(r.cp * K) - up1(r.R1 * up1(c3 + 4e-16 * c3))) - r.R0);
    if (!(r.cp > up1(r.R1 / dn1(3.0 * dn1(c3l * c3l))))) r.ok = 0;
  }
  return r;
}

/* ================= Pass 13 map driver ================= */
static long sfail_before;
static void run_map(double m1lo, double m1hi, double hlo, double hhi)
{
  double mu1, mu2;  /* Pass 14: mu1 = m1lo (x range low end), mu2 = m2hi (x, x* range high end) */
  double delta = 0, zmax = 0, phimax = 0, tT = INFINITY, tc = -1, tbad = -1, tl, x0 = -1, bx = -1;
  double bdelta = 0, bzmax = 0, cx0 = -1, ctT = 0, cdelta = 0, czmax = 0; long nbox; int j, jmax; iv c;
  const char *st = "NOT-CERTIFIED";
  double Kst = -1, cp = 0, R1 = 0, R0 = 0;
  sfail_before = nfail;
  printf("== box mu1 in [%.6f, %.6f], h in [%.6f, %.6f] ==\n", m1lo, m1hi, hlo, hhi);
  setup(m1lo, m1hi, hlo, hhi);
  mu1 = M1L; mu2 = M2H;
  MU1 = mu1; MU2 = mu2;
  for (tl = 0.0; tl <= 4.0; tl += 1.0 / 64) {
    if (c_avg(tl).lo > 0) tc = tl;
    if (c_avg(tl).hi < 0) { tbad = tl; break; }
  }
  if (tc >= 0) {
    double a = tc, b = tbad > 0 ? tbad : 4.0;
    while (b - a > 1e-6) { double m = 0.5 * (a + b); if (c_avg(m).lo > 0) a = m; else b = m; }
    tc = a;
  }
  printf("Q3 c_avg > 0 certified for every tau <= %.6f\n", tc);
  if (tc < TAU_TP) goto out;
  jmax = 0;
  for (j = 1; (double)j / 64 < M2L; j++) {
    double am = dn1(2.0 * icosh_pos(pt(2.0 * ((double)j / 64))).lo), lo, hi;
    tauO(am, &lo, &hi);
    if (hi <= tc) jmax = j; else break;
  }
  for (j = jmax; j >= 1; j--) {
    double xs0 = (double)j / 64, am, lo, hi, t;
    if (mu2 - xs0 > 2.0) break;
    LBAD = 0;
    langer(mu1, mu2, xs0, &delta, &zmax, &phimax, &nbox);
    if (LBAD) { printf("L  x0=%.6f: %d failed boxes, rejected\n", xs0, LBAD); continue; }
    t = tau_T(65.0, delta, zmax);
    am = dn1(2.0 * icosh_pos(pt(2.0 * xs0)).lo);
    tauO(am, &lo, &hi);
    printf("L  x0=%.6f boxes=%ld delta <= %.9f Zmax <= %.9f tau_T(65) <= %.9f tau_O(alpha_min) <= %.9f %s\n",
           xs0, nbox, hi9(delta), hi9(zmax), hi9(t), hi9(hi), hi <= t ? "ok" : "rows below not covered");
    if (hi <= t) { x0 = xs0; tT = t; bdelta = delta; bzmax = zmax; break; }
    /* CAP mode: rows alpha >= alpha_min have error <= tau_T(65) <= max(t, hi);
     * rows alpha < alpha_min have error <= tau_O(alpha) <= tau_O(alpha_min) <= hi
     * (tau_O increasing in alpha).  So tau* := max(t, hi) bounds every row. */
    if (CAP && hi <= tc && (cx0 < 0 || hi < ctT)) { cx0 = xs0; ctT = hi; cdelta = delta; czmax = zmax; }
  }
  if (x0 < 0 && CAP && cx0 >= 0) {
    printf("CAP x0=%.6f tau* := max(tau_T(65), tau_O(alpha_min)) <= %.9f <= t_c\n", cx0, hi9(ctT));
    x0 = cx0; tT = ctT; bdelta = cdelta; bzmax = czmax;
  }
  if (x0 < 0) goto out;
  bx = x0;
  TSTAR = tT;
  c = c_avg(tT); CAVG = c.lo;
  printf("Q2 c_avg(tau*) in [%.9f, %.9f]\n", lo9(c.lo), hi9(c.hi));
  if (!(c.lo > 0)) goto out;
  {
    int m, i, iT; double K; RC best; double Pl;
    iv s2 = isqrt(sub(mul(C2, C2), pt(4.0)));
    SQ2L = s2.lo; SQ2H = s2.hi;
    ST = 0.0;
    for (i = 0; i < NR; i++) {
      double dE = E_R[i] - (i ? E_R[i - 1] : 0.0), lo, hi;
      tauO(A_BR[i], &lo, &hi);
      if (hi > tT) hi = tT;
      if (dE > 0) ST = up1(ST + up1(dE * hi)); else ST = up1(ST + up1(-dE * up1(1.0 + hi)));
    }
    for (m = 6; m <= 10; m++) {
      double eta = ldexp(1.0, -m);
      CZ0[m] = up1(0.5 * up1(Aa_hi(2.0 + eta) - Aa_lo(2.0 - eta)));
    }
    ng = 0;
    grid_build();
    iT = ng - 1;
    Pl = P_box(GP[iT]).lo;
    best.ok = 0;
    for (K = 65.0; K <= 200000.0; K = K < 1000 ? K + 1.0 : ceil(K * 1.01)) {
      for (m = 6; m <= 10; m++) {
        RC r = compute(K, m, iT);
        if (r.ok && !(dn1(dn1(K * Pl) + tT) >= 1.0)) r.ok = 0;
        if (r.ok && r.f > 0) { best = r; break; }
      }
      if (best.ok) {
        Kst = K; cp = lo9(best.cp); R1 = hi9(best.R1); R0 = hi9(best.R0);
        printf("R  CERTIFIED: W - N >= %.9f k - %.9f k^(1/3) - %.9f > 0 for every k >= %.0f (eta = 2^-%d)\n", cp, R1, R0, K, m);
        break;
      }
    }
    if (best.ok && nfail == sfail_before) st = "CERTIFIED";
  }
out:
  if (nfail != sfail_before) st = "NOT-CERTIFIED(internal-check)";
  printf("BOX mu1=[%.6f,%.6f] h=[%.6f,%.6f] x0=%.6f delta=%.6f tau*=%.6f tc=%.6f K*=%.0f c'=%.6f R1=%.6f R0=%.6f %s\n",
         m1lo, m1hi, hlo, hhi, bx, hi9(bdelta), x0 < 0 ? -1.0 : hi9(tT), tc, Kst, cp, R1, R0, st);
  (void)bzmax;
}

int main(int argc, char **argv)
{
  int i;
  PI.lo = MPI_D; PI.hi = up1(MPI_D);
  quad_init();
  langer_init();
  printf("pass14_box_langer_tail_cert: NQ=%d NP=%d NA=%d NT=%d NU=%d NCELL=%d NB=%d tau_TP=%.9f\n", NQ, NP, NA, NT, NU, NCELL, NB, TAU_TP);
  if (argc > 1 && strcmp(argv[1], "cap") == 0) { CAP = 1; argv++; argc--; printf("CAP mode on\n"); }
  if (argc < 5 || (argc - 1) % 4 != 0) { printf("usage: %s [cap] m1lo m1hi hlo hhi [...]\n", argv[0]); return 1; }
  for (i = 1; i + 3 < argc; i += 4) {
    double a = atof(argv[i]), b = atof(argv[i + 1]), c = atof(argv[i + 2]), d = atof(argv[i + 3]);
    if (!(a > 0 && a <= b && c > 0 && c <= d)) { printf("bad box\n"); nfail++; continue; }
    run_map(a, b, c, d);
  }
  printf("nfail = %ld\n", nfail);
  return 0;
}
