/* pass18_thin_limit_fixed_mu1_cert.c
 *
 * Pass 18: thin confocal ring theorem with the INNER radius fixed.
 *
 * Pass 9 certified, for each tabulated OUTER radius mu2, every width
 * 0 < h <= delta_0(mu2) (rings (mu2 - h, mu2)).  That does not cover a fixed
 * inner radius mu1 = 0.5 with h -> 0+, because then mu2 = 0.5 + h is not
 * tabulated.  This file re-runs the Pass 9 machinery (same chord bound,
 * windowed Olver/Langer bound with referee repair R1, Theorem W (Pass 5),
 * Theorem W'' (Pass 9 repair R2), Lemma B with E_row = 3.292826966 for all q
 * (Pass 6)) on rings (mu1, mu1 + h) with mu1 in a box [ma, mb] and
 * 0 < h <= H.  Every constant is taken at the worst point of the box:
 *   ring:  sinh(2 mu) lower at 2 ma; sinh(2 mu), cosh(2 mu) upper at 2(mb + H)
 *   Theorem W: c_row(mu2) = c0 I(mu2)/cosh mu2 >= c0 I(ma)/cosh(mb + H)
 *          (I increasing), tanh and cosh at mb + hb
 *   Theorem W'': I(mu1) >= I(ma); I(mu2), J2(mu2) <= values at mb + H;
 *          sinh mu2 - sinh mu1 = int cosh <= sinh(mb + hb) - sinh(mb)
 * First cell (0, hmin]: with these box constants, h K_W(h) is nonincreasing
 * and h k0(h) nondecreasing in h, so k0 <= K_W at hmin covers every h <= hmin.
 * This is the honest h -> 0+ statement: all k, every h in (0, delta_0].
 *
 * Build: gcc -std=c99 -ffp-contract=off -frounding-math -fno-fast-math
 *        -mno-fma -Wall -O0|-O2 pass18_thin_limit_fixed_mu1_cert.c -lm
 * ASSUMPTION: glibc sinh, cosh, tanh, cbrt, sin are within 4 ulp (sqrt is
 * exact); every libm result is widened by 4 ulp.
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
static iv mul(iv a, iv b) { double p[4]; int i; iv r; p[0]=a.lo*b.lo; p[1]=a.lo*b.hi; p[2]=a.hi*b.lo; p[3]=a.hi*b.hi; r.lo=p[0]; r.hi=p[0]; for(i=1;i<4;i++){if(p[i]<r.lo)r.lo=p[i]; if(p[i]>r.hi)r.hi=p[i];} r.lo=dn1(r.lo); r.hi=up1(r.hi); return r; }
static iv divp(iv a, iv b) { iv inv; inv.lo = dn1(1.0 / b.hi); inv.hi = up1(1.0 / b.lo); return mul(a, inv); }
static iv isqrt(iv a) { iv r; r.lo = a.lo <= 0 ? 0.0 : dn1(sqrt(a.lo)); r.hi = up1(sqrt(a.hi)); return r; }
static iv icbrt(iv a) { iv r; r.lo = a.lo <= 0 ? 0.0 : dn4(cbrt(a.lo)); r.hi = up4(cbrt(a.hi)); return r; }
static iv isinh(iv a) { iv r; r.lo = dn4(sinh(a.lo)); r.hi = up4(sinh(a.hi)); return r; }
static iv icosh_pos(iv a) { iv r; r.lo = dn4(cosh(a.lo)); r.hi = up4(cosh(a.hi)); if (r.lo < 1.0) r.lo = 1.0; return r; }
static iv itanh(iv a) { iv r; r.lo = dn4(tanh(a.lo)); r.hi = up4(tanh(a.hi)); return r; }
static double mag(iv a) { double u = fabs(a.lo), v = fabs(a.hi); return u > v ? u : v; }
static double lo9(double x) { return floor(dn1(x * 1e9)) / 1e9; }
static double hi9(double x) { return ceil(up1(x * 1e9)) / 1e9; }
#define MPI_D 3.14159265358979323846
static long nfail = 0;
static iv PI, C1, C2, SQ3;
static const double TAU_TP = 0.255761394;   /* Pass 7 CERTIFIED upper bound */

/* ------------------------------------------------------------------ */
/* Ai(x), x >= 0, by interval Maclaurin series (as in Pass 7).          */
/* ------------------------------------------------------------------ */
static iv tail_of(iv t) { double m = up1(2.0 * mag(t)); iv r; r.lo = -m; r.hi = m; return r; }
#define KSER 70
static iv airy_ai(double x)
{
  iv z = pt(x), z3 = mul(mul(z, z), z), t, s, f, g;
  int k; double r = x*x*x / ((3.0*KSER)*(3.0*KSER));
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
/* Bi(x) = sqrt3 (C1 f + C2 g), same series, same tail bounds */
static iv airy_bi(double x)
{
  iv z = pt(x), z3 = mul(mul(z, z), z), t, s, f, g;
  int k; double r = x*x*x / ((3.0*KSER)*(3.0*KSER));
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
/* Part 1: tau*(H) = sup_q min(chord, windowed), CERTIFIED.             */
/* ------------------------------------------------------------------ */
#define NZ 5
#define NL 41
static const double ZF[NZ] = { 1.5, 2.0, 2.5, 3.0, 4.0 };
static iv PHIP[NZ];   /* upper bounds of phi_s/pi */
#define Q0 1e-3
#define QBIG 1e16
typedef struct { double H, S1, S2, C, sh1; } ring;   /* S1, sh1 lower; S2, C upper */

/* rings (mu1, mu1 + h), mu1 in [ma, mb], 0 < h <= H */
static ring ring_box(double ma, double mb, double H)
{
  ring r; double top = up1(mb + H);
  r.H = H;
  r.sh1 = isinh(pt(dn1(2.0 * ma))).lo;
  r.S1 = dn1(4.0 * r.sh1);
  r.S2 = up1(4.0 * isinh(pt(up1(2.0 * top))).hi);
  r.C = icosh_pos(pt(up1(2.0 * top))).hi;
  return r;
}

static double chord_hi(const ring *r, double qh)
{
  iv t = mul(isqrt(mul(pt(qh), pt(r->C))), mul(pt(r->H), pt(r->H)));
  return add(pt(TAU_TP), divp(t, pt(4.0))).hi;
}

/* upper bound of 1/4 + kappa/pi + CW + E/pi on the cell [ql, qh], window l,
   Airy threshold ZF[iz]; tail = 1: q >= QBIG with ql = qh = QBIG, no shortcuts.
   Returns 1e300 when a side condition fails. */
static double tauL_hi(const ring *r, double ql, double qh, double l, int iz, int tail)
{
  iv Z = pt(ZF[iz]), sZ = isqrt(Z), S1q = mul(pt(r->S1), pt(ql)), S2l = mul(pt(r->S2), pt(ql));
  iv cS2 = icbrt(S2l), cS1 = icbrt(S1q), Q = pt(qh), CC = pt(r->C), x, m1, Rt, D, kp, CW, E, sU, den, tot;
  double lf, d0, U, H = r->H;
  int kzero, ezero;
  lf = divp(mul(Z, mul(cS2, cS2)), S1q).hi;
  d0 = lf < H ? lf : H;
  U = up1(l + lf);
  if (tail && !(U < H)) return 1e300;
  if (U > H) U = H;
  kzero = (!tail && lf >= H);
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
    if (!(den.lo > 0)) return 1e300;
    kp = PHIP[iz];                                       /* phi_s/pi (R1) */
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
  for (iz = 0; iz < NZ; iz++)
    for (e = 0, l = r->H; e < NL; e++, l = l / 1.25) {
      v = tauL_hi(r, ql, qh, l, iz, tail);
      if (v < best) best = v;
    }
  return best;
}

static long nwin, ncell;
static double qworst;
/* tau*(H): sup over q >= 0 of the cell bound; stops early above cap */
static double tstar(const ring *r, double cap)
{
  double worst = chord_hi(r, Q0), ql, qh, b;   /* cell [0, Q0]: chord */
  qworst = 0.0; nwin = 0; ncell = 1;
  for (ql = Q0; ql < QBIG; ql = qh) {
    double ch;
    qh = up1(ql * 1.1); if (qh > QBIG) qh = QBIG;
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
/* Part 2: Theorem W'' scan (referee repair R2), run at tau = tau*(H). */
/* ------------------------------------------------------------------ */
#define NQ 8192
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
static double J2_hi(double mu)
{
  double s = up4(sinh(mu)), s2 = up1(s * s), sum = 0.0; int j;
  for (j = 0; j < NQ; j++) sum = up1(sum + up1(sqrt(up1(sqrt(up1(s2 + SU2[j]))))));
  return up1(sum * WHI);
}

static iv EROW, TWOC0SQ, C0;

/* Theorem W lower bound of K_W at width h with box constants:
   crow lower, tanh and cosh upper at mtop = mb + h (or larger). */
static double KW_lo(double mtop, iv crow, double h)
{
  iv a = sub(crow, mul(EROW, pt(h)));
  iv b = mul(mul(divp(mul(PI, PI), pt(2.0)), pt(h)), itanh(pt(mtop)));
  iv abc = sub(sub(a, b), TWOC0SQ), disc, Rp, K;
  a.hi = a.lo; b.lo = b.hi;
  if (!(abc.lo >= 0)) return -1.0;
  disc = sub(mul(a, a), mul(pt(4.0), mul(b, TWOC0SQ)));
  if (!(disc.lo > 0)) return -1.0;
  Rp = divp(add(a, isqrt(disc)), mul(pt(2.0), b));
  K = divp(mul(PI, Rp), mul(pt(h), icosh_pos(pt(mtop))));
  return K.lo;
}

/* W'' threshold k0 upper bound on a cell: alpha with I(mu1) >= I1lo,
   I(mu2) <= I2hi, sinh mu2 - sinh mu1 <= sinh(mb + hb) - sinh(mb);
   beta at ha (beta decreases in h), J2(mu2) <= J2hi */
static double thr_hi(double tau, double ha, double hb, double mb, double I1lo,
                     double I2hi, double J2hi, double *alo)
{
  iv t = pt(tau), s2 = isinh(pt(up1(mb + hb))), s1 = isinh(pt(mb)), al, be, ga, k0;
  s1.hi = s1.lo; s2.lo = s2.hi;
  al = divp(sub(sub(mul(pt(0.5), pt(I1lo)), mul(t, pt(I2hi))), mul(EROW, sub(s2, s1))), PI);
  be = divp(pt(J2hi), mul(pt(2.0), isqrt(mul(PI, pt(ha)))));
  ga = mul(EROW, t);
  *alo = al.lo;
  if (!(al.lo > 0)) return 1e300;
  al.hi = al.lo;
  k0 = add(divp(mul(be, be), mul(al, al)), divp(mul(pt(2.0), ga), al));
  return k0.hi;
}

static double MA, MB, DH, I1L;

/* per-cell constants for mu1 in [MA, MB], h in [ha, hb]: mu2 in
   [MA + ha, MB + hb]; c_row(mu2) >= c0 I(MA + ha)/cosh(MB + hb) (I and cosh
   increasing), I(mu2) <= I(MB + hb), J2(mu2) <= J2(MB + hb) */
static iv cell_consts(double ha, double hb, double *I2h, double *J2h)
{
  double bot = dn1(MA + ha), top = up1(MB + hb); iv c;
  *I2h = I_hi(top); *J2h = J2_hi(top);
  c = divp(mul(C0, pt(I_lo(bot))), icosh_pos(pt(top)));
  c.hi = c.lo;
  return c;
}

/* first cell (0, hmin]: box constants frozen at the cell (0, hmin].  Then
   for h <= hmin: h K_W(h) >= hmin K_W_box(hmin) and h k0(h) <= hmin
   k0_box(hmin), so k0_box(hmin) <= K_W_box(hmin) covers all h in (0, hmin],
   all k. */
static double CR1;
static int first_cell(double tau, double hmin, double *kw, double *thr)
{
  double a, I2h, J2h; iv crow = cell_consts(0.0, hmin, &I2h, &J2h);
  CR1 = crow.lo;
  *kw = KW_lo(up1(MB + hmin), crow, hmin);
  *thr = thr_hi(tau, hmin, hmin, MB, I1L, I2h, J2h, &a);
  if (*kw < 0) return 0;
  return *thr <= *kw;
}

/* scan cells (ha, hb] up to hstop; returns last covered h (0 if none) */
static double HMIN, KW1, TH1, LASTKW, LASTTHR;
static double scan_del(double tau, double hstop)
{
  double hmin = 0.0, del, a, I2h, J2h; int j, m, ok = 0, nmax = (int)(hstop / DH + 0.5);
  iv crow;
  for (j = 0; j < 80; j++) {
    hmin = DH * pow(0.9, (double)j);
    if (first_cell(tau, hmin, &KW1, &TH1)) { ok = 1; break; }
  }
  if (!ok) return 0.0;
  HMIN = hmin;
  del = hmin;
  for (m = (hmin < DH ? 1 : 2); m <= nmax; m++) {
    double hb = (double)m * DH, ha = (double)(m - 1) * DH, thr, kw;
    if (ha < hmin) ha = hmin;
    crow = cell_consts(ha, hb, &I2h, &J2h);
    thr = thr_hi(tau, ha, hb, MB, I1L, I2h, J2h, &a);
    kw = KW_lo(up1(MB + hb), crow, hb);
    LASTKW = kw; LASTTHR = thr;
    if (kw < 0 || !(thr <= kw)) break;
    del = hb;
  }
  return del;
}

static void set_box(double ma, double mb)
{
  MA = ma; MB = mb; I1L = I_lo(ma);
}

/* ladder H = m DH: tau*(H) then a scan to H; returns certified delta_0 */
static double ladder(double ma, double mb, int verbose, double *tb)
{
  double best = 0.0, tbest = 0.0, t, del, H; int m, fails = 0;
  ring r;
  for (m = 1; m <= 400 && fails < 8; m++) {
    H = (double)m * DH;
    r = ring_box(ma, mb, H);
    t = tstar(&r, 0.5);
    if (t > 0.5) break;
    set_box(ma, mb);
    del = scan_del(t, H);
    if (verbose && (m % 20 == 0 || del < H))
      printf("  H=%.6f tau*<=%.9f covered to %.9f (first cell %.3e: kw>=%.4e thr<=%.4e; last cell kw>=%.6e thr<=%.6e)\n",
             H, hi9(t), lo9(del), HMIN, KW1, TH1, LASTKW, LASTTHR);
    if (del >= H) { best = H; tbest = t; fails = 0; } else fails++;
  }
  *tb = tbest;
  return best;
}

int main(int argc, char **argv)
{
  int iz, i, nbox = 0;
  double t, d, step, lo, hi, dmin = 1e300, arg_lo = 0.4, arg_hi = 0.8;
  if (argc >= 3) { arg_lo = atof(argv[1]); arg_hi = atof(argv[2]); }
  step = argc >= 4 ? atof(argv[3]) : 0.01;
  PI.lo = MPI_D; PI.hi = up1(MPI_D);
  C1.lo = 0.35502805388781723926 - 1e-16; C1.hi = 0.35502805388781723926 + 1e-16;
  C2.lo = 0.25881940379280679840 - 1e-16; C2.hi = 0.25881940379280679840 + 1e-16;
  SQ3 = isqrt(pt(3.0));
  EROW = pt(up1(3.292826966));
  TWOC0SQ = pt(up1(0.290333900038));
  C0 = pt(dn1(0.381007808258));
  DH = 2.5e-4;
  printf("pass18_thin_limit_fixed_mu1_cert: tau_TP<=%.9f, q-cells ratio 1.1 on [%g,%g] + tail, dh=%g\n",
         TAU_TP, Q0, QBIG, DH);
  for (iz = 0; iz < NZ; iz++) {
    iv A = airy_ai(ZF[iz]), B = airy_bi(ZF[iz]), Z = pt(ZF[iz]);
    if (!(A.lo > 0 && B.lo > 0)) nfail++;
    PHIP[iz] = divp(A, mul(mul(mul(pt(4.0), PI), mul(Z, isqrt(Z))), B));
  }
  quad_init();
  /* Part A: the point mu1 = 0.5 */
  printf("A mu1=0.5 (point box), ladder:\n");
  d = ladder(0.5, 0.5, 1, &t);
  printf("A mu1=0.5 delta0=%.9f tau*<=%.9f -> all k, all h in (0, %.9f]: %s\n",
         lo9(d), hi9(t), lo9(d), d >= 0.03025 ? "REACHES Pass 17 start 0.03025" : "SHORT of 0.03025");
  /* sanity: c_row(0.5) value as Pass 4 */
  set_box(0.5, 0.5);
  { double a2, b2; iv c = cell_consts(0.0, 0.0, &a2, &b2);
    printf("A check c_row(0.5) >= %.9f (Pass 4: 1.809840844)\n", lo9(c.lo)); }
  /* Part B: continuous mu1 boxes [lo, lo + step] covering [arg_lo, arg_hi] */
  for (lo = arg_lo, i = 0; lo < arg_hi - 1e-12; i++) {
    lo = arg_lo + (double)i * step; if (lo >= arg_hi - 1e-12) break;
    hi = arg_lo + (double)(i + 1) * step; if (hi > arg_hi) hi = arg_hi;
    d = ladder(dn1(lo), up1(hi), 0, &t);
    nbox++;
    if (d < dmin) dmin = d;
    printf("B mu1 in [%.4f,%.4f] delta0=%.9f tau*<=%.9f\n", lo, hi, lo9(d), hi9(t));
  }
  printf("B %d boxes on [%.4f,%.4f]: min delta0=%.9f\n", nbox, arg_lo, arg_hi, lo9(dmin));
  printf("nfail = %ld\n", nfail);
  return 0;
}
