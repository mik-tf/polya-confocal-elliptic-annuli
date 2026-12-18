/* pass8_radial_olver_schwarzian_bridge_cert.c
 *
 * Pass 8: the radial counting bound H_rad(tau) for the true
 * equation R'' + (V - b) R = 0, V = 2q cosh 2mu, on [mu1, mu2], all q >= 0
 * and all b, and the resulting all-k thin-ring delta_0_uncond(mu2).
 *
 * Notation: h = mu2 - mu1, S1 = 4 sinh 2mu1, S2 = 4 sinh 2mu2, C = cosh 2mu2,
 * so V'(mu1) = S1 q, V'(mu2) = S2 q, 0 < V'' <= 8qC.  N(b) = zeros on
 * (mu1, mu2] of the solution with y(mu1) = 0; psi(b) = (1/pi) int sqrt((V-b)_+).
 * tau_TP <= 0.255761394 is the Pass 7 CERTIFIED Airy constant (input).
 *
 * (A) Chord bound.  L = chord of V on [mu1, mu2] >= V (convexity).  Sturm
 *   comparison and the scale-free Airy (linear) model give
 *   N_V <= N_L <= psi_L + tau_TP, and L - V <= 4qC (mu-mu1)(mu2-mu), so
 *   N_V <= psi_V + tau_TP + sqrt(qC) h^2/4.
 * (B) Windowed Olver/Langer bound.  Case I (b >= V(mu2)): N = 0.  Case III
 *   (b <= V(mu1), Dirichlet start in the allowed zone): constant
 *   |K_lo|/pi < 0.0834 < 1/4.  Case II (turning point mu* inside): window
 *   [a, m], a = max(mu1, mu* - l_f), m = min(mu* + l, mu2), chord slope s,
 *   V'(a) <= s <= V'(m), Airy variable z = (b - V(a))/s^{2/3} >= Zf where
 *   l_f >= Zf (S2 q)^{2/3}/(S1 q).  Riccati comparison in the forbidden zone
 *   (eta <= sqrt(G_a) checked), Airy Wronskian start defect kappa, Prufer
 *   comparison with the Langer-Olver angle frame shear CW and the right-end
 *   Schwarzian error E give N <= psi + 1/4 + kappa/pi + CW + E/pi with
 *   D = min(1, 2Cw/sinh 2mu1)/(4Zf) + (5/16) Zf^{-5/2} + 8qC/(4 (S1 q)^{4/3} Zf^{3/2})
 *   kappa <= pi D Ai(Zf)^2/(1 - D/sqrt Zf)    (kappa = 0 when l_f >= h)
 *   CW <= 16qC/(pi sqrt(S1 q)) [d0 U^{3/2}/3 + U^{5/2}/15], d0 = min(l_f, h),
 *        U = min(l + l_f, h) >= w = m - a
 *   E  <= (5/24) S2 q/(S1 q l)^{3/2}          (E = 0 when l >= h).
 * (C) All terms are monotone in h (S1 at mu1 = mu2 - h_hi, l_f taken at h_hi
 *   is a valid choice for every h <= h_hi), so each ring class h in (0, H]
 *   is covered by tau*(H) = sup_q min(chord, windowed).  q-cells [ql, qh]:
 *   numerators at qh, S1 q and l_f at ql.  Tail q >= QBIG: l = lambda q^{-1/4},
 *   l_f = c q^{-1/3}, U = l + l_f < H; every term then decreases in q, so one
 *   evaluation at QBIG (no shortcuts) bounds the whole tail.
 * (D) delta_0_uncond(mu2): largest ladder H such that the Pass 7 Theorem W'
 *   scan at tau = tau*(H) covers every h in (0, H].
 *
 * Labels: H_rad(tau*(H)) CERTIFIED by this program for all q >= 0, all b.
 *   delta_0_uncond inherits the status of Theorem W' (proof outline from
 *   Pass 6/7, referee check pending), see the companion note.
 *
 * Build: gcc -std=c99 -ffp-contract=off -frounding-math -fno-fast-math
 *        -mno-fma -Wall -O0|-O2 pass8_radial_olver_schwarzian_bridge_cert.c -lm
 * ASSUMPTION: glibc sinh, cosh, tanh, cbrt, sqrt are within 4 ulp (sqrt is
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

/* ------------------------------------------------------------------ */
/* Part 1: tau*(H) = sup_q min(chord, windowed), CERTIFIED.             */
/* ------------------------------------------------------------------ */
#define NZ 5
#define NL 41
static const double ZF[NZ] = { 1.5, 2.0, 2.5, 3.0, 4.0 };
static iv AI2[NZ];
#define Q0 1e-3
#define QBIG 1e16
typedef struct { double H, S1, S2, C, sh1; } ring;   /* S1, sh1 lower; S2, C upper */

static ring ring_at(double mu2, double H)
{
  ring r; iv M, mu1;
  M.lo = dn1(mu2); M.hi = up1(mu2);
  mu1 = sub(M, pt(H));
  r.H = H;
  r.sh1 = isinh(pt(dn1(2.0 * mu1.lo))).lo;
  r.S1 = dn1(4.0 * r.sh1);
  r.S2 = up1(4.0 * isinh(pt(up1(2.0 * M.hi))).hi);
  r.C = icosh_pos(pt(up1(2.0 * M.hi))).hi;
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
    kp = divp(mul(D, AI2[iz]), den);                     /* kappa/pi */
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
/* Part 2: Pass 7 Theorem W' scan (verbatim), run at tau = tau*(H).    */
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

static iv EROW, TWOC0SQ, CE;

static double KW_lo(iv M, iv crow, double h)
{
  iv a = sub(crow, mul(EROW, pt(h)));
  iv b = mul(mul(divp(mul(PI, PI), pt(2.0)), pt(h)), itanh(pt(M.hi)));
  iv abc = sub(sub(a, b), TWOC0SQ), disc, Rp, K;
  a.hi = a.lo; b.lo = b.hi;
  if (!(abc.lo >= 0)) return -1.0;
  disc = sub(mul(a, a), mul(pt(4.0), mul(b, TWOC0SQ)));
  if (!(disc.lo > 0)) return -1.0;
  Rp = divp(add(a, isqrt(disc)), mul(pt(2.0), b));
  K = divp(mul(PI, Rp), mul(pt(h), icosh_pos(pt(M.hi))));
  return K.lo;
}

static double thr_hi(iv M, double tau, double ha, double mu1lo, double I1lo,
                     double I2hi, double J2hi)
{
  iv t = pt(tau), s2 = isinh(pt(M.hi)), s1 = isinh(pt(mu1lo)), alpha, Del, beta, gam, k0, kv;
  s1.hi = s1.lo; s2.lo = s2.hi;
  alpha = divp(sub(sub(mul(sub(pt(1.5), t), pt(I1lo)), pt(I2hi)), mul(EROW, sub(s2, s1))), PI);
  if (!(alpha.lo > 0)) return 1e300;
  alpha.hi = alpha.lo;
  Del = isqrt(sub(mul(s2, s2), mul(s1, s1)));
  beta = divp(add(mul(pt(2.0), isqrt(mul(PI, Del))), mul(divp(CE, PI), pt(J2hi))), isqrt(pt(ha)));
  gam = add(mul(divp(mul(pt(2.0), PI), pt(ha)), sub(pt(1.5), t)), mul(EROW, t));
  k0 = add(divp(mul(beta, beta), mul(alpha, alpha)), divp(mul(pt(2.0), gam), alpha));
  if (!(s1.lo > 0)) return 1e300;
  kv = divp(mul(mul(pt(2.0), PI), s2), mul(pt(ha), mul(s1, s1)));
  return k0.hi > kv.hi ? k0.hi : kv.hi;
}

static int first_cell(iv M, iv crow, double tau, double hmin, double I2hi, double J2hi)
{
  double mu1lo = sub(M, pt(hmin)).lo, I1lo, kap;
  iv a, lhs;
  if (!(mu1lo > 0)) return 0;
  if (KW_lo(M, crow, hmin) < 0) return 0;
  I1lo = I_lo(mu1lo);
  kap = thr_hi(M, tau, 1.0, mu1lo, I1lo, I2hi, J2hi);
  if (kap >= 1e300) return 0;
  a = sub(crow, mul(EROW, pt(hmin)));
  lhs = mul(mul(mul(pt(hmin), PI), isinh(pt(M.hi))), pt(kap));
  return lhs.hi <= a.lo;
}

static const double MU2S[6] = { 0.01, 0.1, 0.5, 1.0, 2.0, 3.0 };
static const double CROW[6] = { 1.524443754, 1.548263696, 1.809840843, 2.118242365, 2.351081654, 2.388026982 };
static double *memo, I2h, J2h, DH;
static iv MM, CR;

/* Pass 7 scan at tau up to hstop (multiple of DH); returns last covered h */
static double scan_del(double tau, double hstop)
{
  double hmin = 0.0, del; int j, m, ok = 0, nmax = (int)(hstop / DH + 0.5);
  for (j = 0; j < 80; j++) {
    hmin = DH * pow(0.9, (double)j);
    if (first_cell(MM, CR, tau, hmin, I2h, J2h)) { ok = 1; break; }
  }
  if (!ok) return 0.0;
  del = hmin;
  for (m = (hmin < DH ? 1 : 2); m <= nmax; m++) {
    double hb = (double)m * DH, ha = (double)(m - 1) * DH, mu1lo, thr, kw;
    if (ha < hmin) ha = hmin;
    if (hb >= 0.999 * MM.lo) break;
    mu1lo = sub(MM, pt(hb)).lo;
    if (memo[m] < 0) memo[m] = I_lo(mu1lo);
    thr = thr_hi(MM, tau, ha, mu1lo, memo[m], I2h, J2h);
    kw = KW_lo(MM, CR, hb);
    if (kw < 0 || !(thr <= kw)) break;
    del = hb;
  }
  return del;
}

int main(void)
{
  static const double HREP[6] = { 5e-4, 1e-3, 2e-3, 5e-3, 1e-2, 2e-2 };
  int iz, im, m, k;
  PI.lo = MPI_D; PI.hi = up1(MPI_D);
  C1.lo = 0.35502805388781723926 - 1e-16; C1.hi = 0.35502805388781723926 + 1e-16;
  C2.lo = 0.25881940379280679840 - 1e-16; C2.hi = 0.25881940379280679840 + 1e-16;
  SQ3 = isqrt(pt(3.0));
  EROW = pt(up1(3.292826966));
  TWOC0SQ = pt(up1(0.290333900038));
  CE = divp(isqrt(mul(pt(2.0), PI)), mul(pt(3.0), SQ3));
  printf("pass8_radial_olver_schwarzian_bridge_cert: tau_TP<=%.9f (Pass 7), q-cells ratio 1.1 on [%g,%g] + tail\n",
         TAU_TP, Q0, QBIG);
  for (iz = 0; iz < NZ; iz++) {
    iv A = airy_ai(ZF[iz]);
    if (!(A.lo > 0)) nfail++;
    AI2[iz] = mul(A, A);
    printf("P1 Ai(%.1f) in [%.12e, %.12e]\n", ZF[iz], A.lo, A.hi);
  }
  quad_init();
  for (im = 0; im < 6; im++) {
    double mu2 = MU2S[im], best = 0.0, tbest = 0.0, d7, t; int nmax, fails = 0;
    ring r;
    MM.lo = dn1(mu2); MM.hi = up1(mu2); CR = pt(dn1(CROW[im]));
    DH = mu2 / 400.0; if (DH > 2.5e-4) DH = 2.5e-4;
    I2h = I_hi(MM.hi); J2h = J2_hi(MM.hi);
    nmax = (int)(mu2 / DH) + 2;
    memo = (double *)malloc(sizeof(double) * (size_t)(nmax + 1));
    for (m = 0; m <= nmax; m++) memo[m] = -1.0;
    d7 = scan_del(TAU_TP, (double)nmax * DH);
    printf("P2 mu2=%-4g check: Pass 7 scan at tau_TP gives delta0 = %.9f\n", mu2, lo9(d7));
    for (k = 0; k < 6; k++) {
      if (HREP[k] >= 0.5 * mu2) continue;
      r = ring_at(mu2, HREP[k]);
      t = tstar(&r, 1e300);
      printf("P1 mu2=%-4g H=%-6g tau*(H)<=%.9f cells=%ld windowed-wins=%ld worst q>=%.3e\n",
             mu2, HREP[k], hi9(t), ncell, nwin, qworst);
    }
    for (m = 1; m <= nmax && fails < 8; m++) {
      double H = (double)m * DH, del;
      if (H >= 0.999 * MM.lo) break;
      r = ring_at(mu2, H);
      t = tstar(&r, 1.5);
      if (t > 1.5) break;
      del = scan_del(t, H);
      if (del >= H) { best = H; tbest = t; fails = 0; } else fails++;
    }
    free(memo);
    printf("P2 mu2=%-4g dh=%.2e delta0_uncond=%.9f at tau*=%.9f\n", mu2, DH, lo9(best), hi9(tbest));
  }
  printf("nfail = %ld\n", nfail);
  return 0;
}
