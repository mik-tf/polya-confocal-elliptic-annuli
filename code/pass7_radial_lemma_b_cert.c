/* pass7_radial_lemma_b_cert.c
 *
 * Pass 7: radial Lemma B for R'' + (2q cosh 2mu - b) R = 0.
 *
 * Part 1 (CERTIFIED): Airy soft-wall phase constants.
 *   Ai(-x) = M cos(theta), Bi(-x) = M sin(theta), omega = pi/4 - theta,
 *   omega(0) = -pi/12, omega' = 1/(pi M^2) > 0, zeta = (2/3) x^{3/2},
 *   D = omega - zeta.  We enclose K_up = sup_{x>=0} D and K_lo = inf_{x>=0} D
 *   with interval Maclaurin series on [0, X0] (Wronskian checked at every
 *   node) and a modified Prufer tail bound on [X0, inf).
 *   tau_TP = 1/4 + K_up/pi (Dirichlet end in the forbidden region),
 *   tau_V  = (K_up - K_lo)/pi (Dirichlet end at or past the turning point).
 *
 * Part 2 (CONDITIONAL on H_rad(tau)): thin-ring scan.  For each mu2 and tau
 *   the largest delta with: for every h in (0, delta], max(k0, k_v) <= K_W,
 *   where K_W is the frozen-potential (Theorem W) coverage and k0, k_v are
 *   the Theorem W' thresholds.  Cells use monotone end-point bounds.
 *
 * Part 3 (ADVISORY, plain double): Prufer shooting of
 *   sup_n (n - psi(b_n)) for the true radial equation on sample rings.
 *
 * Build: gcc -std=c99 -ffp-contract=off -frounding-math -fno-fast-math
 *        -mno-fma -Wall -O0|-O2 pass7_radial_lemma_b_cert.c -lm
 * ASSUMPTION: glibc sin, cos, atan, sinh, cosh, tanh, sqrt are within 4 ulp
 * (sqrt is exact); every libm result is widened by 4 ulp.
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
static iv iatan(iv a) { iv r; r.lo = dn4(atan(a.lo)); r.hi = up4(atan(a.hi)); return r; }
static iv isinh(iv a) { iv r; r.lo = dn4(sinh(a.lo)); r.hi = up4(sinh(a.hi)); return r; }
static iv icosh_pos(iv a) { iv r; r.lo = dn4(cosh(a.lo)); r.hi = up4(cosh(a.hi)); if (r.lo < 1.0) r.lo = 1.0; return r; }
static iv itanh(iv a) { iv r; r.lo = dn4(tanh(a.lo)); r.hi = up4(tanh(a.hi)); return r; }
static iv iabs(iv a) { iv r; if (a.lo >= 0) return a; if (a.hi <= 0) { r.lo = -a.hi; r.hi = -a.lo; return r; } r.lo = 0.0; r.hi = (-a.lo > a.hi) ? -a.lo : a.hi; return r; }
static double mag(iv a) { double u = fabs(a.lo), v = fabs(a.hi); return u > v ? u : v; }
static double lo9(double x) { return floor(dn1(x * 1e9)) / 1e9; }
static double hi9(double x) { return ceil(up1(x * 1e9)) / 1e9; }
#define MPI_D 3.14159265358979323846
static long nfail = 0;
static iv PI;

/* ------------------------------------------------------------------ */
/* Part 1: Airy functions at z = -x by interval Maclaurin series.      */
/* ------------------------------------------------------------------ */
static iv C1, C2, SQ3;

static iv tail_of(iv t) { double m = up1(2.0 * mag(t)); iv r; r.lo = -m; r.hi = m; return r; }

/* f = sum t_k, t_0 = 1, t_k = t_{k-1} z^3/((3k-1)3k)
   g = sum u_k, u_0 = z, u_k = u_{k-1} z^3/(3k(3k+1))
   f' = sum d_k, d_1 = z^2/2, d_k = d_{k-1} z^3/((3k-3)(3k-1))
   g' = sum e_k, e_0 = 1, e_k = e_{k-1} z^3/(3k(3k-2))
   Ratios decrease in k; tail after K terms bounded by 2|next| when the
   next ratio is below 1/2 (checked). */
#define KSER 70
static void airy_at(double x, iv *Ai, iv *Aip, iv *Bi, iv *Bip)
{
  iv z = pt(-x), z2 = mul(z, z), z3 = mul(z2, z), t, s, f, g, fp, gp;
  int k; double r;
  t = pt(1.0); s = t;
  for (k = 1; k <= KSER; k++) { t = mul(t, divp(z3, pt((double)((3*k-1)*(3*k))))); s = add(s, t); }
  t = mul(t, divp(z3, pt((double)((3*KSER+2)*(3*KSER+3)))));
  r = x*x*x / ((3.0*KSER)*(3.0*KSER)); if (!(r < 0.5)) nfail++;
  f = add(s, tail_of(t));
  t = z; s = t;
  for (k = 1; k <= KSER; k++) { t = mul(t, divp(z3, pt((double)((3*k)*(3*k+1))))); s = add(s, t); }
  t = mul(t, divp(z3, pt((double)((3*KSER+3)*(3*KSER+4)))));
  g = add(s, tail_of(t));
  t = divp(z2, pt(2.0)); s = t;
  for (k = 2; k <= KSER; k++) { t = mul(t, divp(z3, pt((double)((3*k-3)*(3*k-1))))); s = add(s, t); }
  t = mul(t, divp(z3, pt((double)((3*KSER)*(3*KSER+2)))));
  fp = add(s, tail_of(t));
  t = pt(1.0); s = t;
  for (k = 1; k <= KSER; k++) { t = mul(t, divp(z3, pt((double)((3*k)*(3*k-2))))); s = add(s, t); }
  t = mul(t, divp(z3, pt((double)((3*KSER+3)*(3*KSER+1)))));
  gp = add(s, tail_of(t));
  *Ai = sub(mul(C1, f), mul(C2, g));
  *Aip = sub(mul(C1, fp), mul(C2, gp));
  *Bi = mul(SQ3, add(mul(C1, f), mul(C2, g)));
  *Bip = mul(SQ3, add(mul(C1, fp), mul(C2, gp)));
}

/* general division, divisor of strict sign */
static iv divp2(iv a, iv b)
{
  iv na, nb;
  if (b.lo > 0) return divp(a, b);
  if (b.hi < 0) { na.lo = -a.hi; na.hi = -a.lo; nb.lo = -b.hi; nb.hi = -b.lo; return divp(na, nb); }
  nfail++; na.lo = -1e300; na.hi = 1e300; return na;
}

/* theta with Ai = M cos theta, Bi = M sin theta, value in (-pi/2, 3pi/2) */
static iv theta_box(iv A, iv B)
{
  iv th, half = divp(PI, pt(2.0));
  if (A.lo > 0 || A.hi < 0) {
    th = iatan(divp2(B, A));
    if (A.hi < 0) th = add(th, PI);
    return th;
  }
  if (B.lo > 0) return sub(half, iatan(divp2(A, B)));
  if (B.hi < 0) return sub(sub(pt(0.0), half), iatan(divp2(A, B)));
  nfail++; th.lo = -10; th.hi = 10; return th;
}

static iv neg(iv a) { iv r; r.lo = -a.hi; r.hi = -a.lo; return r; }
static int contains(iv a, iv b) { return a.lo <= b.hi && a.hi >= b.lo; }

static double TAU_TP, TAU_V;

static void part1(void)
{
  const double X0 = 10.0, H = 1.0 / 4096.0;
  const int NC = 40960;
  iv invpi = divp(pt(1.0), PI), pi4 = divp(PI, pt(4.0)), two3 = divp(pt(2.0), pt(3.0));
  iv Ai, Aip, Bi, Bip, w, th, raw, om, omp, d, z, zp, D;
  double supD = -1e300, infD = 1e300, maxinc = 0.0;
  iv omega0 = neg(divp(PI, pt(12.0)));
  int i; long nwr = 0, nbr = 0;
  iv pA = pt(0), pB = pt(0), pAp = pt(0), pBp = pt(0);
  omp = pt(0);
  for (i = 0; i <= NC; i++) {
    double x = (double)i * H;
    airy_at(x, &Ai, &Aip, &Bi, &Bip);
    w = sub(mul(Ai, Bip), mul(Aip, Bi));
    if (!contains(w, invpi)) { nfail++; nwr++; }
    th = theta_box(Ai, Bi);
    raw = sub(pi4, th);
    if (i == 0) {
      om = raw;
      if (!contains(om, omega0)) nfail++;
    } else {
      /* cell [x_{i-1}, x_i]: increment of omega bounded by H/(pi M2lo) */
      double den = 1.0 - X0 * H * H / 2.0, migA, migB, YA, YB, M2lo, incB;
      YA = up1(up1(mag(pA) + up1(H * mag(pAp))) / dn1(den));
      YB = up1(up1(mag(pB) + up1(H * mag(pBp))) / dn1(den));
      migA = dn1(dn1(iabs(pA).lo - up1(H * mag(pAp))) - up1(up1(H * H / 2.0 * X0) * YA));
      migB = dn1(dn1(iabs(pB).lo - up1(H * mag(pBp))) - up1(up1(H * H / 2.0 * X0) * YB));
      if (migA < 0) migA = 0;
      if (migB < 0) migB = 0;
      M2lo = dn1(dn1(migA * migA) + dn1(migB * migB));
      if (!(M2lo > 0)) { nfail++; incB = 1e300; }
      else incB = up1(H / dn1(PI.lo * M2lo));
      if (!(incB < PI.lo / 2.0)) nfail++;
      if (incB > maxinc) maxinc = incB;
      {
        double mid = 0.5 * (omp.lo + omp.hi) - 0.5 * (raw.lo + raw.hi);
        double n = floor(mid / (2.0 * MPI_D) + 0.5);
        om = add(raw, mul(pt(2.0 * n), PI));
      }
      d = sub(om, omp);
      if (!(d.lo > -PI.lo && d.hi < PI.lo)) { nfail++; nbr++; }
      z = mul(two3, mul(pt(x - H), isqrt(pt(x - H))));
      zp = mul(two3, mul(pt(x), isqrt(pt(x))));
      { double s = up1(om.hi - z.lo); if (s > supD) supD = s; }
      { double s = dn1(omp.lo - zp.hi); if (s < infD) infD = s; }
    }
    omp = om; pA = Ai; pB = Bi; pAp = Aip; pBp = Bip;
  }
  /* tail x >= X0: modified Prufer */
  {
    iv M2 = add(mul(pA, pA), mul(pB, pB)), sx = isqrt(pt(X0));
    iv a = divp(pt(1.0), mul(mul(PI, M2), sx));
    iv MMx = neg(add(mul(pA, pAp), mul(pB, pBp)));
    iv c = divp2(MMx, mul(M2, sx));
    iv e0i = add(iabs(sub(mul(pt(2.0), iatan(isqrt(a))), divp(PI, pt(2.0)))),
                 mul(pt(2.0), iatan(divp(iabs(c), pt(2.0)))));
    iv eps = divp(pt(1.0), mul(pt(4.0), mul(pt(X0), sx)));
    iv ome = sub(pt(1.0), eps);
    iv wi = add(divp(eps, ome),
                divp(mul(add(pt(2.0), mul(pt(2.5), eps)), eps), mul(pt(3.0), mul(ome, ome))));
    double e0 = e0i.hi, wt = wi.hi, Kup, Klo;
    zp = mul(two3, mul(pt(X0), sx));
    D = sub(omp, zp);
    Kup = supD; if (up1(up1(D.hi + e0) + wt) > Kup) Kup = up1(up1(D.hi + e0) + wt);
    Klo = infD; if (dn1(dn1(D.lo - e0) - wt) < Klo) Klo = dn1(dn1(D.lo - e0) - wt);
    TAU_TP = add(pt(0.25), divp(pt(Kup), PI)).hi;
    TAU_V = divp(sub(pt(Kup), pt(Klo)), PI).hi;
    printf("P1 grid [0,%g] h=1/4096 cells=%d KSER=%d wronskian_fail=%ld branch_fail=%ld max_inc=%.3e\n",
           X0, NC, KSER, nwr, nbr, maxinc);
    printf("P1 D(X0)=[%.12f,%.12f] e0<=%.6e w<=%.6e supD_grid=%.12f infD_grid=%.12f\n",
           D.lo, D.hi, e0, wt, supD, infD);
    printf("P1 K_up<=%.9f K_lo>=%.9f  tau_TP=1/4+K_up/pi<=%.9f  tau_V=(K_up-K_lo)/pi<=%.9f\n",
           hi9(Kup), lo9(Klo), hi9(TAU_TP), hi9(TAU_V));
  }
}

/* ------------------------------------------------------------------ */
/* Part 2: thin-ring scan, CONDITIONAL on H_rad(tau).                  */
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
  WLO = dn1(dn1(4.0 * PI.lo) / (2.0 * NQ));   /* 4 * panel width */
  WHI = up1(up1(4.0 * PI.hi) / (2.0 * NQ));
}
/* I(mu) = int_0^{2pi} sqrt(sinh^2 mu + sin^2 eta): integrand increasing in eta on [0,pi/2] */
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

/* Theorem W coverage K_W at h (lower bound), or -1 if a-b-c < 0 */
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

/* W' threshold upper bound: max(k0, k_v), for h in [ha, hb], mu1 >= mu1lo.
   I1lo = I_lo(mu1lo), Delta from mu1lo. Returns +inf when alpha <= 0. */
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

/* first cell (0, hmin]: h*max(k0,kv) <= kappa, need hmin*pi*sinh(mu2)*kappa <= a(hmin) */
static int first_cell(iv M, iv crow, double tau, double hmin, double I2hi, double J2hi)
{
  double mu1lo = sub(M, pt(hmin)).lo, I1lo, kap;
  iv a, lhs;
  if (!(mu1lo > 0)) return 0;
  if (KW_lo(M, crow, hmin) < 0) return 0;
  I1lo = I_lo(mu1lo);
  /* thr_hi with ha = 1 gives kappa: beta*sqrt(ha), gamma uses 2pi(3/2-tau) + E tau ha,
     so call with ha=1 but gamma bound needs E tau hmin <= E tau: valid upper bound. */
  kap = thr_hi(M, tau, 1.0, mu1lo, I1lo, I2hi, J2hi);
  if (kap >= 1e300) return 0;
  a = sub(crow, mul(EROW, pt(hmin)));
  lhs = mul(mul(mul(pt(hmin), PI), isinh(pt(M.hi))), pt(kap));
  return lhs.hi <= a.lo;
}

static const double MU2S[6] = { 0.01, 0.1, 0.5, 1.0, 2.0, 3.0 };
static const double CROW[6] = { 1.524443754, 1.548263696, 1.809840843, 2.118242365, 2.351081654, 2.388026982 };

static void part2(void)
{
  int im, it;
  double taus[5];
  taus[0] = hi9(TAU_TP); taus[1] = 0.30; taus[2] = 0.35; taus[3] = 0.40; taus[4] = 0.45;
  quad_init();
  printf("P2 tau set: %.9f 0.30 0.35 0.40 0.45 (delta_0 lower ends; CONDITIONAL on H_rad(tau))\n", taus[0]);
  for (im = 0; im < 6; im++) {
    iv M; iv crow;
    double dh, I2hi, J2hi, *memo; int nmax, m;
    double del[5], hm[5]; long ncell[5];
    M.lo = dn1(MU2S[im]); M.hi = up1(MU2S[im]);
    crow = pt(dn1(CROW[im]));
    dh = MU2S[im] / 400.0; if (dh > 2.5e-4) dh = 2.5e-4;
    I2hi = I_hi(M.hi); J2hi = J2_hi(M.hi);
    nmax = (int)(MU2S[im] / dh) + 2;
    memo = (double *)malloc(sizeof(double) * (size_t)(nmax + 1));
    for (m = 0; m <= nmax; m++) memo[m] = -1.0;
    for (it = 0; it < 5; it++) {
      double tau = taus[it], hmin = 0.0; int j, ok = 0;
      del[it] = 0.0; hm[it] = 0.0; ncell[it] = 0;
      for (j = 0; j < 80; j++) {
        hmin = dh * pow(0.9, (double)j);
        if (first_cell(M, crow, tau, hmin, I2hi, J2hi)) { ok = 1; break; }
      }
      if (!ok) continue;
      del[it] = hmin; hm[it] = hmin;
      for (m = (hmin < dh ? 1 : 2); m <= nmax; m++) {
        double hb = (double)m * dh, ha = (double)(m - 1) * dh, mu1lo, thr, kw;
        if (ha < hmin) ha = hmin;
        if (hb >= 0.999 * M.lo) break;
        mu1lo = sub(M, pt(hb)).lo;
        if (memo[m] < 0) memo[m] = I_lo(mu1lo);
        thr = thr_hi(M, tau, ha, mu1lo, memo[m], I2hi, J2hi);
        kw = KW_lo(M, crow, hb);
        if (kw < 0 || !(thr <= kw)) break;
        del[it] = hb; ncell[it]++;
      }
    }
    free(memo);
    printf("P2 mu2=%-4g dh=%.2e hmin(tauTP)=%.3e cells=%ld delta0: %.9f %.9f %.9f %.9f %.9f\n",
           MU2S[im], dh, hm[0], ncell[0], lo9(del[0]), lo9(del[1]), lo9(del[2]), lo9(del[3]), lo9(del[4]));
  }
}

/* ------------------------------------------------------------------ */
/* Part 3: ADVISORY shooting (plain double).                           */
/* ------------------------------------------------------------------ */
static double Vq(double mu, double q) { return 2.0 * q * cosh(2.0 * mu); }
/* scaled Prufer: R = r sin th, R' = sc r cos th, sc = sqrt(max(1, max(V-b)));
   th' = sc cos^2 th + ((V-b)/sc) sin^2 th keeps the RK4 step non-stiff. */
static double thf(double mu, double th, double q, double b, double sc)
{ double c = cos(th), s = sin(th); return sc * c * c + (Vq(mu, q) - b) / sc * s * s; }
static double shoot(double m1, double m2, double q, double b)
{
  double Qm = Vq(m2, q) - b, th = 0.0, mu = m1, hh; int n, i;
  double sc;
  if (Qm < 1.0) Qm = 1.0;
  sc = sqrt(Qm);
  n = (int)((m2 - m1) * sc * 64.0) + 400;
  hh = (m2 - m1) / n;
  for (i = 0; i < n; i++) {
    double k1 = thf(mu, th, q, b, sc), k2 = thf(mu + hh / 2, th + hh / 2 * k1, q, b, sc);
    double k3 = thf(mu + hh / 2, th + hh / 2 * k2, q, b, sc), k4 = thf(mu + hh, th + hh * k3, q, b, sc);
    th += hh / 6.0 * (k1 + 2 * k2 + 2 * k3 + k4); mu += hh;
  }
  return th;
}
static double psi(double m1, double m2, double q, double b)
{
  int i, n = 20000; double s = 0.0, hh = (m2 - m1) / n;
  for (i = 0; i < n; i++) { double v = Vq(m1 + (i + 0.5) * hh, q) - b; if (v > 0) s += sqrt(v); }
  return s * hh / MPI_D;
}
static void part3(void)
{
  static const double R1[4] = { 0.05, 0.4, 0.8, 2.7 }, R2[4] = { 0.1, 0.5, 1.0, 3.0 };
  static const double Q[3] = { 1.0, 30.0, 300.0 };
  int ir, iq;
  for (ir = 0; ir < 4; ir++) {
    printf("P3 ring (%.2f,%.2f):", R1[ir], R2[ir]);
    for (iq = 0; iq < 3; iq++) {
      double q = Q[iq], blo = -2.0 * q, bhi = Vq(R2[ir], q) + 10.0, t0, ex = -1e9, e0;
      int n, nmax, k;
      t0 = shoot(R1[ir], R2[ir], q, blo);
      nmax = (int)floor(t0 / MPI_D);
      e0 = t0 / MPI_D - psi(R1[ir], R2[ir], q, blo);
      for (n = 1; n <= nmax; n++) {
        double lo = blo, hi = bhi;
        for (k = 0; k < 50; k++) { double mid = 0.5 * (lo + hi); if (shoot(R1[ir], R2[ir], q, mid) >= n * MPI_D) lo = mid; else hi = mid; }
        { double e = n - psi(R1[ir], R2[ir], q, 0.5 * (lo + hi)); if (e > ex) ex = e; }
      }
      printf(" q=%g n=%d max(n-psi)=%.4f at-(-2q)=%.4f;", q, nmax, nmax ? ex : 0.0, e0);
    }
    printf("\n");
  }
}

int main(void)
{
  PI.lo = MPI_D; PI.hi = up1(MPI_D);
  C1.lo = 0.35502805388781723926 - 1e-16; C1.hi = 0.35502805388781723926 + 1e-16;
  C2.lo = 0.25881940379280679840 - 1e-16; C2.hi = 0.25881940379280679840 + 1e-16;
  SQ3 = isqrt(pt(3.0));
  EROW = pt(up1(3.292826966));
  TWOC0SQ = pt(up1(0.290333900038));
  CE = divp(isqrt(mul(pt(2.0), PI)), mul(pt(3.0), SQ3));
  printf("pass7_radial_lemma_b_cert: E_row<=3.292826966 2c0^2<=0.290333900038\n");
  part1();
  part3();
  part2();
  printf("nfail = %ld\n", nfail);
  return 0;
}
