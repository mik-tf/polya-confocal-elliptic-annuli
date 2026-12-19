/* pass7_radial_lemma_b_cert.c  (v2.0 zero-libm directed-rounding upgrade)
 *
 * Part 1 (CERTIFIED): Airy soft-wall phase constants tau_TP = 1/4 + K_up/pi <= 0.255761394
 * and tau_V = (K_up - K_lo)/pi <= 0.089095536 via interval Maclaurin series on [0, 10]
 * with Wronskian check at every node and modified Prufer tail on [10, inf).
 *
 * Arithmetic: zero-libm hardware IEEE-754 directed rounding via iv_zerolibm.h.
 * Build: gcc -std=c99 -O0|-O2 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -fno-builtin
 */
#include <stdio.h>
#include <stdlib.h>
#include "iv_zerolibm.h"

#define IV_PRINTF(...) do { iv_set_nearest(); printf(__VA_ARGS__); iv_set_upward(); } while (0)

static IV_INL iv pt(double a) { return iv_pt(a); }
static IV_INL iv add(iv a, iv b) { return iv_add(a, b); }
static IV_INL iv sub(iv a, iv b) { return iv_sub(a, b); }
static IV_INL iv mul(iv a, iv b) { return iv_mul(a, b); }
static IV_INL iv divp(iv a, iv b) { return iv_div(a, b); }
static IV_INL iv neg(iv a) { return iv_neg(a); }
static IV_INL iv isqrt(iv a) { return iv_sqrt(a); }
static IV_INL iv iatan(iv a) { return iv_atan(a); }
static IV_INL iv iabs(iv a) {
    if (a.lo >= 0.0) return a;
    if (a.hi <= 0.0) return iv_mk(-a.hi, -a.lo);
    return iv_mk(0.0, (-a.lo > a.hi) ? -a.lo : a.hi);
}
static IV_INL double mag(iv a) { return iv_mag(a); }
static IV_INL double lo9(double x) { return iv_lo9(x); }
static IV_INL double hi9(double x) { return iv_hi9(x); }

static long nfail = 0;
static iv PI, C1, C2, SQ3;

static iv tail_of(iv t) { double m = iv_mul_ru(2.0, mag(t)); return iv_mk(-m, m); }

#define KSER 70
static void airy_at(double x, iv *Ai, iv *Aip, iv *Bi, iv *Bip)
{
  iv z = pt(-x), z2 = mul(z, z), z3 = mul(z2, z), t, s, f, g, fp, gp;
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

static iv divp2(iv a, iv b)
{
  if (b.lo > 0.0 || b.hi < 0.0) return divp(a, b);
  nfail++; return iv_mk(-1e300, 1e300);
}

static iv theta_box(iv A, iv B)
{
  iv th, half = divp(PI, pt(2.0));
  if (A.lo > 0.0 || A.hi < 0.0) {
    th = iatan(divp2(B, A));
    if (A.hi < 0.0) th = add(th, PI);
    return th;
  }
  if (B.lo > 0.0) return sub(half, iatan(divp2(A, B)));
  if (B.hi < 0.0) return sub(sub(pt(0.0), half), iatan(divp2(A, B)));
  nfail++; return iv_mk(-10.0, 10.0);
}

static int contains(iv a, iv b) { return a.lo <= b.hi && a.hi >= b.lo; }

static void part1(void)
{
  const double X0 = 10.0, H = 1.0 / 4096.0;
  const int NC = 40960;
  iv invpi = divp(pt(1.0), PI), pi4 = divp(PI, pt(4.0)), two3 = divp(pt(2.0), pt(3.0));
  iv Ai, Aip, Bi, Bip, w, th, raw, om, omp, d, z, zp, D;
  double supD = -1e300, infD = 1e300, maxinc = 0.0;
  iv omega0 = neg(divp(PI, pt(12.0)));
  int i; long nwr = 0, nbr = 0;
  iv pA = pt(0.0), pB = pt(0.0), pAp = pt(0.0), pBp = pt(0.0);
  omp = pt(0.0);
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
      double den = iv_sub_rd(1.0, iv_mul_ru(iv_mul_ru(X0, H), iv_mul_ru(H, 0.5)));
      double YA = iv_div_ru(iv_add_ru(mag(pA), iv_mul_ru(H, mag(pAp))), den);
      double YB = iv_div_ru(iv_add_ru(mag(pB), iv_mul_ru(H, mag(pBp))), den);
      double c2 = iv_mul_ru(iv_mul_ru(H, H), iv_mul_ru(0.5, X0));
      double migA = iv_sub_rd(iv_sub_rd(iabs(pA).lo, iv_mul_ru(H, mag(pAp))), iv_mul_ru(c2, YA));
      double migB = iv_sub_rd(iv_sub_rd(iabs(pB).lo, iv_mul_ru(H, mag(pBp))), iv_mul_ru(c2, YB));
      double M2lo, incB;
      if (migA < 0.0) migA = 0.0;
      if (migB < 0.0) migB = 0.0;
      M2lo = iv_add_rd(iv_mul_rd(migA, migA), iv_mul_rd(migB, migB));
      if (!(M2lo > 0.0)) { nfail++; incB = 1e300; }
      else incB = iv_div_ru(H, iv_mul_rd(PI.lo, M2lo));
      if (!(incB < iv_mul_rd(PI.lo, 0.5))) nfail++;
      if (incB > maxinc) maxinc = incB;
      {
        double mid = 0.5 * (omp.lo + omp.hi) - 0.5 * (raw.lo + raw.hi);
        double n = iv_floor(mid / (2.0 * IV_PI_LO) + 0.5);
        om = add(raw, mul(pt(2.0 * n), PI));
      }
      d = sub(om, omp);
      if (!(d.lo > -PI.lo && d.hi < PI.lo)) { nfail++; nbr++; }
      z = mul(two3, mul(pt(x - H), isqrt(pt(x - H))));
      zp = mul(two3, mul(pt(x), isqrt(pt(x))));
      { double s = iv_sub_ru(om.hi, z.lo); if (s > supD) supD = s; }
      { double s = iv_sub_rd(omp.lo, zp.hi); if (s < infD) infD = s; }
    }
    omp = om; pA = Ai; pB = Bi; pAp = Aip; pBp = Bip;
  }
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
    double e0 = e0i.hi, wt = wi.hi, Kup, Klo, tau_tp, tau_v;
    zp = mul(two3, mul(pt(X0), sx));
    D = sub(omp, zp);
    Kup = supD; if (iv_add_ru(iv_add_ru(D.hi, e0), wt) > Kup) Kup = iv_add_ru(iv_add_ru(D.hi, e0), wt);
    Klo = infD; if (iv_sub_rd(iv_sub_rd(D.lo, e0), wt) < Klo) Klo = iv_sub_rd(iv_sub_rd(D.lo, e0), wt);
    tau_tp = add(pt(0.25), divp(pt(Kup), PI)).hi;
    tau_v = divp(sub(pt(Kup), pt(Klo)), PI).hi;
    IV_PRINTF("P1 grid [0,%g] h=1/4096 cells=%d KSER=%d wronskian_fail=%ld branch_fail=%ld max_inc=%.3e\n",
              X0, NC, KSER, nwr, nbr, maxinc);
    IV_PRINTF("P1 D(X0)=[%.12f,%.12f] e0<=%.6e w<=%.6e supD_grid=%.12f infD_grid=%.12f\n",
              D.lo, D.hi, e0, wt, supD, infD);
    IV_PRINTF("P1 K_up<=%.9f K_lo>=%.9f  tau_TP=1/4+K_up/pi<=%.9f  tau_V=(K_up-K_lo)/pi<=%.9f\n",
              hi9(Kup), lo9(Klo), hi9(tau_tp), hi9(tau_v));
  }
}

int main(void)
{
  iv_init_rounding();
  PI = iv_pi_iv();
  C1 = iv_mk(0.3550280538878171, 0.3550280538878174);
  C2 = iv_mk(0.2588194037928066, 0.2588194037928070);
  SQ3 = isqrt(pt(3.0));
  IV_PRINTF("pass7_radial_lemma_b_cert (zero-libm): Airy soft-wall constants\n");
  part1();
  IV_PRINTF("nfail = %ld\n", nfail);
  return nfail ? 1 : 0;
}
