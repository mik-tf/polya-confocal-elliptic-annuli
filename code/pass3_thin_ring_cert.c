/* pass3_thin_ring_cert.c : Pass 3, thin confocal ring, frozen-width lattice constant.
 *
 * Certifies  c0 = inf_{x >= 1} D1(x)/x,   D1(x) = pi x^2/4 - sum_{1<=n<=x} sqrt(x^2 - n^2),
 * by branch and bound on [1, X0] plus the analytic tail lemma (proved in the Pass 3 note):
 *   D1(x) >= x/2 - (1-s) sqrt(s(2x-s))/2 >= x/2 - sqrt(2x)/(3 sqrt 3),   s = x - floor(x),
 * so D1(x)/x >= 1/2 - sqrt(2)/(3 sqrt(3) sqrt(x)) on [X0, inf).
 * Cell enclosure on [a,b]: pi x^2/4 and the lattice sum S(x) are both nondecreasing in x, so
 *   pi a^2/4 - S(b) <= D1(x) <= pi b^2/4 - S(a).
 * Then certifies the frozen-model consequences
 *   D1(x) >= c0 x - c0^2/pi for all x >= 0, and the per-row constant
 *   c_row(mu) = c0 * I(mu)/cosh(mu),  I(mu) = int_0^{2 pi} sqrt(sinh^2 mu + sin^2 eta) d eta,
 * so that h (W - N_model) >= rows * c_row(mu) - 2 c0^2 (rows = x_max = k h cosh(mu)/pi).
 * Arithmetic: round to nearest, each op widened outward by 1 ulp (sqrt IEEE exact),
 * libm sinh/cosh/sin widened by 4 ulps (glibc < 4 ulp assumed).
 * Build: cc -std=c99 -O0|-O2 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -lm
 */
#include <stdio.h>
#include <math.h>

typedef struct { double lo, hi; } iv;
static double dn1(double x) { return nextafter(x, -INFINITY); }
static double up1(double x) { return nextafter(x, INFINITY); }
static double dn4(double x) { return dn1(dn1(dn1(dn1(x)))); }
static double up4(double x) { return up1(up1(up1(up1(x)))); }
static iv pt(double a) { iv r; r.lo = a; r.hi = a; return r; }
static iv add(iv a, iv b) { iv r; r.lo = dn1(a.lo + b.lo); r.hi = up1(a.hi + b.hi); return r; }
static iv sub(iv a, iv b) { iv r; r.lo = dn1(a.lo - b.hi); r.hi = up1(a.hi - b.lo); return r; }
static iv mul(iv a, iv b) {
    double p[4]; int i; iv r;
    p[0] = a.lo * b.lo; p[1] = a.lo * b.hi; p[2] = a.hi * b.lo; p[3] = a.hi * b.hi;
    r.lo = p[0]; r.hi = p[0];
    for (i = 1; i < 4; i++) { if (p[i] < r.lo) r.lo = p[i]; if (p[i] > r.hi) r.hi = p[i]; }
    r.lo = dn1(r.lo); r.hi = up1(r.hi); return r;
}
static iv divp(iv a, iv b) { iv inv; inv.lo = dn1(1.0 / b.hi); inv.hi = up1(1.0 / b.lo); return mul(a, inv); }
static iv isqrt(iv a) { iv r; r.lo = a.lo <= 0 ? 0.0 : dn1(sqrt(a.lo)); r.hi = up1(sqrt(a.hi)); return r; }

static iv PI;

/* lattice sum S at a point x: enclosure */
static iv S(double x) {
    iv s = pt(0.0), X2 = mul(pt(x), pt(x)); int n;
    for (n = 1; n <= (int)floor(x); n++) {
        iv d = sub(X2, pt((double)n * n));
        if (d.lo < 0) d.lo = 0;
        s = add(s, isqrt(d));
    }
    return s;
}
static iv quarterpi_sq(double x) { return mul(mul(PI, pt(0.25)), mul(pt(x), pt(x))); }

/* enclosure of D1(x)/x on [a,b], 1 <= a <= b */
static iv enc(double a, double b) {
    iv lo = sub(quarterpi_sq(a), S(b)), hi = sub(quarterpi_sq(b), S(a)), r;
    r.lo = lo.lo >= 0 ? dn1(lo.lo / b) : dn1(lo.lo / a);
    r.hi = hi.hi >= 0 ? up1(hi.hi / a) : up1(hi.hi / b);
    return r;
}

static double Ubest, Lleaf, argbest; static long ncells;
static void search(double a, double b, int depth) {
    iv e = enc(a, b);
    ncells++;
    if (e.lo >= Ubest) { return; }
    if (b - a < 1e-10 || depth > 60) { if (e.lo < Lleaf) Lleaf = e.lo; return; }
    {
        double m = 0.5 * (a + b); iv p = enc(m, m);
        if (p.hi < Ubest) { Ubest = p.hi; argbest = m; }
        search(a, m, depth + 1); search(m, b, depth + 1);
    }
}

/* I(mu) = int_0^{2pi} g, g(eta) = sqrt(s^2 + sin^2 eta) increasing on [0, pi/2]: I = 4 int_0^{pi/2} g.
   Lower/upper Riemann sums with M cells, sin enclosed with 4-ulp widening. */
static iv Ig(double mu, int M) {
    iv sh, s2, lo = pt(0.0), hi = pt(0.0), h, half, r; int i;
    sh.lo = dn4(sinh(mu)); sh.hi = up4(sinh(mu)); if (mu == 0.0) { sh.lo = 0; sh.hi = 0; }
    s2 = mul(sh, sh);
    half = mul(PI, pt(0.5));
    h = divp(half, pt((double)M));
    for (i = 0; i < M; i++) {
        iv t0 = mul(h, pt((double)i)), t1 = mul(h, pt((double)(i + 1)));
        double sl = dn4(sin(t0.lo)), su = up4(sin(t1.hi));
        iv sinl, sinu, gl, gu;
        if (sl < 0) sl = 0;
        if (su > 1) su = 1;
        sinl = pt(sl); sinu = pt(su);
        gl = isqrt(add(s2, mul(sinl, sinl)));
        gu = isqrt(add(s2, mul(sinu, sinu)));
        lo = add(lo, pt(gl.lo)); hi = add(hi, pt(gu.hi));
    }
    r.lo = mul(mul(lo, h), pt(4.0)).lo; r.hi = mul(mul(hi, h), pt(4.0)).hi;
    return r;
}

int main(void) {
    const double X0 = 16.0;
    iv tail, c0, cc, k, I, ch, crow; double mus[6] = {0.0, 0.01, 0.1, 0.5, 1.0, 2.0}; int i;
    PI.lo = 3.141592653589793; PI.hi = up1(3.141592653589793);

    /* tail: 1/2 - sqrt(2)/(3 sqrt 3 sqrt X0) */
    k = divp(isqrt(pt(2.0)), mul(pt(3.0), isqrt(pt(3.0))));
    tail = sub(pt(0.5), divp(k, isqrt(pt(X0))));

    Ubest = enc(1.0, 1.0).hi; argbest = 1.0; Lleaf = 1e300; ncells = 0;
    search(1.0, X0, 0);
    c0.hi = Ubest; c0.lo = Lleaf < Ubest ? Lleaf : Ubest;
    if (tail.lo < c0.lo) c0.lo = tail.lo; /* never triggers if tail is the larger bound */

    printf("pass3_thin_ring_cert  X0=%.1f  cells=%ld\n", X0, ncells);
    printf("tail lemma: D1(x)/x >= 1/2 - (sqrt2/(3 sqrt3))/sqrt(x) >= %.12f on [X0,inf), constant %.12f\n", tail.lo, k.hi);
    printf("D1(1)/1 = pi/4 : [%.12f, %.12f]\n", enc(1.0, 1.0).lo, enc(1.0, 1.0).hi);
    printf("CERTIFIED c0 = inf_{x>=1} D1(x)/x in [%.12f, %.12f], attained near x = %.8f\n", c0.lo, c0.hi, argbest);
    printf("CERTIFIED c0 >= 0.38 : %s\n", c0.lo >= 0.38 ? "YES" : "NO");
    cc = divp(mul(pt(c0.hi), pt(c0.hi)), PI);
    printf("CERTIFIED D1(x) >= c0 x - c0^2/pi for all x >= 0 (x < 4c0/pi uses D1 = pi x^2/4); c0^2/pi <= %.12f\n", cc.hi);
    printf("frozen-model per-row constant c_row(mu) = c0 I(mu)/cosh(mu), finite-row loss 2 c0^2 <= %.12f per (h(W-N))\n",
           mul(pt(2.0), mul(pt(c0.hi), pt(c0.hi))).hi);
    printf("  mu      I(mu) encl                      c_row(mu) lower   (Fable advisory, sampled)\n");
    for (i = 0; i < 6; i++) {
        double fab[6] = {2.0083, 2.0087, 2.0413, 2.3829, 2.7850, 2.9142};
        I = Ig(mus[i], 200000);
        ch.lo = dn4(cosh(mus[i])); ch.hi = up4(cosh(mus[i]));
        crow = divp(mul(pt(c0.lo), I), ch);
        printf("  %-6.2f [%.9f, %.9f]   %.9f        %.4f\n", mus[i], I.lo, I.hi, crow.lo, fab[i]);
    }
    return 0;
}
