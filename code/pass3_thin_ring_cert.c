/* pass3_thin_ring_cert.c  (v2.0 zero-libm directed-rounding upgrade)
 *
 * Certifies c0 = inf_{x >= 1} D1(x)/x, D1(x) = pi x^2/4 - sum_{1<=n<=x} sqrt(x^2 - n^2),
 * by branch and bound on [1, X0] plus the analytic tail lemma:
 *   D1(x) >= x/2 - (1-s) sqrt(s(2x-s))/2 >= x/2 - sqrt(2x)/(3 sqrt 3), s = x - floor(x),
 * so D1(x)/x >= 1/2 - sqrt(2)/(3 sqrt(3) sqrt(x)) on [X0, inf).
 *
 * Arithmetic: zero-libm hardware IEEE-754 directed rounding via iv_zerolibm.h.
 * Build: gcc -std=c99 -O0|-O2 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -fno-builtin
 */
#include <stdio.h>
#include "iv_zerolibm.h"

#define IV_PRINTF(...) do { iv_set_nearest(); printf(__VA_ARGS__); iv_set_upward(); } while (0)

static IV_INL iv pt(double a) { return iv_pt(a); }
static IV_INL iv add(iv a, iv b) { return iv_add(a, b); }
static IV_INL iv sub(iv a, iv b) { return iv_sub(a, b); }
static IV_INL iv mul(iv a, iv b) { return iv_mul(a, b); }
static IV_INL iv divp(iv a, iv b) { return iv_div(a, b); }
static IV_INL iv isqrt(iv a) { return iv_sqrt(a); }

static iv PI;

static iv S(double x) {
    iv s = pt(0.0), X2 = mul(pt(x), pt(x)); int n;
    for (n = 1; n <= (int)iv_floor(x); n++) {
        iv d = sub(X2, pt((double)n * n));
        if (d.lo < 0.0) d.lo = 0.0;
        s = add(s, isqrt(d));
    }
    return s;
}
static iv quarterpi_sq(double x) { return mul(mul(PI, pt(0.25)), mul(pt(x), pt(x))); }

static iv enc(double a, double b) {
    iv lo = sub(quarterpi_sq(a), S(b)), hi = sub(quarterpi_sq(b), S(a)), r;
    r.lo = lo.lo >= 0.0 ? iv_div_rd(lo.lo, b) : iv_div_rd(lo.lo, a);
    r.hi = hi.hi >= 0.0 ? iv_div_ru(hi.hi, a) : iv_div_ru(hi.hi, b);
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

static iv Ig(double mu, int M) {
    iv sh = mu == 0.0 ? pt(0.0) : iv_sinh(pt(mu));
    iv s2 = mul(sh, sh), lo = pt(0.0), hi = pt(0.0), half = mul(PI, pt(0.5)), h = divp(half, pt((double)M)), r;
    int i;
    for (i = 0; i < M; i++) {
        iv t0 = mul(h, pt((double)i)), t1 = mul(h, pt((double)(i + 1)));
        iv s0, c0, s1, c1, sinl, sinu, gl, gu;
        double sl, su;
        if (t0.lo <= 0.0) sl = 0.0;
        else { iv_sincos_pt_q1(t0.lo, &s0, &c0); sl = s0.lo; }
        if (t1.hi >= 1.5707963267948965) su = 1.0;
        else { iv_sincos_pt_q1(t1.hi, &s1, &c1); su = s1.hi; if (su > 1.0) su = 1.0; }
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
    iv_init_rounding();
    PI = iv_pi_iv();

    k = divp(isqrt(pt(2.0)), mul(pt(3.0), isqrt(pt(3.0))));
    tail = sub(pt(0.5), divp(k, isqrt(pt(X0))));

    Ubest = enc(1.0, 1.0).hi; argbest = 1.0; Lleaf = 1e300; ncells = 0;
    search(1.0, X0, 0);
    c0.hi = Ubest; c0.lo = Lleaf < Ubest ? Lleaf : Ubest;
    if (tail.lo < c0.lo) c0.lo = tail.lo;

    IV_PRINTF("pass3_thin_ring_cert (zero-libm)  X0=%.1f  cells=%ld\n", X0, ncells);
    IV_PRINTF("tail lemma: D1(x)/x >= 1/2 - (sqrt2/(3 sqrt3))/sqrt(x) >= %.12f on [X0,inf), constant %.12f\n", tail.lo, k.hi);
    IV_PRINTF("D1(1)/1 = pi/4 : [%.12f, %.12f]\n", enc(1.0, 1.0).lo, enc(1.0, 1.0).hi);
    IV_PRINTF("CERTIFIED c0 = inf_{x>=1} D1(x)/x in [%.12f, %.12f], attained near x = %.8f\n", c0.lo, c0.hi, argbest);
    IV_PRINTF("CERTIFIED c0 >= 0.38 : %s\n", c0.lo >= 0.38 ? "YES" : "NO");
    cc = divp(mul(pt(c0.hi), pt(c0.hi)), PI);
    IV_PRINTF("CERTIFIED D1(x) >= c0 x - c0^2/pi for all x >= 0; c0^2/pi <= %.12f\n", cc.hi);
    IV_PRINTF("frozen-model per-row constant c_row(mu) = c0 I(mu)/cosh(mu), finite-row loss 2 c0^2 <= %.12f per (h(W-N))\n",
              mul(pt(2.0), mul(pt(c0.hi), pt(c0.hi))).hi);
    IV_PRINTF("  mu      I(mu) encl                      c_row(mu) lower\n");
    for (i = 0; i < 6; i++) {
        I = Ig(mus[i], 200000);
        ch = iv_cosh_pos(pt(mus[i]));
        crow = divp(mul(pt(c0.lo), I), ch);
        IV_PRINTF("  %-6.2f [%.9f, %.9f]   %.9f\n", mus[i], I.lo, I.hi, crow.lo);
    }
    return 0;
}
