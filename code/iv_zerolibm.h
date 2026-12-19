/* iv_zerolibm.h : Zero-libm IEEE-754 hardware-directed-rounding C99 interval arithmetic.
 *
 * Compilation contract (MT-401):
 *   gcc -std=c99 -O0|-O2 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -fno-builtin ...
 *   (NO -lm flag: `readelf -d` must show zero libm.so.6, `objdump -d` must show 0 FMA,
 *    and -O0 / -O2 runs must produce byte-identical stdout.)
 *
 * Directed rounding:
 *   Call iv_init_rounding() once at startup (after parsing CLI arguments) to set x86_64
 *   SSE MXCSR rounding mode to FE_UPWARD (toward +infinity).  Under FE_UPWARD:
 *     RU(a + b) = a + b,          RD(a + b) = -((-a) + (-b)),
 *     RU(a - b) = a - b,          RD(a - b) = -(b - a),
 *     RU(a * b) = a * b,          RD(a * b) = -((-a) * b),
 *     RU(a / b) = a / b,          RD(a / b) = -((-a) / b),
 *     RU(sqrt(x)) = sqrtsd(x),    RD(sqrt(x)) = (r*r == x) ? r : prev_double(r).
 *   Around stdio formatting (printf/fprintf), call iv_set_nearest() before and
 *   iv_set_upward() after so libc decimal formatting uses standard round-to-nearest.
 *
 * Every transcendental function (exp, log, sinh, cosh, tanh, sin, cos, cot, atan,
 * asinh, cbrt) is implemented purely in directed-rounding interval arithmetic from
 * range-reduced Taylor series with explicit analytic remainder bounds, or verified
 * monotonicity inversion (cbrt), with zero libm calls.
 *
 * Signed-by: mik-tf <mik-tf@noreply.invalid>
 */
#ifndef IV_ZEROLIBM_H
#define IV_ZEROLIBM_H

#include <stdint.h>
#include <string.h>

#define IV_INL __inline__ __attribute__((always_inline))

typedef struct { double lo, hi; } iv;

/* Exact IEEE-754 bit helpers (zero libm) */
static IV_INL uint64_t iv_d2u(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
static IV_INL double iv_u2d(uint64_t u) { double x; memcpy(&x, &u, 8); return x; }

#define IV_INF_VAL (iv_u2d(0x7ff0000000000000ULL))
#define IV_PI_LO   0x1.921fb54442d18p+1
#define IV_PI_HI   0x1.921fb54442d19p+1
#define IV_LN2_LO  0x1.62e42fefa39efp-1
#define IV_LN2_HI  0x1.62e42fefa39f0p-1

static IV_INL int iv_isfinite(double x) {
    return (iv_d2u(x) & 0x7ff0000000000000ULL) != 0x7ff0000000000000ULL;
}
static IV_INL double iv_fabs(double x) {
    return iv_u2d(iv_d2u(x) & 0x7fffffffffffffffULL);
}
static IV_INL double iv_bit_up1(double x) {
    uint64_t u = iv_d2u(x);
    if (!iv_isfinite(x)) return x;
    if ((u & 0x7fffffffffffffffULL) == 0ULL) return iv_u2d(0x0000000000000001ULL);
    if (x > 0.0) return iv_u2d(u + 1ULL);
    return iv_u2d(u - 1ULL);
}
static IV_INL double iv_bit_dn1(double x) {
    uint64_t u = iv_d2u(x);
    if (!iv_isfinite(x)) return x;
    if ((u & 0x7fffffffffffffffULL) == 0ULL) return iv_u2d(0x8000000000000001ULL);
    if (x > 0.0) return iv_u2d(u - 1ULL);
    return iv_u2d(u + 1ULL);
}

/* Exact IEEE-754 floor / ceil / ldexp (zero libm) */
static IV_INL double iv_floor(double x) {
    uint64_t u = iv_d2u(x);
    int sign = (int)(u >> 63);
    int exp = (int)((u >> 52) & 0x7ffU) - 1023;
    if (exp >= 52) return x; /* already integral, inf, or NaN */
    if (exp < 0) {
        if ((u & 0x7fffffffffffffffULL) == 0ULL) return x;
        return sign ? -1.0 : 0.0;
    }
    {
        uint64_t mask = (1ULL << (52 - exp)) - 1ULL;
        uint64_t frac = u & mask;
        uint64_t trunc_u = u & ~mask;
        if (frac == 0ULL) return x;
        if (sign) {
            /* trunc_u is toward zero (greater than x); subtract 1 = increment magnitude */
            trunc_u += (1ULL << (52 - exp));
        }
        return iv_u2d(trunc_u);
    }
}
static IV_INL double iv_ceil(double x) {
    return -iv_floor(-x);
}

/* x86_64 SSE MXCSR rounding mode control (zero libm) */
static IV_INL void iv_set_upward(void) {
    unsigned int mxcsr;
    __asm__ __volatile__("stmxcsr %0" : "=m"(mxcsr));
    mxcsr = (mxcsr & ~0x6000u) | 0x4000u; /* round toward +infinity */
    __asm__ __volatile__("ldmxcsr %0" : : "m"(mxcsr));
}
static IV_INL void iv_set_nearest(void) {
    unsigned int mxcsr;
    __asm__ __volatile__("stmxcsr %0" : "=m"(mxcsr));
    mxcsr = (mxcsr & ~0x6000u); /* round to nearest even */
    __asm__ __volatile__("ldmxcsr %0" : : "m"(mxcsr));
}
static IV_INL void iv_init_rounding(void) {
    iv_set_upward();
}

/* Optimization barrier preventing compile-time RN constant-folding under -O2 */
static IV_INL double iv_op(double x) {
    __asm__("" : "+x"(x));
    return x;
}

/* Hardware directed-rounding scalar ops (requires FE_UPWARD active) */
static IV_INL double iv_add_ru(double a, double b) { return iv_op(a) + iv_op(b); }
static IV_INL double iv_add_rd(double a, double b) { return -(iv_op(-a) + iv_op(-b)); }
static IV_INL double iv_sub_ru(double a, double b) { return iv_op(a) - iv_op(b); }
static IV_INL double iv_sub_rd(double a, double b) { return -(iv_op(b) - iv_op(a)); }
static IV_INL double iv_mul_ru(double a, double b) { return iv_op(a) * iv_op(b); }
static IV_INL double iv_mul_rd(double a, double b) { return -(iv_op(-a) * iv_op(b)); }
static IV_INL double iv_div_ru(double a, double b) { return iv_op(a) / iv_op(b); }
static IV_INL double iv_div_rd(double a, double b) { return -(iv_op(-a) / iv_op(b)); }

static IV_INL double iv_ldexp_ru(double x, int e) {
    if (x == 0.0 || !iv_isfinite(x) || e == 0) return x;
    while (e > 500) { x = iv_mul_ru(x, 0x1p+500); e -= 500; }
    while (e < -500) { x = iv_mul_ru(x, 0x1p-500); e += 500; }
    {
        uint64_t scale_u = (uint64_t)(e + 1023) << 52;
        return iv_mul_ru(x, iv_u2d(scale_u));
    }
}
static IV_INL double iv_ldexp_rd(double x, int e) {
    if (x == 0.0 || !iv_isfinite(x) || e == 0) return x;
    while (e > 500) { x = iv_mul_rd(x, 0x1p+500); e -= 500; }
    while (e < -500) { x = iv_mul_rd(x, 0x1p-500); e += 500; }
    {
        uint64_t scale_u = (uint64_t)(e + 1023) << 52;
        return iv_mul_rd(x, iv_u2d(scale_u));
    }
}
static IV_INL double iv_ldexp(double x, int e) { return iv_ldexp_ru(x, e); }

static IV_INL double iv_sqrt_ru(double x) {
    double r;
    if (!(x > 0.0)) return 0.0;
    __asm__("sqrtsd %1, %0" : "=x"(r) : "x"(x));
    return r;
}
static IV_INL double iv_sqrt_rd(double x) {
    double r;
    if (!(x > 0.0)) return 0.0;
    __asm__("sqrtsd %1, %0" : "=x"(r) : "x"(x));
    if (!iv_isfinite(r)) return r;
    /* Under FE_UPWARD, r >= sqrt(x) and r*r >= exact r^2 >= x; equality iff exact. */
    if (iv_mul_ru(r, r) == x) return r;
    return iv_bit_dn1(r);
}

/* Basic interval constructors and arithmetic */
static IV_INL iv iv_pt(double a) { iv r; r.lo = a; r.hi = a; return r; }
static IV_INL iv iv_mk(double a, double b) { iv r; r.lo = a; r.hi = b; return r; }
static IV_INL iv iv_neg(iv a) { iv r; r.lo = -a.hi; r.hi = -a.lo; return r; }
static IV_INL iv iv_add(iv a, iv b) { iv r; r.lo = iv_add_rd(a.lo, b.lo); r.hi = iv_add_ru(a.hi, b.hi); return r; }
static IV_INL iv iv_sub(iv a, iv b) { iv r; r.lo = iv_sub_rd(a.lo, b.hi); r.hi = iv_sub_ru(a.hi, b.lo); return r; }
static IV_INL iv iv_mul(iv a, iv b) {
    if (a.lo >= 0.0 && b.lo >= 0.0) {
        return iv_mk(iv_mul_rd(a.lo, b.lo), iv_mul_ru(a.hi, b.hi));
    }
    {
        double d1 = iv_mul_rd(a.lo, b.lo), d2 = iv_mul_rd(a.lo, b.hi);
        double d3 = iv_mul_rd(a.hi, b.lo), d4 = iv_mul_rd(a.hi, b.hi);
        double u1 = iv_mul_ru(a.lo, b.lo), u2 = iv_mul_ru(a.lo, b.hi);
        double u3 = iv_mul_ru(a.hi, b.lo), u4 = iv_mul_ru(a.hi, b.hi);
        double mn = d1, mx = u1;
        if (d2 < mn) mn = d2;
        if (d3 < mn) mn = d3;
        if (d4 < mn) mn = d4;
        if (u2 > mx) mx = u2;
        if (u3 > mx) mx = u3;
        if (u4 > mx) mx = u4;
        return iv_mk(mn, mx);
    }
}
static IV_INL iv iv_sqr(iv a) {
    if (a.lo >= 0.0) return iv_mk(iv_mul_rd(a.lo, a.lo), iv_mul_ru(a.hi, a.hi));
    if (a.hi <= 0.0) return iv_mk(iv_mul_rd(a.hi, a.hi), iv_mul_ru(a.lo, a.lo));
    {
        double u1 = iv_mul_ru(a.lo, a.lo), u2 = iv_mul_ru(a.hi, a.hi);
        return iv_mk(0.0, u1 > u2 ? u1 : u2);
    }
}
static IV_INL iv iv_div(iv a, iv b) {
    /* Caller guarantees 0 not in [b.lo, b.hi]; exact sign-dispatched 2-div fast paths */
    if (b.lo > 0.0) {
        if (a.lo >= 0.0) return iv_mk(iv_div_rd(a.lo, b.hi), iv_div_ru(a.hi, b.lo));
        if (a.hi <= 0.0) return iv_mk(iv_div_rd(a.lo, b.lo), iv_div_ru(a.hi, b.hi));
        return iv_mk(iv_div_rd(a.lo, b.lo), iv_div_ru(a.hi, b.lo));
    }
    if (b.hi < 0.0) {
        if (a.lo >= 0.0) return iv_mk(iv_div_rd(a.hi, b.hi), iv_div_ru(a.lo, b.lo));
        if (a.hi <= 0.0) return iv_mk(iv_div_rd(a.hi, b.lo), iv_div_ru(a.lo, b.hi));
        return iv_mk(iv_div_rd(a.hi, b.hi), iv_div_ru(a.lo, b.hi));
    }
    return iv_mk(-IV_INF_VAL, IV_INF_VAL);
}
static IV_INL iv iv_sqrt(iv a) {
    return iv_mk(a.lo > 0.0 ? iv_sqrt_rd(a.lo) : 0.0, a.hi > 0.0 ? iv_sqrt_ru(a.hi) : 0.0);
}
static IV_INL iv iv_pi_iv(void) { return iv_mk(IV_PI_LO, IV_PI_HI); }
static IV_INL iv iv_ln2_iv(void) { return iv_mk(IV_LN2_LO, IV_LN2_HI); }
static IV_INL double iv_mag(iv a) { double u = iv_fabs(a.lo), v = iv_fabs(a.hi); return u > v ? u : v; }

/* Exact decimal display rounding (zero libm) */
static IV_INL double iv_lo9(double x) { return iv_div_rd(iv_floor(iv_mul_rd(x, 1e9)), 1e9); }
static IV_INL double iv_hi9(double x) { return iv_div_ru(iv_ceil(iv_mul_ru(x, 1e9)), 1e9); }

/* ============================================================================
 * Certified zero-libm transcendental interval enclosures
 * ============================================================================ */

/* cbrt(x) for x >= 0: uncertified Newton guess, then certified via x in [lo^3, hi^3] */
static double iv_cbrt_pt_lo(double x) {
    if (!(x > 0.0)) return 0.0;
    if (!iv_isfinite(x)) return x;
    {
        uint64_t u = iv_d2u(x);
        int exp = (int)((u >> 52) & 0x7ffU) - 1023;
        int q = exp >= 0 ? exp / 3 : -((-exp + 2) / 3);
        double r = iv_ldexp(1.0, q);
        int k;
        for (k = 0; k < 12; k++) {
            double r2 = r * r;
            if (r2 == 0.0) break;
            r = (2.0 * r + x / r2) * (1.0 / 3.0);
        }
        r = iv_bit_dn1(iv_bit_dn1(r));
        if (r < 0.0) r = 0.0;
        while (r > 0.0 && iv_mul_ru(iv_mul_ru(r, r), r) > x) {
            double r_next = iv_mul_rd(r, 0.999999999999);
            if (iv_mul_ru(iv_mul_ru(r_next, r_next), r_next) > x) r = r_next;
            else r = iv_bit_dn1(r);
        }
        /* Tighten upward while keeping cube_ru(r) <= x */
        for (k = 0; k < 8; k++) {
            double r_up = iv_bit_up1(r);
            if (iv_mul_ru(iv_mul_ru(r_up, r_up), r_up) <= x) r = r_up;
            else break;
        }
        return r;
    }
}
static double iv_cbrt_pt_hi(double x) {
    if (!(x > 0.0)) return 0.0;
    if (!iv_isfinite(x)) return x;
    {
        double r = iv_cbrt_pt_lo(x);
        if (iv_mul_rd(iv_mul_rd(r, r), r) >= x) return r;
        r = iv_bit_up1(r);
        while (iv_mul_rd(iv_mul_rd(r, r), r) < x) r = iv_bit_up1(r);
        return r;
    }
}
static IV_INL iv iv_cbrt(iv a) {
    return iv_mk(iv_cbrt_pt_lo(a.lo), iv_cbrt_pt_hi(a.hi));
}

/* exp(x) via range reduction x = m*ln(2) + r, |r| <= 0.35, precomputed 1/k! (zero divisions!) */
static iv iv_exp_pt(double x) {
    static const iv IF[15] = {
        { 0x1.0000000000000p-1,  0x1.0000000000000p-1  }, /* 1/2!  */
        { 0x1.5555555555555p-3,  0x1.5555555555556p-3  }, /* 1/3!  */
        { 0x1.5555555555555p-5,  0x1.5555555555556p-5  }, /* 1/4!  */
        { 0x1.1111111111111p-7,  0x1.1111111111112p-7  }, /* 1/5!  */
        { 0x1.6c16c16c16c16p-10, 0x1.6c16c16c16c17p-10 }, /* 1/6!  */
        { 0x1.a01a01a01a01ap-13, 0x1.a01a01a01a01bp-13 }, /* 1/7!  */
        { 0x1.a01a01a01a01ap-16, 0x1.a01a01a01a01bp-16 }, /* 1/8!  */
        { 0x1.71de3a556c733p-19, 0x1.71de3a556c734p-19 }, /* 1/9!  */
        { 0x1.27e4fb7789f5cp-22, 0x1.27e4fb7789f5dp-22 }, /* 1/10! */
        { 0x1.ae64567f544e3p-26, 0x1.ae64567f544e4p-26 }, /* 1/11! */
        { 0x1.1eed8eff8d897p-29, 0x1.1eed8eff8d898p-29 }, /* 1/12! */
        { 0x1.6124613a86d09p-33, 0x1.6124613a86d0ap-33 }, /* 1/13! */
        { 0x1.93974a8c07c9dp-37, 0x1.93974a8c07c9ep-37 }, /* 1/14! */
        { 0x1.ae7f3e733b81fp-41, 0x1.ae7f3e733b820p-41 }, /* 1/15! */
        { 0x1.ae7f3e733b81fp-45, 0x1.ae7f3e733b820p-45 }  /* 1/16! = (1/15!)/16 exact shift */
    };
    if (x > 709.0) return iv_mk(1e307, IV_INF_VAL);
    if (x < -745.0) return iv_mk(0.0, iv_u2d(0x0000000000000001ULL));
    {
        double mf = iv_floor(x * 1.4426950408889634 + 0.5);
        int m = (int)mf;
        iv r = iv_sub(iv_pt(x), iv_mul(iv_pt(mf), iv_ln2_iv()));
        iv s = IF[14];
        int k;
        for (k = 13; k >= 0; k--) {
            s = iv_add(IF[k], iv_mul(r, s));
        }
        s = iv_add(iv_pt(1.0), iv_mul(r, iv_add(iv_pt(1.0), iv_mul(r, s))));
        /* Remainder bound: |r| <= R <= 1 => |rem| <= 3 R^17 / 17! */
        {
            double R = iv_mag(r);
            double R2 = iv_mul_ru(R, R);
            double R4 = iv_mul_ru(R2, R2);
            double R8 = iv_mul_ru(R4, R4);
            double R17 = iv_mul_ru(iv_mul_ru(R8, R8), R);
            double rem = iv_mul_ru(R17, 8.434371789e-15); /* > 3 / 17! = 8.43437178825e-15 */
            s = iv_add(s, iv_mk(-rem, rem));
            if (s.lo < 0.0) s.lo = 0.0;
        }
        return iv_mk(iv_ldexp_rd(s.lo, m), iv_ldexp_ru(s.hi, m));
    }
}
static IV_INL iv iv_exp(iv a) {
    iv l = iv_exp_pt(a.lo), h = iv_exp_pt(a.hi);
    return iv_mk(l.lo, h.hi);
}

/* sinh(x), cosh(x), tanh(x) */
static iv iv_sinh_pt(double x) {
    if (iv_fabs(x) <= 0.5) {
        /* Odd Taylor series up to x^17/17!; remainder <= cosh(0.5) |x|^19/19! <= 2 |x|^19 / 1.216451e17 */
        iv X = iv_pt(x), X2 = iv_sqr(X), s = iv_pt(1.0);
        int k;
        for (k = 8; k >= 1; k--) {
            double d = (double)(2 * k) * (double)(2 * k + 1);
            s = iv_add(iv_pt(1.0), iv_div(iv_mul(X2, s), iv_pt(d)));
        }
        s = iv_mul(X, s);
        {
            double R = iv_fabs(x);
            double R2 = iv_mul_ru(R, R), R4 = iv_mul_ru(R2, R2), R8 = iv_mul_ru(R4, R4);
            double R19 = iv_mul_ru(iv_mul_ru(R8, R8), iv_mul_ru(R2, R));
            double rem = iv_div_ru(iv_mul_ru(2.0, R19), 1.216451e17);
            return iv_add(s, iv_mk(-rem, rem));
        }
    }
    {
        iv e = iv_exp_pt(x);
        iv inv = iv_div(iv_pt(1.0), e);
        iv d = iv_sub(e, inv);
        return iv_mk(iv_ldexp_rd(d.lo, -1), iv_ldexp_ru(d.hi, -1));
    }
}
static IV_INL iv iv_sinh(iv a) {
    iv l = iv_sinh_pt(a.lo), h = iv_sinh_pt(a.hi);
    return iv_mk(l.lo, h.hi);
}
static iv iv_cosh_pt(double x) {
    double ax = iv_fabs(x);
    iv e = iv_exp_pt(ax);
    iv inv = iv_div(iv_pt(1.0), e);
    iv s = iv_add(e, inv);
    iv r = iv_mk(iv_ldexp_rd(s.lo, -1), iv_ldexp_ru(s.hi, -1));
    if (r.lo < 1.0) r.lo = 1.0;
    return r;
}
static IV_INL iv iv_cosh_pos(iv a) {
    /* a.lo >= 0 */
    iv l = iv_cosh_pt(a.lo), h = iv_cosh_pt(a.hi);
    iv r = iv_mk(l.lo, h.hi);
    if (r.lo < 1.0) r.lo = 1.0;
    return r;
}
static iv iv_tanh_pt_pos(double x) {
    if (x <= 0.0) return iv_pt(0.0);
    if (x >= 25.0) return iv_mk(iv_bit_dn1(1.0), 1.0); /* 1 - 2*e^(-50) > 1 - 2^-53 */
    {
        /* 2*x is exact for normal doubles in (0, 25); tanh(x) = (e^(2x) - 1)/(e^(2x) + 1) = 1 - 2/(e^(2x) + 1) */
        iv e = iv_exp_pt(iv_ldexp_ru(x, 1));
        /* If x <= 0.5, avoid cancellation in 1 - 2/(e+1) by using (e - 1)/(e + 1) = 1 - 2/(e+1) (both valid; (e-1)/(e+1) is tighter near 0) */
        iv r;
        if (x <= 0.5) {
            iv em1 = iv_sub(e, iv_pt(1.0));
            if (em1.lo < 0.0) em1.lo = 0.0;
            r = iv_div(em1, iv_add(e, iv_pt(1.0)));
        } else {
            r = iv_sub(iv_pt(1.0), iv_div(iv_pt(2.0), iv_add(e, iv_pt(1.0))));
        }
        if (r.lo < 0.0) r.lo = 0.0;
        if (r.hi > 1.0) r.hi = 1.0;
        return r;
    }
}
static IV_INL iv iv_tanh_pos(iv a) {
    iv l = iv_tanh_pt_pos(a.lo), h = iv_tanh_pt_pos(a.hi);
    return iv_mk(l.lo, h.hi);
}

/* log(x) for x > 0 via x = 2^m * y, y in [sqrt(2)/2, sqrt(2)], t = (y-1)/(y+1), |t| < 0.172 */
static iv iv_log_pt(double x) {
    uint64_t u;
    int m;
    double y;
    if (!(x > 0.0) || !iv_isfinite(x)) return iv_mk(-IV_INF_VAL, IV_INF_VAL);
    u = iv_d2u(x);
    m = (int)((u >> 52) & 0x7ffU) - 1023;
    if (m == -1023) {
        /* subnormal: normalize */
        x = iv_ldexp(x, 60);
        u = iv_d2u(x);
        m = (int)((u >> 52) & 0x7ffU) - 1023 - 60;
    }
    /* exact mantissa in [1, 2) */
    y = iv_u2d((u & 0x000fffffffffffffULL) | 0x3ff0000000000000ULL);
    if (y > 1.4142135623730951) {
        y *= 0.5;
        m += 1;
    }
    {
        iv Y = iv_pt(y);
        iv t = iv_div(iv_sub(Y, iv_pt(1.0)), iv_add(Y, iv_pt(1.0)));
        iv s = iv_sqr(t);
        iv acc = iv_div(iv_pt(1.0), iv_pt(19.0));
        int k;
        for (k = 8; k >= 0; k--) {
            acc = iv_add(iv_div(iv_pt(1.0), iv_pt((double)(2 * k + 1))), iv_mul(s, acc));
        }
        acc = iv_mul(iv_mk(iv_ldexp(t.lo, 1), iv_ldexp(t.hi, 1)), acc);
        /* Remainder: |rem| <= 2 |t|^21 / (21 (1 - t^2)) */
        {
            double T = iv_mag(t);
            double T2 = iv_mul_ru(T, T), T4 = iv_mul_ru(T2, T2), T8 = iv_mul_ru(T4, T4);
            double T21 = iv_mul_ru(iv_mul_ru(T8, T8), iv_mul_ru(T4, T));
            double den = iv_mul_rd(21.0, iv_sub_rd(1.0, T2));
            double rem = iv_div_ru(iv_mul_ru(2.0, T21), den);
            acc = iv_add(acc, iv_mk(-rem, rem));
        }
        return iv_add(iv_mul(iv_pt((double)m), iv_ln2_iv()), acc);
    }
}
static IV_INL iv iv_log(iv a) {
    iv l = iv_log_pt(a.lo), h = iv_log_pt(a.hi);
    return iv_mk(l.lo, h.hi);
}

/* asinh(x) = log(x + sqrt(x^2 + 1)) for x >= 0 */
static IV_INL iv iv_asinh_pos(iv a) {
    return iv_log(iv_add(a, iv_sqrt(iv_add(iv_sqr(a), iv_pt(1.0)))));
}

/* sin(x) and cos(x) for x in [0, pi/2] via quarter-angle u = x/4 <= 0.393,
 * exact precomputed 1/k! enclosures (zero divisions in Taylor loop) + 2 doublings */
static void iv_sincos_pt_q1(double x, iv *sout, iv *cout) {
    /* Exact 53-bit IEEE-754 enclosures of 1/k! for k = 2..15 */
    static const iv IF2  = { 0x1.0000000000000p-1,  0x1.0000000000000p-1  };
    static const iv IF3  = { 0x1.5555555555555p-3,  0x1.5555555555556p-3  };
    static const iv IF4  = { 0x1.5555555555555p-5,  0x1.5555555555556p-5  };
    static const iv IF5  = { 0x1.1111111111111p-7,  0x1.1111111111112p-7  };
    static const iv IF6  = { 0x1.6c16c16c16c16p-10, 0x1.6c16c16c16c17p-10 };
    static const iv IF7  = { 0x1.a01a01a01a01ap-13, 0x1.a01a01a01a01bp-13 };
    static const iv IF8  = { 0x1.a01a01a01a01ap-16, 0x1.a01a01a01a01bp-16 };
    static const iv IF9  = { 0x1.71de3a556c733p-19, 0x1.71de3a556c734p-19 };
    static const iv IF10 = { 0x1.27e4fb7789f5cp-22, 0x1.27e4fb7789f5dp-22 };
    static const iv IF11 = { 0x1.ae64567f544e3p-26, 0x1.ae64567f544e4p-26 };
    static const iv IF12 = { 0x1.1eed8eff8d897p-29, 0x1.1eed8eff8d898p-29 };
    static const iv IF13 = { 0x1.6124613a86d09p-33, 0x1.6124613a86d0ap-33 };
    double u = x * 0.25; /* exact scaling by 2^-2; u in [0, 0.393] */
    iv U = iv_pt(u);
    iv U2 = iv_mk(iv_mul_rd(u, u), iv_mul_ru(u, u));
    iv U4 = iv_mk(iv_mul_rd(U2.lo, U2.lo), iv_mul_ru(U2.hi, U2.hi));
    /* Even/odd split (all terms >= 0):
       sin(u)/u = (1 + U4*(1/5! + U4*(1/9! + U4/13!))) - U2*(1/3! + U4*(1/7! + U4/11!)) + rem_s
       cos(u)   = (1 + U4*(1/4! + U4*(1/8! + U4/12!))) - U2*(1/2! + U4*(1/6! + U4/10!)) + rem_c */
    iv sp = iv_add(iv_pt(1.0), iv_mul(U4, iv_add(IF5, iv_mul(U4, iv_add(IF9, iv_mul(U4, IF13))))));
    iv sm = iv_mul(U2, iv_add(IF3, iv_mul(U4, iv_add(IF7, iv_mul(U4, IF11)))));
    iv s  = iv_mul(U, iv_sub(sp, sm));
    iv cp = iv_add(iv_pt(1.0), iv_mul(U4, iv_add(IF4, iv_mul(U4, iv_add(IF8, iv_mul(U4, IF12))))));
    iv cm = iv_mul(U2, iv_add(IF2, iv_mul(U4, iv_add(IF6, iv_mul(U4, IF10)))));
    iv c  = iv_sub(cp, cm);
    {
        /* Alternating remainders: |rem_s| <= u^15 / 15!, |rem_c| <= u^14 / 14! */
        double U8u = iv_mul_ru(U4.hi, U4.hi);
        double U14u = iv_mul_ru(iv_mul_ru(U8u, U4.hi), U2.hi);
        double U15u = iv_mul_ru(U14u, u);
        double rs = iv_mul_ru(U15u, 0x1.ae7f3e733b820p-41);
        double rc = iv_mul_ru(U14u, 0x1.93974a8c07c9ep-37);
        s = iv_add(s, iv_mk(-rs, rs));
        c = iv_add(c, iv_mk(-rc, rc));
    }
    /* Double twice: sin(2a)=2 sin a cos a, cos(2a)=1 - 2 sin^2 a */
    {
        iv s2 = iv_mul(s, c); s2 = iv_mk(iv_ldexp_rd(s2.lo, 1), iv_ldexp_ru(s2.hi, 1));
        iv ss = iv_sqr(s);
        iv c2 = iv_sub(iv_pt(1.0), iv_mk(iv_ldexp_rd(ss.lo, 1), iv_ldexp_ru(ss.hi, 1)));
        iv s4 = iv_mul(s2, c2); s4 = iv_mk(iv_ldexp_rd(s4.lo, 1), iv_ldexp_ru(s4.hi, 1));
        iv s2s = iv_sqr(s2);
        iv c4 = iv_sub(iv_pt(1.0), iv_mk(iv_ldexp_rd(s2s.lo, 1), iv_ldexp_ru(s2s.hi, 1)));
        if (s4.lo < 0.0) s4.lo = 0.0;
        if (s4.hi > 1.0) s4.hi = 1.0;
        if (c4.lo < 0.0) c4.lo = 0.0;
        if (c4.hi > 1.0) c4.hi = 1.0;
        *sout = s4; *cout = c4;
    }
}

/* sin(x), cos(x) for x in [0, pi] (handling x > pi/2 via pi - x) */
static void iv_sincos_pt_0_pi(double x, iv *sout, iv *cout) {
    if (x <= 0.0) { *sout = iv_pt(0.0); *cout = iv_pt(1.0); return; }
    if (x <= 1.5707963267948965) { /* < pi/2 */
        iv_sincos_pt_q1(x, sout, cout);
        return;
    }
    {
        iv y = iv_sub(iv_pi_iv(), iv_pt(x));
        iv s1, c1, s2, c2;
        if (y.lo < 0.0) y.lo = 0.0;
        if (y.hi > 1.5707963267948966) y.hi = 1.5707963267948966;
        iv_sincos_pt_q1(y.lo, &s1, &c1);
        iv_sincos_pt_q1(y.hi, &s2, &c2);
        *sout = iv_mk(s1.lo, s2.hi);
        *cout = iv_mk(-c1.hi, -c2.lo);
    }
}

/* Lower bound of cot(x) = cos(x)/sin(x) for x in (0, 1.5] < pi/2 (strictly decreasing) */
static IV_INL double iv_cot_lo_q1(double x) {
    iv s, c;
    iv_sincos_pt_q1(x, &s, &c);
    return iv_div_rd(c.lo, s.hi);
}

/* cot(t) for interval t strictly inside (0, pi) */
static iv iv_cot_0_pi(iv t, int *fail_flag) {
    iv sl, cl, sh, ch, r;
    iv_sincos_pt_0_pi(t.lo, &sl, &cl);
    iv_sincos_pt_0_pi(t.hi, &sh, &ch);
    if (!(sl.lo > 0.0) || !(sh.lo > 0.0)) {
        if (fail_flag) *fail_flag = 11;
        return iv_mk(-1e300, 1e300);
    }
    /* cot is decreasing on (0, pi): cot(t) in [cot(t.hi), cot(t.lo)] */
    {
        iv cot_hi = iv_div(cl, sl);
        iv cot_lo = iv_div(ch, sh);
        r = iv_mk(cot_lo.lo, cot_hi.hi);
    }
    return r;
}

/* atan(x) for x in R via two half-angle reductions to [0, tan(pi/16)] < 0.2 */
static iv iv_atan_pt(double x) {
    int neg = 0, inv = 0;
    iv y, u, u2, acc, r;
    if (x == 0.0) return iv_pt(0.0);
    if (x < 0.0) { neg = 1; x = -x; }
    if (x > 1.0) { inv = 1; y = iv_div(iv_pt(1.0), iv_pt(x)); }
    else y = iv_pt(x);
    /* u1 = y / (1 + sqrt(1 + y^2)), u2 = u1 / (1 + sqrt(1 + u1^2)) */
    u = iv_div(y, iv_add(iv_pt(1.0), iv_sqrt(iv_add(iv_pt(1.0), iv_sqr(y)))));
    u = iv_div(u, iv_add(iv_pt(1.0), iv_sqrt(iv_add(iv_pt(1.0), iv_sqr(u)))));
    u2 = iv_sqr(u);
    /* Alternating Taylor sum_{k=0}^{10} (-1)^k u^(2k+1)/(2k+1), rem <= u^23 / 23 */
    acc = iv_div(iv_pt(1.0), iv_pt(21.0));
    {
        int k;
        for (k = 9; k >= 0; k--) {
            acc = iv_sub(iv_div(iv_pt(1.0), iv_pt((double)(2 * k + 1))), iv_mul(u2, acc));
        }
        acc = iv_mul(u, acc);
        {
            double U = iv_mag(u);
            double U2 = iv_mul_ru(U, U), U4 = iv_mul_ru(U2, U2), U8 = iv_mul_ru(U4, U4);
            double U23 = iv_mul_ru(iv_mul_ru(U8, U8), iv_mul_ru(U4, iv_mul_ru(U2, U)));
            double rem = iv_div_ru(U23, 23.0);
            acc = iv_add(acc, iv_mk(-rem, rem));
        }
    }
    /* atan(y) = 4 * atan(u) */
    r = iv_mk(iv_ldexp(acc.lo, 2), iv_ldexp(acc.hi, 2));
    if (inv) {
        iv halfpi = iv_mk(iv_ldexp(IV_PI_LO, -1), iv_ldexp(IV_PI_HI, -1));
        r = iv_sub(halfpi, r);
    }
    if (neg) r = iv_neg(r);
    return r;
}
static IV_INL iv iv_atan(iv a) {
    iv l = iv_atan_pt(a.lo), h = iv_atan_pt(a.hi);
    return iv_mk(l.lo, h.hi);
}

#endif /* IV_ZEROLIBM_H */
