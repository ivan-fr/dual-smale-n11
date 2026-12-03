//! Self-contained, zero-dependency, mathematically sound IEEE-754 outward-rounded
//! real (`Iv`) and complex (`CIv`) interval arithmetic, plus certified Taylor `cos`/`sin`
//! with exact Lagrange remainder bounds (zero reliance on uncertified `libm` trig).
//!
//! Soundness foundation:
//! - IEEE-754 guarantees that `+`, `-`, `*`, `/`, and `sqrt` in round-to-nearest-even
//!   have error at most 0.5 ULP. Therefore, for any finite IEEE-754 result `r = fl(a op b)`,
//!   `r.next_down() <= a op b <= r.next_up()` holds unconditionally for all finite inputs,
//!   including subnormals and signed zeros.
//! - Any overflow, division by an interval containing zero, or NaN produces `Iv::ENTIRE`
//!   (`[-inf, +inf]`), which never satisfies any finite verification predicate.

use std::ops::{Add, Div, Mul, Neg, Sub};

/// Outward-round downward by 1 ULP for finite `x`; handles infinities and NaN soundly.
#[inline(always)]
pub fn down(x: f64) -> f64 {
    if x.is_finite() {
        x.next_down()
    } else if x == f64::INFINITY {
        f64::MAX
    } else {
        f64::NEG_INFINITY
    }
}

/// Outward-round upward by 1 ULP for finite `x`; handles infinities and NaN soundly.
#[inline(always)]
pub fn up(x: f64) -> f64 {
    if x.is_finite() {
        x.next_up()
    } else if x == f64::NEG_INFINITY {
        f64::MIN
    } else {
        f64::INFINITY
    }
}

/// Closed real interval `[lo, hi]` with outward-rounded IEEE-754 operations.
/// Invariant: either `lo.is_finite() && hi.is_finite() && lo <= hi`, or `ENTIRE` (`[-inf, +inf]`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Iv {
    pub lo: f64,
    pub hi: f64,
}

impl Iv {
    pub const ZERO: Iv = Iv { lo: 0.0, hi: 0.0 };
    pub const ONE: Iv = Iv { lo: 1.0, hi: 1.0 };
    pub const TWO: Iv = Iv { lo: 2.0, hi: 2.0 };
    pub const HALF: Iv = Iv { lo: 0.5, hi: 0.5 };
    pub const ENTIRE: Iv = Iv {
        lo: f64::NEG_INFINITY,
        hi: f64::INFINITY,
    };

    /// Tightest 1-ULP IEEE-754 enclosure of pi:
    /// `0x400921fb54442d18 = 3.14159265358979311599... < pi < 3.14159265358979356008... = 0x400921fb54442d19`.
    pub const PI: Iv = Iv {
        lo: f64::from_bits(0x4009_21fb_5444_2d18),
        hi: f64::from_bits(0x4009_21fb_5444_2d19),
    };

    /// Exact scaling of `PI` by 2, 1/2, and 1/4 (power-of-2 scalings are exact in IEEE-754).
    #[allow(dead_code)]
    pub const TAU: Iv = Iv {
        lo: f64::from_bits(0x4019_21fb_5444_2d18),
        hi: f64::from_bits(0x4019_21fb_5444_2d19),
    };
    #[allow(dead_code)]
    pub const FRAC_PI_2: Iv = Iv {
        lo: f64::from_bits(0x3ff9_21fb_5444_2d18),
        hi: f64::from_bits(0x3ff9_21fb_5444_2d19),
    };
    pub const FRAC_PI_4: Iv = Iv {
        lo: f64::from_bits(0x3fe9_21fb_5444_2d18),
        hi: f64::from_bits(0x3fe9_21fb_5444_2d19),
    };

    #[inline(always)]
    pub fn new(lo: f64, hi: f64) -> Self {
        if lo.is_finite() && hi.is_finite() && lo <= hi {
            Iv { lo, hi }
        } else {
            Iv::ENTIRE
        }
    }

    #[inline(always)]
    pub fn point(x: f64) -> Self {
        if x.is_finite() {
            Iv { lo: x, hi: x }
        } else {
            Iv::ENTIRE
        }
    }

    #[inline(always)]
    pub fn is_finite(self) -> bool {
        self.lo.is_finite() && self.hi.is_finite() && self.lo <= self.hi
    }

    #[inline(always)]
    pub fn is_zero(self) -> bool {
        self.lo == 0.0 && self.hi == 0.0
    }

    /// Exact/sound enclosure of any `i64`. Exact for `|n| <= 2^53`.
    #[inline(always)]
    pub fn from_i64(n: i64) -> Self {
        if n.unsigned_abs() <= (1u64 << 53) {
            let f = n as f64;
            Iv { lo: f, hi: f }
        } else {
            // Exact split into base 2^52 limbs so we do not even rely on i64->f64 rounding.
            let hi_part = n >> 52;
            let lo_part = n - (hi_part << 52);
            let scale = Iv::point((1u64 << 52) as f64);
            Iv::point(hi_part as f64) * scale + Iv::point(lo_part as f64)
        }
    }

    /// Sound enclosure of any `i128` via exact base-`2^52` limb decomposition.
    #[inline]
    pub fn from_i128(n: i128) -> Self {
        if n.unsigned_abs() <= (1u128 << 53) {
            let f = n as f64;
            return Iv { lo: f, hi: f };
        }
        let scale = Iv::point((1u64 << 52) as f64);
        let q1 = n >> 52;
        let r0 = (n - (q1 << 52)) as i64;
        if q1.unsigned_abs() <= (1u128 << 53) {
            Iv::point(q1 as f64) * scale + Iv::point(r0 as f64)
        } else {
            let q2 = q1 >> 52;
            let r1 = (q1 - (q2 << 52)) as i64;
            ((Iv::point(q2 as f64) * scale) + Iv::point(r1 as f64)) * scale + Iv::point(r0 as f64)
        }
    }

    /// Sound enclosure of the exact rational `p / q`.
    #[inline(always)]
    pub fn from_ratio_i64(p: i64, q: i64) -> Self {
        Iv::from_i64(p) / Iv::from_i64(q)
    }

    #[allow(dead_code)]
    #[inline(always)]
    pub fn hull(self, other: Iv) -> Self {
        if !self.is_finite() || !other.is_finite() {
            return Iv::ENTIRE;
        }
        Iv {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
        }
    }

    #[allow(dead_code)]
    #[inline(always)]
    pub fn overlaps(self, other: Iv) -> bool {
        if !self.is_finite() || !other.is_finite() {
            return true;
        }
        self.lo <= other.hi && other.lo <= self.hi
    }

    #[inline(always)]
    pub fn abs(self) -> Self {
        if !self.is_finite() {
            return Iv::ENTIRE;
        }
        if self.lo >= 0.0 {
            self
        } else if self.hi <= 0.0 {
            Iv {
                lo: -self.hi,
                hi: -self.lo,
            }
        } else {
            Iv {
                lo: 0.0,
                hi: (-self.lo).max(self.hi),
            }
        }
    }

    /// Exact enclosure of `max(0, x)`.
    #[inline(always)]
    pub fn max_zero(self) -> Self {
        if !self.is_finite() {
            return Iv::ENTIRE;
        }
        Iv {
            lo: self.lo.max(0.0),
            hi: self.hi.max(0.0),
        }
    }

    /// Exact enclosure of `clamp(x, lo_iv, hi_iv)` where `lo_iv <= hi_iv`.
    /// Uses monotonicity of `min` and `max`:
    /// `max(x, a) in [max(x.lo, a.lo), max(x.hi, a.hi)]`,
    /// `min(y, b) in [min(y.lo, b.lo), min(y.hi, b.hi)]`.
    #[inline(always)]
    pub fn clamp_iv(self, lo_iv: Iv, hi_iv: Iv) -> Self {
        if !self.is_finite() || !lo_iv.is_finite() || !hi_iv.is_finite() {
            return Iv::ENTIRE;
        }
        let y_lo = self.lo.max(lo_iv.lo);
        let y_hi = self.hi.max(lo_iv.hi);
        Iv::new(y_lo.min(hi_iv.lo), y_hi.min(hi_iv.hi))
    }

    /// Tight enclosure of `x^2` (always nonnegative).
    #[inline(always)]
    pub fn sqr(self) -> Self {
        if !self.is_finite() {
            return Iv::ENTIRE;
        }
        if self.is_zero() {
            return Iv::ZERO;
        }
        if self.lo >= 0.0 {
            Iv::new(down(self.lo * self.lo).max(0.0), up(self.hi * self.hi))
        } else if self.hi <= 0.0 {
            Iv::new(down(self.hi * self.hi).max(0.0), up(self.lo * self.lo))
        } else {
            let m = (-self.lo).max(self.hi);
            Iv::new(0.0, up(m * m))
        }
    }

    /// Strict square root requiring `self.lo >= 0.0` (returns `None` if interval may be negative or non-finite).
    #[inline(always)]
    pub fn sqrt_strict(self) -> Option<Self> {
        if !self.is_finite() || self.lo < 0.0 {
            return None;
        }
        let lo = if self.lo == 0.0 {
            0.0
        } else {
            down(self.lo.sqrt()).max(0.0)
        };
        let hi = if self.hi == 0.0 {
            0.0
        } else {
            up(self.hi.sqrt())
        };
        if lo.is_finite() && hi.is_finite() && lo <= hi {
            Some(Iv { lo, hi })
        } else {
            None
        }
    }

    /// Square root for quantities mathematically guaranteed `>= 0` (e.g. sums of squares).
    /// Clamps lower bound to `0.0` if finite and `hi >= 0.0`.
    #[inline(always)]
    pub fn sqrt_nonneg(self) -> Self {
        if !self.is_finite() || self.hi < 0.0 {
            return Iv::ENTIRE;
        }
        let lo = if self.lo <= 0.0 {
            0.0
        } else {
            down(self.lo.sqrt()).max(0.0)
        };
        let hi = if self.hi == 0.0 {
            0.0
        } else {
            up(self.hi.sqrt())
        };
        Iv::new(lo, hi)
    }

    /// Exact nonnegative integer power `self^p` via binary exponentiation.
    #[inline]
    pub fn pow_u32(self, mut p: u32) -> Self {
        if !self.is_finite() {
            return Iv::ENTIRE;
        }
        let mut base = self;
        let mut acc = Iv::ONE;
        while p > 0 {
            if p & 1 == 1 {
                acc = acc * base;
            }
            p >>= 1;
            if p > 0 {
                base = base.sqr();
            }
        }
        acc
    }

    /// Intersect with `[-1, 1]` (sound for values mathematically bounded in `[-1, 1]`).
    #[inline(always)]
    fn clamp_unit(self) -> Self {
        if !self.is_finite() {
            return Iv { lo: -1.0, hi: 1.0 };
        }
        let lo = self.lo.max(-1.0);
        let hi = self.hi.min(1.0);
        if lo <= hi {
            Iv { lo, hi }
        } else {
            Iv { lo: -1.0, hi: 1.0 }
        }
    }

    /// Certified `cos(x)` for small `x` (`|x| <= 1.0`) via degree-16 Taylor polynomial
    /// plus exact Lagrange remainder `|R_18(x)| <= |x|^18 / 18!`.
    pub fn cos_taylor_small(x: Iv) -> Iv {
        if !x.is_finite() {
            return Iv { lo: -1.0, hi: 1.0 };
        }
        if x.is_zero() {
            return Iv::ONE;
        }
        // Even factorials 0!, 2!, ..., 18! (all <= 18! = 6402373705728000 < 2^53, exact in f64)
        const EVEN_FACT: [i64; 9] = [
            1,
            2,
            24,
            720,
            40_320,
            3_628_800,
            479_001_600,
            87_178_291_200,
            20_922_789_888_000,
        ];
        const FACT_18: i64 = 6_402_373_705_728_000;

        let x2 = x.sqr();
        let mut acc = Iv::from_ratio_i64(1, EVEN_FACT[8]); // +1/16!
        for j in (0..8).rev() {
            let sgn = if j % 2 == 0 { 1 } else { -1 };
            acc = acc * x2 + Iv::from_ratio_i64(sgn, EVEN_FACT[j]);
        }
        let rem = x.abs().pow_u32(18) / Iv::from_i64(FACT_18);
        if !rem.is_finite() {
            return Iv { lo: -1.0, hi: 1.0 };
        }
        let err = Iv::new(-rem.hi, rem.hi);
        (acc + err).clamp_unit()
    }

    /// Certified `sin(x)` for small `x` (`|x| <= 1.0`) via degree-17 Taylor polynomial
    /// plus exact Lagrange remainder `|R_19(x)| <= |x|^19 / 19!`.
    pub fn sin_taylor_small(x: Iv) -> Iv {
        if !x.is_finite() {
            return Iv { lo: -1.0, hi: 1.0 };
        }
        if x.is_zero() {
            return Iv::ZERO;
        }
        // Odd factorials 1!, 3!, ..., 17! (all <= 17! < 2^49, exact in f64)
        const ODD_FACT: [i64; 9] = [
            1,
            6,
            120,
            5_040,
            362_880,
            39_916_800,
            6_227_020_800,
            1_307_674_368_000,
            355_687_428_096_000,
        ];
        const FACT_19: i64 = 121_645_100_408_832_000;

        let x2 = x.sqr();
        let mut acc = Iv::from_ratio_i64(1, ODD_FACT[8]); // +1/17!
        for j in (0..8).rev() {
            let sgn = if j % 2 == 0 { 1 } else { -1 };
            acc = acc * x2 + Iv::from_ratio_i64(sgn, ODD_FACT[j]);
        }
        let poly = x * acc;
        let rem = x.abs().pow_u32(19) / Iv::from_i64(FACT_19);
        if !rem.is_finite() {
            return Iv { lo: -1.0, hi: 1.0 };
        }
        let err = Iv::new(-rem.hi, rem.hi);
        (poly + err).clamp_unit()
    }

    /// Certified `(cos(x), sin(x))` at a single finite `f64` point `x`.
    #[allow(dead_code)]
    fn cos_sin_point(x: f64) -> (Iv, Iv) {
        if !x.is_finite() || x.abs() > 1e14 {
            return (Iv { lo: -1.0, hi: 1.0 }, Iv { lo: -1.0, hi: 1.0 });
        }
        let k = (x / std::f64::consts::FRAC_PI_2).round() as i64;
        let y = Iv::point(x) - Iv::from_i64(k) * Iv::FRAC_PI_2;
        if !y.is_finite() || y.abs().hi > 0.85 {
            return (Iv { lo: -1.0, hi: 1.0 }, Iv { lo: -1.0, hi: 1.0 });
        }
        let c = Iv::cos_taylor_small(y);
        let s = Iv::sin_taylor_small(y);
        match k.rem_euclid(4) {
            0 => (c, s),
            1 => (-s, c),
            2 => (-c, -s),
            _ => (s, -c),
        }
    }

    /// Certified `cos(self)` for any real interval `self` (zero reliance on `libm`).
    #[allow(dead_code)]
    pub fn cos(self) -> Iv {
        if !self.is_finite() || (self.hi - self.lo) >= Iv::TAU.lo {
            return Iv { lo: -1.0, hi: 1.0 };
        }
        if self.lo == self.hi {
            return Iv::cos_sin_point(self.lo).0;
        }
        let mut hull = Iv::cos_sin_point(self.lo).0.hull(Iv::cos_sin_point(self.hi).0);
        // Check maxima `2 * m * pi` (`cos = +1`)
        let q_pos = self / Iv::TAU;
        if q_pos.is_finite() && (q_pos.hi - q_pos.lo) <= 4.0 && q_pos.abs().hi < 1e14 {
            let m0 = q_pos.lo.floor() as i64;
            let m1 = q_pos.hi.ceil() as i64;
            for m in m0..=m1 {
                if (Iv::from_i64(m) * Iv::TAU).overlaps(self) {
                    hull = hull.hull(Iv::ONE);
                    break;
                }
            }
        } else {
            return Iv { lo: -1.0, hi: 1.0 };
        }
        // Check minima `(2 * m + 1) * pi` (`cos = -1`)
        let q_neg = (self - Iv::PI) / Iv::TAU;
        if q_neg.is_finite() && (q_neg.hi - q_neg.lo) <= 4.0 && q_neg.abs().hi < 1e14 {
            let m0 = q_neg.lo.floor() as i64;
            let m1 = q_neg.hi.ceil() as i64;
            for m in m0..=m1 {
                if (Iv::from_i64(m) * Iv::TAU + Iv::PI).overlaps(self) {
                    hull = hull.hull(Iv::point(-1.0));
                    break;
                }
            }
        } else {
            return Iv { lo: -1.0, hi: 1.0 };
        }
        hull.clamp_unit()
    }

    /// Certified `sin(self)` for any real interval `self` (zero reliance on `libm`).
    #[allow(dead_code)]
    pub fn sin(self) -> Iv {
        if !self.is_finite() || (self.hi - self.lo) >= Iv::TAU.lo {
            return Iv { lo: -1.0, hi: 1.0 };
        }
        if self.lo == self.hi {
            return Iv::cos_sin_point(self.lo).1;
        }
        let mut hull = Iv::cos_sin_point(self.lo).1.hull(Iv::cos_sin_point(self.hi).1);
        // Check maxima `2 * m * pi + pi/2` (`sin = +1`)
        let q_pos = (self - Iv::FRAC_PI_2) / Iv::TAU;
        if q_pos.is_finite() && (q_pos.hi - q_pos.lo) <= 4.0 && q_pos.abs().hi < 1e14 {
            let m0 = q_pos.lo.floor() as i64;
            let m1 = q_pos.hi.ceil() as i64;
            for m in m0..=m1 {
                if (Iv::from_i64(m) * Iv::TAU + Iv::FRAC_PI_2).overlaps(self) {
                    hull = hull.hull(Iv::ONE);
                    break;
                }
            }
        } else {
            return Iv { lo: -1.0, hi: 1.0 };
        }
        // Check minima `2 * m * pi - pi/2` (`sin = -1`)
        let q_neg = (self + Iv::FRAC_PI_2) / Iv::TAU;
        if q_neg.is_finite() && (q_neg.hi - q_neg.lo) <= 4.0 && q_neg.abs().hi < 1e14 {
            let m0 = q_neg.lo.floor() as i64;
            let m1 = q_neg.hi.ceil() as i64;
            for m in m0..=m1 {
                if (Iv::from_i64(m) * Iv::TAU - Iv::FRAC_PI_2).overlaps(self) {
                    hull = hull.hull(Iv::point(-1.0));
                    break;
                }
            }
        } else {
            return Iv { lo: -1.0, hi: 1.0 };
        }
        hull.clamp_unit()
    }
}

impl Neg for Iv {
    type Output = Iv;
    #[inline(always)]
    fn neg(self) -> Iv {
        if !self.is_finite() {
            return Iv::ENTIRE;
        }
        Iv {
            lo: -self.hi,
            hi: -self.lo,
        }
    }
}

impl Add for Iv {
    type Output = Iv;
    #[inline(always)]
    fn add(self, rhs: Iv) -> Iv {
        if !self.is_finite() || !rhs.is_finite() {
            return Iv::ENTIRE;
        }
        if self.is_zero() {
            return rhs;
        }
        if rhs.is_zero() {
            return self;
        }
        Iv::new(down(self.lo + rhs.lo), up(self.hi + rhs.hi))
    }
}

impl Sub for Iv {
    type Output = Iv;
    #[inline(always)]
    fn sub(self, rhs: Iv) -> Iv {
        if !self.is_finite() || !rhs.is_finite() {
            return Iv::ENTIRE;
        }
        if rhs.is_zero() {
            return self;
        }
        if self.is_zero() {
            return -rhs;
        }
        Iv::new(down(self.lo - rhs.hi), up(self.hi - rhs.lo))
    }
}

impl Mul for Iv {
    type Output = Iv;
    #[inline(always)]
    fn mul(self, rhs: Iv) -> Iv {
        if !self.is_finite() || !rhs.is_finite() {
            return Iv::ENTIRE;
        }
        if self.is_zero() || rhs.is_zero() {
            return Iv::ZERO;
        }
        let p1 = self.lo * rhs.lo;
        let p2 = self.lo * rhs.hi;
        let p3 = self.hi * rhs.lo;
        let p4 = self.hi * rhs.hi;
        let lo = p1.min(p2).min(p3.min(p4));
        let hi = p1.max(p2).max(p3.max(p4));
        Iv::new(down(lo), up(hi))
    }
}

impl Div for Iv {
    type Output = Iv;
    #[inline(always)]
    fn div(self, rhs: Iv) -> Iv {
        if !self.is_finite() || !rhs.is_finite() || (rhs.lo <= 0.0 && rhs.hi >= 0.0) {
            return Iv::ENTIRE;
        }
        if self.is_zero() {
            return Iv::ZERO;
        }
        let q1 = self.lo / rhs.lo;
        let q2 = self.lo / rhs.hi;
        let q3 = self.hi / rhs.lo;
        let q4 = self.hi / rhs.hi;
        let lo = q1.min(q2).min(q3.min(q4));
        let hi = q1.max(q2).max(q3.max(q4));
        Iv::new(down(lo), up(hi))
    }
}

/// Rectangular complex interval `re + i * im` built from outward-rounded `Iv`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CIv {
    pub re: Iv,
    pub im: Iv,
}

impl CIv {
    pub const ZERO: CIv = CIv {
        re: Iv::ZERO,
        im: Iv::ZERO,
    };
    pub const ONE: CIv = CIv {
        re: Iv::ONE,
        im: Iv::ZERO,
    };
    pub const ENTIRE: CIv = CIv {
        re: Iv::ENTIRE,
        im: Iv::ENTIRE,
    };

    #[inline(always)]
    pub fn new(re: Iv, im: Iv) -> Self {
        CIv { re, im }
    }

    #[inline(always)]
    pub fn point(re: f64, im: f64) -> Self {
        CIv {
            re: Iv::point(re),
            im: Iv::point(im),
        }
    }

    #[inline(always)]
    pub fn from_real(re: Iv) -> Self {
        CIv { re, im: Iv::ZERO }
    }

    #[inline(always)]
    pub fn is_finite(self) -> bool {
        self.re.is_finite() && self.im.is_finite()
    }

    #[inline(always)]
    pub fn is_zero(self) -> bool {
        self.re.is_zero() && self.im.is_zero()
    }

    #[inline(always)]
    pub fn conj(self) -> Self {
        CIv {
            re: self.re,
            im: -self.im,
        }
    }

    #[inline(always)]
    pub fn scale(self, s: Iv) -> Self {
        CIv {
            re: self.re * s,
            im: self.im * s,
        }
    }

    #[inline(always)]
    pub fn norm_sq(self) -> Iv {
        self.re.sqr() + self.im.sqr()
    }

    #[inline(always)]
    pub fn norm(self) -> Iv {
        self.norm_sq().sqrt_nonneg()
    }

    #[inline(always)]
    pub fn inv(self) -> Self {
        let n2 = self.norm_sq();
        if !n2.is_finite() || n2.lo <= 0.0 {
            return CIv::ENTIRE;
        }
        CIv {
            re: self.re / n2,
            im: (-self.im) / n2,
        }
    }

    /// Certified enclosure of `exp(2 * pi * i * k / n)` using exact integer octant
    /// reduction into `[0, pi/4]` and degree-16/17 certified Taylor polynomials.
    /// Requires `n >= 8` and `n % 8 == 0`.
    pub fn unit_circle_pt(k: usize, n: usize) -> CIv {
        assert!(n >= 8 && n % 8 == 0);
        let k = k % n;
        let oct = n / 8;
        let q = k / oct;
        let r = k % oct;
        if q % 2 == 0 {
            let phi = if r == 0 {
                Iv::ZERO
            } else {
                Iv::FRAC_PI_4 * Iv::from_ratio_i64(r as i64, oct as i64)
            };
            let c = Iv::cos_taylor_small(phi);
            let s = Iv::sin_taylor_small(phi);
            match q {
                0 => CIv::new(c, s),
                2 => CIv::new(-s, c),
                4 => CIv::new(-c, -s),
                _ => CIv::new(s, -c), // q == 6
            }
        } else {
            let psi = Iv::FRAC_PI_4 * Iv::from_ratio_i64((oct - r) as i64, oct as i64);
            let c = Iv::cos_taylor_small(psi);
            let s = Iv::sin_taylor_small(psi);
            match q {
                1 => CIv::new(s, c),
                3 => CIv::new(-c, s),
                5 => CIv::new(-s, -c),
                _ => CIv::new(c, -s), // q == 7
            }
        }
    }
}

impl Neg for CIv {
    type Output = CIv;
    #[inline(always)]
    fn neg(self) -> CIv {
        CIv {
            re: -self.re,
            im: -self.im,
        }
    }
}

impl Add for CIv {
    type Output = CIv;
    #[inline(always)]
    fn add(self, rhs: CIv) -> CIv {
        CIv {
            re: self.re + rhs.re,
            im: self.im + rhs.im,
        }
    }
}

impl Sub for CIv {
    type Output = CIv;
    #[inline(always)]
    fn sub(self, rhs: CIv) -> CIv {
        CIv {
            re: self.re - rhs.re,
            im: self.im - rhs.im,
        }
    }
}

impl Mul for CIv {
    type Output = CIv;
    #[inline(always)]
    fn mul(self, rhs: CIv) -> CIv {
        if self.is_zero() && rhs.is_finite() {
            return CIv::ZERO;
        }
        if rhs.is_zero() && self.is_finite() {
            return CIv::ZERO;
        }
        CIv {
            re: self.re * rhs.re - self.im * rhs.im,
            im: self.re * rhs.im + self.im * rhs.re,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_basic_iv_enclosures() {
        // 1/3 * 3 must enclose 1.0 strictly
        let third = Iv::from_ratio_i64(1, 3);
        assert!(third.lo < 1.0 / 3.0 || third.lo <= 1.0 / 3.0);
        assert!(third.lo < third.hi);
        let prod = third * Iv::from_i64(3);
        assert!(prod.lo <= 1.0 && prod.hi >= 1.0);

        // 1/5 enclosure must satisfy lo <= 1/5 <= hi and lo < 0.2f64 (since 0.2f64 > 1/5)
        let fifth = Iv::from_ratio_i64(1, 5);
        assert!(fifth.lo < 0.2f64);
        assert!(fifth.hi >= 0.2f64);
        let five_fifths = fifth * Iv::from_i64(5);
        assert!(five_fifths.lo <= 1.0 && five_fifths.hi >= 1.0);

        // sqrt(2)^2 must enclose 2.0
        let s2 = Iv::TWO.sqrt_strict().unwrap();
        let s2_sq = s2.sqr();
        assert!(s2_sq.lo <= 2.0 && s2_sq.hi >= 2.0);

        // Subnormal & signed zero safety
        let tiny = Iv::point(f64::MIN_POSITIVE) * Iv::point(0.5);
        assert!(tiny.lo <= f64::MIN_POSITIVE * 0.5 && tiny.hi >= f64::MIN_POSITIVE * 0.5);
        let neg_zero = Iv::point(-0.0);
        let sum = neg_zero + Iv::point(1e-320);
        assert!(sum.lo <= 1e-320 && sum.hi >= 1e-320);

        // Division by zero yields ENTIRE
        let d = Iv::ONE / Iv::new(-1.0, 1.0);
        assert!(!d.is_finite());

        // Large i128 enclosure
        let big: i128 = (1i128 << 80) + 1234567;
        let biv = Iv::from_i128(big);
        assert!(biv.is_finite());
        let approx = big as f64;
        assert!(biv.lo <= approx && biv.hi >= approx);
    }

    #[test]
    fn test_certified_trig_and_unit_circle() {
        // cos(0) = 1, sin(0) = 0
        assert_eq!(Iv::ZERO.cos(), Iv::ONE);
        assert_eq!(Iv::ZERO.sin(), Iv::ZERO);

        // sin(pi/6) = 1/2, cos(pi/3) = 1/2
        let pi_6 = Iv::PI / Iv::from_i64(6);
        let s_pi6 = pi_6.sin();
        assert!(s_pi6.lo <= 0.5 && s_pi6.hi >= 0.5, "sin(pi/6) = {:?}", s_pi6);
        assert!(s_pi6.hi - s_pi6.lo < 1e-14);

        let pi_3 = Iv::PI / Iv::from_i64(3);
        let c_pi3 = pi_3.cos();
        assert!(c_pi3.lo <= 0.5 && c_pi3.hi >= 0.5, "cos(pi/3) = {:?}", c_pi3);
        assert!(c_pi3.hi - c_pi3.lo < 1e-14);

        // cos(pi) encloses -1, sin(pi) encloses 0
        let c_pi = Iv::PI.cos();
        let s_pi = Iv::PI.sin();
        assert!(c_pi.lo <= -1.0 && c_pi.hi >= -1.0);
        assert!(s_pi.lo <= 0.0 && s_pi.hi >= 0.0);

        // cos^2 + sin^2 encloses 1 across all 2048 circle points, and matches libm within 1e-14
        for &n in &[32usize, 64, 128, 512, 2048] {
            for k in 0..n {
                let u = CIv::unit_circle_pt(k, n);
                assert!(u.is_finite());
                let n2 = u.norm_sq();
                assert!(n2.lo <= 1.0 && n2.hi >= 1.0, "n={} k={} n2={:?}", n, k, n2);
                assert!(u.re.hi - u.re.lo < 1e-14);
                assert!(u.im.hi - u.im.lo < 1e-14);
                let th = std::f64::consts::TAU * (k as f64) / (n as f64);
                assert!((u.re.lo - th.cos()).abs() < 1e-14);
                assert!((u.im.lo - th.sin()).abs() < 1e-14);
            }
        }

        // Wide interval containing extrema
        let w = Iv::new(0.1, 4.0);
        let cw = w.cos();
        let sw = w.sin();
        assert!(cw.lo == -1.0); // contains pi
        assert!(sw.hi == 1.0);  // contains pi/2
    }

    #[test]
    fn test_civ_inv_and_mul() {
        let z = CIv::new(Iv::from_i64(3), Iv::from_i64(4));
        let n = z.norm();
        assert!(n.lo <= 5.0 && n.hi >= 5.0);
        let prod = z * z.inv();
        assert!(prod.re.lo <= 1.0 && prod.re.hi >= 1.0);
        assert!(prod.im.lo <= 0.0 && prod.im.hi >= 0.0);
    }
}
