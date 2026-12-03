//! Zero-trigonometry stereographic `PolarBox` geometry and exact `BigInt` Schur-Cohn
//! zero-freeness test matching `DualSmale11/PolarBox.lean` and `DualSmale11/SchurCohn.lean`.

use num_bigint::BigInt;
use num_traits::Zero;
use std::ops::{Add, Div, Mul, Neg, Sub};

pub const S_I: i64 = 1 << 20; // 1_048_576
pub const S_F: f64 = S_I as f64;

#[derive(Clone, Copy, Debug)]
pub struct C {
    pub re: f64,
    pub im: f64,
}

impl C {
    pub const ZERO: C = C { re: 0.0, im: 0.0 };
    pub const ONE: C = C { re: 1.0, im: 0.0 };
    #[inline] pub fn new(re: f64, im: f64) -> Self { C { re, im } }
    #[inline] pub fn norm_sq(self) -> f64 { self.re * self.re + self.im * self.im }
    #[inline] pub fn norm(self) -> f64 { self.norm_sq().sqrt() }
    #[inline] pub fn conj(self) -> Self { C { re: self.re, im: -self.im } }
    #[inline] pub fn inv(self) -> Self { let n2 = self.norm_sq(); C { re: self.re / n2, im: -self.im / n2 } }
    #[inline] pub fn scale(self, s: f64) -> Self { C { re: self.re * s, im: self.im * s } }
}

impl Add for C { type Output = C; #[inline] fn add(self, o: C) -> C { C::new(self.re + o.re, self.im + o.im) } }
impl Sub for C { type Output = C; #[inline] fn sub(self, o: C) -> C { C::new(self.re - o.re, self.im - o.im) } }
impl Mul for C { type Output = C; #[inline] fn mul(self, o: C) -> C { C::new(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re) } }
impl Div for C { type Output = C; #[inline] fn div(self, o: C) -> C { self * o.inv() } }
impl Neg for C { type Output = C; #[inline] fn neg(self) -> C { C::new(-self.re, -self.im) } }

/// Zero-trigonometry stereographic polar box:
/// `w = r * i^q * ((1 - t^2) + 2 i t) / (1 + t^2)`,
/// with `r in [r_lo/S, r_hi/S]`, `t in [t_lo/S, t_hi/S] subset [0, 1]`, `q in {0, 1, 2, 3}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PolarBox {
    pub q: u8,
    pub r_lo: i64,
    pub r_hi: i64,
    pub t_lo: i64,
    pub t_hi: i64,
}

#[inline]
pub fn rot_q_f64(q: u8, re: f64, im: f64) -> (f64, f64) {
    match q & 3 {
        0 => (re, im),
        1 => (-im, re),
        2 => (-re, -im),
        _ => (im, -re),
    }
}

impl PolarBox {
    pub fn full_quad(q: u8, r_lo: i64, r_hi: i64) -> Self {
        Self { q, r_lo, r_hi, t_lo: 0, t_hi: S_I }
    }

    pub fn split_r(&self) -> (Self, Self) {
        let mid = (self.r_lo + self.r_hi) / 2;
        (Self { r_hi: mid, ..*self }, Self { r_lo: mid, ..*self })
    }

    pub fn split_t(&self) -> (Self, Self) {
        let mid = (self.t_lo + self.t_hi) / 2;
        (Self { t_hi: mid, ..*self }, Self { t_lo: mid, ..*self })
    }

    pub fn is_valid(&self) -> bool {
        self.q < 4
            && self.r_lo >= 0
            && self.r_lo <= self.r_hi
            && self.r_hi <= S_I
            && self.t_lo >= 0
            && self.t_lo <= self.t_hi
            && self.t_hi <= S_I
    }

    /// Center `(re, im)` and rigorous Euclidean radius bound matching `PolarBox.mem_norm_sub_center_le`.
    pub fn center_and_radius_f64(&self) -> ((f64, f64), f64) {
        let r0 = 0.5 * (self.r_lo + self.r_hi) as f64 / S_F;
        let dr = 0.5 * (self.r_hi - self.r_lo) as f64 / S_F;
        let t0 = 0.5 * (self.t_lo + self.t_hi) as f64 / S_F;
        let dt = 0.5 * (self.t_hi - self.t_lo) as f64 / S_F;
        let t_lo = self.t_lo as f64 / S_F;
        let r_hi = self.r_hi as f64 / S_F;
        let d0 = 1.0 + t0 * t0;
        let u0_re = (1.0 - t0 * t0) / d0;
        let u0_im = (2.0 * t0) / d0;
        let (c_re, c_im) = rot_q_f64(self.q, r0 * u0_re, r0 * u0_im);
        let chord_sq = 4.0 * r_hi * r0 * dt * dt / ((1.0 + t_lo * t_lo) * d0);
        let rad = (dr * dr + chord_sq).sqrt();
        ((c_re, c_im), rad)
    }

    /// Returns `(min_dist_to_1_lower, max_dist_to_1_upper)` matching `PolarBox.mem_dist_to_one_bounds`.
    pub fn dist_to_one_bounds(&self) -> (f64, f64) {
        let ((cr, ci), d) = self.center_and_radius_f64();
        let dc = ((cr - 1.0).powi(2) + ci * ci).sqrt();
        ((dc - d).max(0.0), dc + d)
    }
}

/// Deterministic `nr x nt` grid partition matching `PolarBox.grid_cover`.
pub fn split_grid(q: u8, r_lo: i64, r_hi: i64, nr: usize, nt: usize) -> Vec<PolarBox> {
    let mut out = Vec::with_capacity(nr * nt);
    for ir in 0..nr {
        let rl = r_lo + ((r_hi - r_lo) * ir as i64) / nr as i64;
        let rh = r_lo + ((r_hi - r_lo) * (ir + 1) as i64) / nr as i64;
        for it in 0..nt {
            let tl = (S_I * it as i64) / nt as i64;
            let th = (S_I * (it + 1) as i64) / nt as i64;
            out.push(PolarBox { q, r_lo: rl, r_hi: rh, t_lo: tl, t_hi: th });
        }
    }
    out
}

/// Exact arbitrary-precision Schur-Cohn zero-freeness test on the closed unit disk `|u| <= 1`
/// (exact counterpart of Lean 4 `DualSmale11.schurCohnOk` / `schurCohn_zero_free`).
pub fn schur_cohn_exact(c_re: &[i128], c_im: &[i128]) -> bool {
    let mut len = c_re.len();
    while len > 1 && c_re[len - 1] == 0 && c_im[len - 1] == 0 {
        len -= 1;
    }
    if len == 0 || len > 16 {
        return false;
    }
    let mut r_i = [0i128; 16];
    let mut i_i = [0i128; 16];
    r_i[..len].copy_from_slice(&c_re[..len]);
    i_i[..len].copy_from_slice(&c_im[..len]);
    if r_i[0] == 0 && i_i[0] == 0 {
        return false;
    }

    // Exact overflow-guarded i128 initial steps (`|x| <= 2^60 => 4*x^2 <= 2^122 < i128::MAX`)
    const SAFE_LIM: i128 = 1i128 << 60;
    while len > 1 {
        let mut fits = true;
        for k in 0..len {
            if r_i[k].abs() > SAFE_LIM || i_i[k].abs() > SAFE_LIM {
                fits = false;
                break;
            }
        }
        if !fits {
            break;
        }
        let d = len - 1;
        let a0_re = r_i[0];
        let a0_im = i_i[0];
        let ad_re = r_i[d];
        let ad_im = i_i[d];
        let n0 = a0_re * a0_re + a0_im * a0_im;
        let nd = ad_re * ad_re + ad_im * ad_im;
        if n0 <= nd {
            return false;
        }
        let mut nxt_r = [0i128; 16];
        let mut nxt_i = [0i128; 16];
        let mut or_bits = 0i128;
        for k in 0..d {
            let pk_re = r_i[k];
            let pk_im = i_i[k];
            let qk_re = r_i[d - k];
            let qk_im = i_i[d - k];
            let t1_re = a0_re * pk_re + a0_im * pk_im;
            let t1_im = a0_re * pk_im - a0_im * pk_re;
            let t2_re = ad_re * qk_re + ad_im * qk_im;
            let t2_im = ad_im * qk_re - ad_re * qk_im;
            nxt_r[k] = t1_re - t2_re;
            nxt_i[k] = t1_im - t2_im;
            or_bits |= nxt_r[k] | nxt_i[k];
        }
        if or_bits != 0 {
            let tz = or_bits.trailing_zeros();
            if tz > 0 {
                for k in 0..d {
                    nxt_r[k] >>= tz;
                    nxt_i[k] >>= tz;
                }
            }
        }
        r_i[..d].copy_from_slice(&nxt_r[..d]);
        i_i[..d].copy_from_slice(&nxt_i[..d]);
        len = d;
        while len > 1 && r_i[len - 1] == 0 && i_i[len - 1] == 0 {
            len -= 1;
        }
    }
    if len <= 1 {
        return r_i[0] != 0 || i_i[0] != 0;
    }

    let mut p_re: Vec<BigInt> = r_i[..len].iter().map(|&x| BigInt::from(x)).collect();
    let mut p_im: Vec<BigInt> = i_i[..len].iter().map(|&x| BigInt::from(x)).collect();
    while len > 1 {
        let d = len - 1;
        let a0_re = &p_re[0];
        let a0_im = &p_im[0];
        let ad_re = &p_re[d];
        let ad_im = &p_im[d];
        let n0 = a0_re * a0_re + a0_im * a0_im;
        let nd = ad_re * ad_re + ad_im * ad_im;
        if n0 <= nd {
            return false;
        }
        let mut nxt_re = Vec::with_capacity(d);
        let mut nxt_im = Vec::with_capacity(d);
        for k in 0..d {
            let pk_re = &p_re[k];
            let pk_im = &p_im[k];
            let qk_re = &p_re[d - k];
            let qk_im = &p_im[d - k];
            let t1_re = a0_re * pk_re + a0_im * pk_im;
            let t1_im = a0_re * pk_im - a0_im * pk_re;
            let t2_re = ad_re * qk_re + ad_im * qk_im;
            let t2_im = ad_im * qk_re - ad_re * qk_im;
            nxt_re.push(t1_re - t2_re);
            nxt_im.push(t1_im - t2_im);
        }
        let mut min_tz = u64::MAX;
        for (r, i) in nxt_re.iter().zip(nxt_im.iter()) {
            if !r.is_zero() {
                min_tz = min_tz.min(r.trailing_zeros().unwrap_or(0));
            }
            if !i.is_zero() {
                min_tz = min_tz.min(i.trailing_zeros().unwrap_or(0));
            }
        }
        if min_tz > 0 && min_tz < u64::MAX {
            for r in &mut nxt_re { *r >>= min_tz; }
            for i in &mut nxt_im { *i >>= min_tz; }
        }
        p_re = nxt_re;
        p_im = nxt_im;
        len = d;
        while len > 1 && p_re[len - 1].is_zero() && p_im[len - 1].is_zero() {
            len -= 1;
        }
    }
    !p_re[0].is_zero() || !p_im[0].is_zero()
}
