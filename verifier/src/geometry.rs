//! Zero-trigonometry stereographic `PolarBox` interval geometry and Rouché-certified
//! exact `BigInt` Schur-Cohn zero-freeness test matching `DualSmale11/PolarBox.lean`
//! and `DualSmale11/SchurCohn.lean`.

use crate::interval::{CIv, Iv};
use num_bigint::BigInt;
use num_traits::Zero;

pub const S_I: i64 = 1 << 20; // 1_048_576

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

#[inline(always)]
pub fn rot_q_iv(q: u8, re: Iv, im: Iv) -> CIv {
    match q & 3 {
        0 => CIv::new(re, im),
        1 => CIv::new(-im, re),
        2 => CIv::new(-re, -im),
        _ => CIv::new(im, -re),
    }
}

impl PolarBox {
    pub fn full_quad(q: u8, r_lo: i64, r_hi: i64) -> Self {
        Self {
            q,
            r_lo,
            r_hi,
            t_lo: 0,
            t_hi: S_I,
        }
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

    /// Outward-rounded enclosure `(center_iv, radius_iv)` of `PolarBox.center` and
    /// `PolarBox.radius`, matching `PolarBox.mem_norm_sub_center_le`.
    pub fn center_and_radius_iv(&self) -> (CIv, Iv) {
        let two_s = Iv::from_i64(2 * S_I);
        let s_iv = Iv::from_i64(S_I);
        let r0 = Iv::from_i64(self.r_lo + self.r_hi) / two_s;
        let dr = Iv::from_i64(self.r_hi - self.r_lo) / two_s;
        let t0 = Iv::from_i64(self.t_lo + self.t_hi) / two_s;
        let dt = Iv::from_i64(self.t_hi - self.t_lo) / two_s;
        let t_lo = Iv::from_i64(self.t_lo) / s_iv;
        let r_hi = Iv::from_i64(self.r_hi) / s_iv;

        let t0_sq = t0.sqr();
        let d0 = Iv::ONE + t0_sq;
        let u0_re = (Iv::ONE - t0_sq) / d0;
        let u0_im = (Iv::TWO * t0) / d0;
        let center = rot_q_iv(self.q, r0 * u0_re, r0 * u0_im);

        let rad = if self.r_lo == self.r_hi && self.t_lo == self.t_hi {
            Iv::ZERO
        } else {
            let chord_sq =
                (Iv::from_i64(4) * r_hi * r0 * dt.sqr()) / ((Iv::ONE + t_lo.sqr()) * d0);
            (dr.sqr() + chord_sq).sqrt_nonneg()
        };
        (center, rad)
    }

    /// Certified enclosure `(min_dist_to_1, max_dist_to_1)` matching `PolarBox.mem_dist_to_one_bounds`.
    pub fn dist_to_one_bounds_iv(&self) -> (Iv, Iv) {
        let (center, rad) = self.center_and_radius_iv();
        let dc = (center - CIv::ONE).norm();
        ((dc - rad).max_zero(), dc + rad)
    }

    /// Certified check that `||B.center - 1|| + B.radius <= 1/5` (zero ad-hoc cushion).
    pub fn inside_stage0_ball(&self) -> bool {
        let (_, max_d1) = self.dist_to_one_bounds_iv();
        let one_fifth = Iv::from_ratio_i64(1, 5);
        max_d1.is_finite() && max_d1.hi <= one_fifth.lo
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
            out.push(PolarBox {
                q,
                r_lo: rl,
                r_hi: rh,
                t_lo: tl,
                t_hi: th,
            });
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
            for r in &mut nxt_re {
                *r >>= min_tz;
            }
            for i in &mut nxt_im {
                *i >>= min_tz;
            }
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

/// Rouché-certified zero-freeness test for an interval-enclosed polynomial
/// `f(zeta) = sum_{j=0}^{deg-1} c_j zeta^j` with `c_j in coeffs[j]`.
///
/// Constructs an exact dyadic approximation `f_tilde(zeta) = 2^{-S} sum (q_re[j] + i q_im[j]) zeta^j`,
/// proves `f_tilde` has ZERO roots in `|zeta| <= 1` using exact `BigInt` Schur-Cohn (`schur_cohn_exact`),
/// and returns `Some(delta_sc)` where `delta_sc` is a certified upper bound on
/// `sup_{|zeta|=1} |f(zeta) - f_tilde(zeta)| <= sum_j |c_j - c_tilde_j|`.
///
/// By Rouché's theorem, whenever the caller also certifies `min_{|zeta|=1} |f(zeta)| > delta_sc`,
/// `f` is guaranteed with 100% mathematical certainty to have ZERO roots in `|zeta| <= 1`.
pub fn schur_cohn_rouche_iv(coeffs: &[CIv]) -> Option<f64> {
    let deg = coeffs.len();
    if deg == 0 || deg > 16 {
        return None;
    }
    const SC_SHIFT: u32 = 36;
    let scale_f = (1u64 << SC_SHIFT) as f64;
    let scale_iv = Iv::point(scale_f);

    let mut q_re = [0i128; 16];
    let mut q_im = [0i128; 16];
    let mut delta_iv = Iv::ZERO;

    for (j, &c) in coeffs.iter().enumerate() {
        if !c.is_finite() {
            return None;
        }
        let mid_re = 0.5 * (c.re.lo + c.re.hi);
        let mid_im = 0.5 * (c.im.lo + c.im.hi);
        if !mid_re.is_finite() || !mid_im.is_finite() || mid_re.abs() > 1e15 || mid_im.abs() > 1e15 {
            return None;
        }
        let qr = (mid_re * scale_f).round() as i128;
        let qi = (mid_im * scale_f).round() as i128;
        q_re[j] = qr;
        q_im[j] = qi;

        let c_tilde = CIv::new(Iv::from_i128(qr) / scale_iv, Iv::from_i128(qi) / scale_iv);
        delta_iv = delta_iv + (c - c_tilde).norm();
    }

    if !delta_iv.is_finite() {
        return None;
    }
    if !schur_cohn_exact(&q_re[..deg], &q_im[..deg]) {
        return None;
    }
    Some(delta_iv.hi)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_schur_cohn_rouche() {
        // f(z) = 2 + z has its only root at z = -2 (outside |z| <= 1)
        let poly_ok = [CIv::point(2.0, 0.0), CIv::ONE];
        let delta = schur_cohn_rouche_iv(&poly_ok).expect("2 + z is zero-free on unit disk");
        assert!(delta < 1e-10);

        // f(z) = 1 + 2 z has a root at z = -1/2 (inside |z| <= 1)
        let poly_bad = [CIv::ONE, CIv::point(2.0, 0.0)];
        assert!(schur_cohn_rouche_iv(&poly_bad).is_none());
    }

    #[test]
    fn test_polar_box_stage0_ball() {
        // Point box at w = 1.0 has distance 0 <= 1/5
        let b_one = PolarBox {
            q: 0,
            r_lo: S_I,
            r_hi: S_I,
            t_lo: 0,
            t_hi: 0,
        };
        assert!(b_one.inside_stage0_ball());
        let (c, rad) = b_one.center_and_radius_iv();
        assert!(c.re.lo <= 1.0 && c.re.hi >= 1.0);
        assert!(c.im.lo <= 0.0 && c.im.hi >= 0.0);
        assert_eq!(rad, Iv::ZERO);

        // Box at w = -1.0 has distance 2 > 1/5
        let b_neg = PolarBox {
            q: 2,
            r_lo: S_I,
            r_hi: S_I,
            t_lo: 0,
            t_hi: 0,
        };
        assert!(!b_neg.inside_stage0_ball());
    }
}
