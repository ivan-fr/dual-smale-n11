//! Strictly read-only, 100% sound interval-arithmetic verifier for `OP_LEAF_GWS` (`0x10`)
//! leaves, matching Lean 4 `DualSmale11.BoxNodeClosed.of_gws_combo`.
//!
//! Uses:
//! - Certified Taylor `cos`/`sin` unit-circle points (`CIv::unit_circle_pt`, zero `libm` trig),
//! - Exact rational combinatorial table enclosed in `Iv`,
//! - Rouché-certified exact `BigInt` Schur-Cohn zero-freeness (`schur_cohn_rouche_iv`),
//! - Certified Complex-Ball Horner evaluation (`CertPoly`) with a priori IEEE-754 rounding +
//!   coefficient + unit-circle-point error bounds proved in `Iv` before the circle loop,
//! - Outward-rounded `Iv`/`CIv` arc Lipschitz + 2nd-order angular Taylor lower bound,
//! - Strict `lb.lo > 1.0` decision with ZERO ad-hoc floating-point cushions.

use crate::geometry::{schur_cohn_rouche_iv, PolarBox, S_I};
use crate::interval::{down, up, CIv, Iv};
use std::sync::OnceLock;

/// IEEE-754 binary64 unit roundoff `u = 2^{-53}` and smallest subnormal `eta = 2^{-1074}`.
const U_EPS: f64 = f64::EPSILON * 0.5;
const ETA_SUB: f64 = f64::from_bits(1);

/// Fast, branchless, 100% sound upward bound for a nonnegative IEEE-754 result `x = fl(r)` (`r >= 0`).
/// Proved for all normal and subnormal values: `fl(x * (1 + 4u) + 2^{-1022}) >= r`,
/// and propagates `+inf` / `NaN` cleanly.
#[inline(always)]
fn up_nonneg(x: f64) -> f64 {
    x * (1.0 + 2.0 * f64::EPSILON) + f64::MIN_POSITIVE
}

/// Precomputed certified unit-circle table:
/// every exact `u_k = exp(2 * pi * i * k / n)` lies within `max_delta` of `(pts[k].0, pts[k].1)`.
struct CircleTable {
    pts: Vec<(f64, f64)>,
    max_delta: f64,
}

static PTS32: OnceLock<CircleTable> = OnceLock::new();
static PTS64: OnceLock<CircleTable> = OnceLock::new();
static PTS128: OnceLock<CircleTable> = OnceLock::new();
static PTS512: OnceLock<CircleTable> = OnceLock::new();
static PTS2048: OnceLock<CircleTable> = OnceLock::new();
static TABLES: OnceLock<Vec<Vec<Vec<Iv>>>> = OnceLock::new();

const COMB11_I64: [[i64; 11]; 11] = {
    let mut c = [[0i64; 11]; 11];
    let mut i = 0;
    while i < 11 {
        c[i][0] = 1;
        let mut j = 1;
        while j <= i {
            c[i][j] = c[i - 1][j - 1] + c[i - 1][j];
            j += 1;
        }
        i += 1;
    }
    c
};

fn build_circle_table(n: usize) -> CircleTable {
    let mut pts = Vec::with_capacity(n);
    let mut max_delta = 0.0f64;
    for k in 0..n {
        let u_iv = CIv::unit_circle_pt(k, n);
        assert!(u_iv.is_finite());
        let ur = 0.5 * (u_iv.re.lo + u_iv.re.hi);
        let ui = 0.5 * (u_iv.im.lo + u_iv.im.hi);
        let delta = (u_iv - CIv::point(ur, ui)).norm().hi;
        assert!(delta.is_finite());
        if delta > max_delta {
            max_delta = delta;
        }
        pts.push((ur, ui));
    }
    CircleTable { pts, max_delta }
}

fn cached_circle_table(n_code: u8) -> Option<&'static CircleTable> {
    match n_code {
        0 => Some(PTS32.get_or_init(|| build_circle_table(32))),
        1 => Some(PTS64.get_or_init(|| build_circle_table(64))),
        2 => Some(PTS128.get_or_init(|| build_circle_table(128))),
        3 => Some(PTS512.get_or_init(|| build_circle_table(512))),
        4 => Some(PTS2048.get_or_init(|| build_circle_table(2048))),
        _ => None,
    }
}

fn make_table_n11(k_fixed: usize) -> Vec<Vec<Iv>> {
    let m = 9 - k_fixed;
    let mut tbl = vec![vec![Iv::ZERO; m + 1]; k_fixed + 1];
    for r in 0..=k_fixed {
        for j in 0..=m {
            let sgn = if (j + r) % 2 == 0 { 1i64 } else { -1i64 };
            let num = sgn * 11 * COMB11_I64[m][j];
            let den = ((j + r + 1) * (j + r + 2)) as i64;
            tbl[r][j] = Iv::from_ratio_i64(num, den);
        }
    }
    tbl
}

fn gws_table(k_fixed: usize) -> &'static [Vec<Iv>] {
    let all = TABLES.get_or_init(|| (0..=8).map(make_table_n11).collect());
    &all[k_fixed]
}

/// Certified Complex-Ball polynomial evaluator for `|u| = 1`.
///
/// Precomputes in outward-rounded `Iv`:
/// - an upper bound `B <= 1e150` on all intermediate Horner states (proving overflow impossible),
/// - a certified error radius `err` such that for EVERY exact `u` with `|u| = 1`, `|u - u_hat| <= max_delta`,
///   and every exact coefficient `c_j in poly[j]`,
///   `|sum_j c_j u^j - fl_horner(re, im, u_hat)| <= err`.
#[derive(Clone, Copy)]
struct CertPoly {
    deg: usize,
    re: [f64; 10],
    im: [f64; 10],
    err: f64,
}

impl CertPoly {
    fn from_civ(poly: &[CIv], max_delta: f64) -> Option<Self> {
        let deg = poly.len();
        if deg == 0 || deg > 10 || !max_delta.is_finite() || max_delta < 0.0 {
            return None;
        }
        let mut re = [0.0f64; 10];
        let mut im = [0.0f64; 10];
        let mut rho = [Iv::ZERO; 10];
        let mut c_abs = [Iv::ZERO; 10];

        for (j, &cj) in poly.iter().enumerate() {
            if !cj.is_finite() {
                return None;
            }
            let mr = 0.5 * (cj.re.lo + cj.re.hi);
            let mi = 0.5 * (cj.im.lo + cj.im.hi);
            if !mr.is_finite() || !mi.is_finite() {
                return None;
            }
            re[j] = mr;
            im[j] = mi;
            let mid = CIv::point(mr, mi);
            rho[j] = (cj - mid).norm();
            c_abs[j] = mid.norm();
            if !rho[j].is_finite() || !c_abs[j].is_finite() {
                return None;
            }
        }

        let six_u = Iv::point(6.0 * U_EPS);
        let two_u = Iv::point(2.0 * U_EPS);
        let eight_eta = Iv::point(8.0 * ETA_SUB);
        let du = Iv::point(max_delta);
        let w = Iv::ONE + du;

        let mut b = c_abs[deg - 1];
        let mut e = rho[deg - 1];
        if !b.is_finite() || !e.is_finite() || b.hi > 1e150 {
            return None;
        }
        for j in (0..(deg - 1)).rev() {
            let bw = b * w;
            // Exact IEEE-754 complex Horner step rounding bound:
            // `|fl(z * u_hat + c) - (z * u_hat + c)| <= 6u |z||u_hat| + 2u |c| + 8 eta`
            let step_round = six_u * bw + two_u * c_abs[j] + eight_eta;
            e = e + b * du + rho[j] + step_round;
            b = bw + c_abs[j] + step_round;
            if !b.is_finite() || !e.is_finite() || b.hi > 1e150 {
                return None;
            }
        }
        Some(CertPoly {
            deg,
            re,
            im,
            err: e.hi,
        })
    }

    fn from_iv(poly: &[Iv], max_delta: f64) -> Option<Self> {
        let mut tmp = [CIv::ZERO; 10];
        let deg = poly.len();
        if deg == 0 || deg > 10 {
            return None;
        }
        for j in 0..deg {
            tmp[j] = CIv::from_real(poly[j]);
        }
        Self::from_civ(&tmp[..deg], max_delta)
    }

    #[inline(always)]
    fn eval_f64(&self, u_re: f64, u_im: f64) -> (f64, f64) {
        let mut ar = self.re[self.deg - 1];
        let mut ai = self.im[self.deg - 1];
        let mut j = self.deg - 1;
        while j > 0 {
            j -= 1;
            let nr = ar * u_re - ai * u_im + self.re[j];
            let ni = ar * u_im + ai * u_re + self.im[j];
            ar = nr;
            ai = ni;
        }
        (ar, ai)
    }

    /// Sound `CIv` enclosure of `P(u)` at exact `u = exp(2*pi*i*k/n)`.
    #[inline(always)]
    fn eval_civ(&self, u_re: f64, u_im: f64) -> CIv {
        let (ar, ai) = self.eval_f64(u_re, u_im);
        let e = self.err;
        CIv::new(
            Iv::new(down(ar - e), up(ar + e)),
            Iv::new(down(ai - e), up(ai + e)),
        )
    }

    /// Sound upper bound on `|P(u)|` at exact `u = exp(2*pi*i*k/n)`.
    /// Since `|ar|, |ai| <= 1e150`, `s = fl(sqrt(fl(fl(ar^2) + fl(ai^2))))` satisfies
    /// `sqrt(ar^2 + ai^2) <= fl((1 + 4u) * s + 1e-160)` unconditionally (proved for all
    /// normal and subnormal inputs without overflow).
    #[inline(always)]
    fn eval_norm_upper(&self, u_re: f64, u_im: f64) -> f64 {
        let (ar, ai) = self.eval_f64(u_re, u_im);
        let s = (ar * ar + ai * ai).sqrt();
        let norm_hi = (1.0 + 2.0 * f64::EPSILON) * s + 1e-160;
        up_nonneg(norm_hi + self.err)
    }

    /// Sound lower bound on `|P(u)|` at exact `u = exp(2*pi*i*k/n)`.
    #[inline(always)]
    fn eval_norm_lower(&self, u_re: f64, u_im: f64) -> f64 {
        let (ar, ai) = self.eval_f64(u_re, u_im);
        let s = (ar * ar + ai * ai).sqrt();
        let norm_lo = (1.0 - 2.0 * f64::EPSILON) * s - 1e-160;
        down(down(norm_lo) - self.err)
    }
}

fn elem_sym_and_derivs(vals: &[CIv], l: usize) -> ([CIv; 10], [[CIv; 10]; 9]) {
    let mut e = [CIv::ZERO; 10];
    e[0] = CIv::ONE;
    for i in 0..l {
        let v = vals[i];
        for r in (1..=l).rev() {
            e[r] = e[r] + e[r - 1] * v;
        }
    }
    let mut derivs = [[CIv::ZERO; 10]; 9];
    for skip in 0..l {
        let mut sub = [CIv::ZERO; 10];
        sub[0] = CIv::ONE;
        for j in 0..l {
            if j == skip {
                continue;
            }
            let v = vals[j];
            for r in (1..l).rev() {
                sub[r] = sub[r] + sub[r - 1] * v;
            }
        }
        for r in 1..=l {
            derivs[skip][r] = sub[r - 1];
        }
    }
    (e, derivs)
}

fn elem_sym_rems(abs_vals: &[Iv], rads: &[Iv], l: usize) -> ([Iv; 10], [Iv; 10]) {
    let mut p_hi = [Iv::ZERO; 10];
    let mut p_c = [Iv::ZERO; 10];
    p_hi[0] = Iv::ONE;
    p_c[0] = Iv::ONE;
    for p in 0..l {
        let hi = abs_vals[p] + rads[p];
        let cc = abs_vals[p];
        for r in (1..=l).rev() {
            p_hi[r] = p_hi[r] + p_hi[r - 1] * hi;
            p_c[r] = p_c[r] + p_c[r - 1] * cc;
        }
    }
    let mut lin = [Iv::ZERO; 10];
    for skip in 0..l {
        let mut sub = [Iv::ZERO; 10];
        sub[0] = Iv::ONE;
        for j in 0..l {
            if j == skip {
                continue;
            }
            let cc = abs_vals[j];
            for r in (1..l).rev() {
                sub[r] = sub[r] + sub[r - 1] * cc;
            }
        }
        let rs = rads[skip];
        for r in 1..=l {
            lin[r] = lin[r] + rs * sub[r - 1];
        }
    }
    let mut tot = [Iv::ZERO; 10];
    let mut quad = [Iv::ZERO; 10];
    for r in 0..=l {
        let diff = p_hi[r] - p_c[r];
        tot[r] = diff.max_zero();
        quad[r] = (diff - lin[r]).max_zero();
    }
    (tot, quad)
}

struct SlotTaylor {
    idx: usize,
    deg: usize,
    c_poly: [CIv; 10],
    d_poly: [[CIv; 10]; 9],
    rem_lip: Iv,
    rem_const: Iv,
    dz2: Iv,
    r_inv_over_z2: Iv,
    sh2_poly: [CIv; 10],
    n_c1: usize,
    cross1_w: [Iv; 9],
    cross1_p: [[CIv; 10]; 9],
    n_br0: usize,
    br0_w: [Iv; 9],
    br0_p: [[CIv; 10]; 9],
    n_br: usize,
    br_w: [Iv; 9],
    br_p: [[Iv; 10]; 9],
}

/// Compiled sound complex-ball remainder evaluator for one active slot.
struct SlotRemEval {
    idx: usize,
    rem_const_hi: f64,
    r_inv_over_z2_hi: f64,
    dz2_hi: f64,
    d_self_poly: Option<CertPoly>,
    sh2_poly: Option<CertPoly>,
    n_c1: usize,
    cross1_w: [f64; 9],
    cross1_p: [CertPoly; 9],
    n_br0: usize,
    br0_w: [f64; 9],
    br0_p: [CertPoly; 9],
    n_br: usize,
    br_w: [f64; 9],
    br_p: [CertPoly; 9],
}

impl SlotRemEval {
    fn build(st: &SlotTaylor, max_delta: f64) -> Option<Self> {
        let deg = st.deg;
        let dummy = CertPoly {
            deg: 1,
            re: [0.0; 10],
            im: [0.0; 10],
            err: 0.0,
        };
        let mut cross1_w = [0.0f64; 9];
        let mut cross1_p = [dummy; 9];
        let mut br0_w = [0.0f64; 9];
        let mut br0_p = [dummy; 9];
        let mut br_w = [0.0f64; 9];
        let mut br_p = [dummy; 9];

        if st.idx == 0 {
            for b in 0..st.n_br {
                if !st.br_w[b].is_finite() {
                    return None;
                }
                br_w[b] = st.br_w[b].hi;
                br_p[b] = CertPoly::from_iv(&st.br_p[b][..deg], max_delta)?;
            }
            Some(SlotRemEval {
                idx: 0,
                rem_const_hi: 0.0,
                r_inv_over_z2_hi: 0.0,
                dz2_hi: 0.0,
                d_self_poly: None,
                sh2_poly: None,
                n_c1: 0,
                cross1_w,
                cross1_p,
                n_br0: 0,
                br0_w,
                br0_p,
                n_br: st.n_br,
                br_w,
                br_p,
            })
        } else {
            if !st.rem_const.is_finite() || !st.r_inv_over_z2.is_finite() || !st.dz2.is_finite() {
                return None;
            }
            let d_self_poly = Some(CertPoly::from_civ(
                &st.d_poly[st.idx - 1][..deg],
                max_delta,
            )?);
            let sh2_poly = Some(CertPoly::from_civ(&st.sh2_poly[..deg], max_delta)?);
            for c_i in 0..st.n_c1 {
                if !st.cross1_w[c_i].is_finite() {
                    return None;
                }
                cross1_w[c_i] = st.cross1_w[c_i].hi;
                cross1_p[c_i] = CertPoly::from_civ(&st.cross1_p[c_i][..deg], max_delta)?;
            }
            for b_i in 0..st.n_br0 {
                if !st.br0_w[b_i].is_finite() {
                    return None;
                }
                br0_w[b_i] = st.br0_w[b_i].hi;
                br0_p[b_i] = CertPoly::from_civ(&st.br0_p[b_i][..deg], max_delta)?;
            }
            Some(SlotRemEval {
                idx: st.idx,
                rem_const_hi: st.rem_const.hi,
                r_inv_over_z2_hi: st.r_inv_over_z2.hi,
                dz2_hi: st.dz2.hi,
                d_self_poly,
                sh2_poly,
                n_c1: st.n_c1,
                cross1_w,
                cross1_p,
                n_br0: st.n_br0,
                br0_w,
                br0_p,
                n_br: 0,
                br_w,
                br_p,
            })
        }
    }

    /// Sound upper bound on slot remainder at exact `u = exp(2*pi*i*k/n)`.
    /// Uses outward-rounded `up_nonneg(...)` on every non-negative multiply and add.
    #[inline(always)]
    fn eval_rem_upper(&self, u_re: f64, u_im: f64) -> f64 {
        if self.idx == 0 {
            let mut rm = 0.0f64;
            for b in 0..self.n_br {
                let term = up_nonneg(self.br_w[b] * self.br_p[b].eval_norm_upper(u_re, u_im));
                rm = up_nonneg(rm + term);
            }
            rm
        } else {
            let d_self = self.d_self_poly.unwrap().eval_norm_upper(u_re, u_im);
            let sh2 = self.sh2_poly.unwrap().eval_norm_upper(u_re, u_im);
            let mut rm = up_nonneg(self.rem_const_hi + up_nonneg(d_self * self.r_inv_over_z2_hi));
            rm = up_nonneg(rm + up_nonneg(sh2 * self.dz2_hi));
            for c_i in 0..self.n_c1 {
                let term =
                    up_nonneg(self.cross1_w[c_i] * self.cross1_p[c_i].eval_norm_upper(u_re, u_im));
                rm = up_nonneg(rm + term);
            }
            for b_i in 0..self.n_br0 {
                let term =
                    up_nonneg(self.br0_w[b_i] * self.br0_p[b_i].eval_norm_upper(u_re, u_im));
                rm = up_nonneg(rm + term);
            }
            rm
        }
    }
}

fn build_slot_taylor(
    tbl: &[Vec<Iv>],
    centers: &[CIv],
    rads: &[Iv],
    idx: usize,
    r_max: Iv,
) -> Option<SlotTaylor> {
    let k_fixed = centers.len() - 1;
    let m = 9 - k_fixed;
    let deg = m + 1;
    let c0 = centers[idx];
    let d0 = rads[idx];
    let c0_abs = c0.norm();
    let rho0 = c0_abs - d0;
    if !rho0.is_finite() || rho0.lo <= 0.0 || !c0_abs.is_finite() || c0_abs.lo <= 0.0 {
        return None;
    }

    let mut others_idx = [0usize; 9];
    let mut others_c = [CIv::ZERO; 9];
    let mut others_abs = [Iv::ZERO; 9];
    let mut others_d = [Iv::ZERO; 9];
    let mut oi = 0usize;
    for j in 0..=k_fixed {
        if j == idx {
            continue;
        }
        others_idx[oi] = j;
        others_c[oi] = centers[j];
        others_abs[oi] = centers[j].norm();
        others_d[oi] = rads[j];
        oi += 1;
    }

    let (e_c, de_c) = elem_sym_and_derivs(&others_c, k_fixed);
    let (e_tot_rem, e_quad_rem) = elem_sym_rems(&others_abs, &others_d, k_fixed);

    let z0 = c0.inv();
    if !z0.is_finite() {
        return None;
    }
    let z0_abs = z0.norm();
    let mut z0_p = [CIv::ONE; 11];
    let mut z0_abs_p = [Iv::ONE; 11];
    for p in 1..11 {
        z0_p[p] = z0_p[p - 1] * z0;
        z0_abs_p[p] = z0_abs_p[p - 1] * z0_abs;
    }
    let mut r_p = [Iv::ONE; 10];
    for j in 1..=m {
        r_p[j] = r_p[j - 1] * r_max;
    }

    let mut c_poly = [CIv::ZERO; 10];
    for j in 0..=m {
        let mut cj = CIv::ZERO;
        for r in 0..=k_fixed {
            cj = cj + (e_c[r] * z0_p[j + r]).scale(tbl[r][j] * r_p[j]);
        }
        c_poly[j] = cj;
    }

    let dz = if idx == 0 {
        Iv::ZERO
    } else {
        d0 / (c0_abs * rho0)
    };
    let r_inv = if idx == 0 {
        Iv::ZERO
    } else {
        d0.sqr() / (c0_abs.sqr() * rho0)
    };
    let neg_z2 = -(z0 * z0);
    let z_hi = Iv::ONE / rho0;
    if !dz.is_finite() || !r_inv.is_finite() || !z_hi.is_finite() {
        return None;
    }
    let mut z_hi_p = [Iv::ONE; 11];
    for p in 1..11 {
        z_hi_p[p] = z_hi_p[p - 1] * z_hi;
    }

    let mut d_poly = [[CIv::ZERO; 10]; 9];
    for s in 0..k_fixed {
        if others_idx[s] == 0 {
            continue;
        }
        let var_p = others_idx[s] - 1;
        for j in 0..=m {
            let mut coeff = CIv::ZERO;
            for r in 1..=k_fixed {
                coeff = coeff + (de_c[s][r] * z0_p[j + r]).scale(tbl[r][j] * r_p[j]);
            }
            d_poly[var_p][j] = coeff;
        }
    }
    if idx > 0 {
        let var_p = idx - 1;
        for j in 0..=m {
            let mut coeff = CIv::ZERO;
            for r in 0..=k_fixed {
                if j + r >= 1 {
                    let scale = Iv::from_i64((j + r) as i64) * tbl[r][j] * r_p[j];
                    coeff = coeff + (e_c[r] * z0_p[j + r - 1] * neg_z2).scale(scale);
                }
            }
            d_poly[var_p][j] = coeff;
        }
    }

    let mut rem_lip = Iv::ZERO;
    for j in 1..=m {
        let mut rem_j = Iv::ZERO;
        for r in 0..=k_fixed {
            let mut t_rem = e_quad_rem[r] * z_hi_p[j + r];
            if idx > 0 {
                let z_diff_raw = z_hi_p[j + r] - z0_abs_p[j + r];
                let z_diff = z_diff_raw.max_zero();
                let z_quad = (z_diff_raw
                    - Iv::from_i64((j + r) as i64) * z0_abs_p[(j + r).saturating_sub(1)] * dz)
                    .max_zero();
                t_rem = t_rem + e_tot_rem[r] * z_diff + e_c[r].norm() * z_quad;
            }
            rem_j = rem_j + tbl[r][j].abs() * r_p[j] * t_rem;
        }
        rem_lip = rem_lip + Iv::from_i64(j as i64) * rem_j;
    }

    let mut rem_const = Iv::ZERO;
    let mut sh2_poly = [CIv::ZERO; 10];
    let mut cross1_w = [Iv::ZERO; 9];
    let mut cross1_p = [[CIv::ZERO; 10]; 9];
    let mut n_c1 = 0usize;
    let mut br0_w = [Iv::ZERO; 9];
    let mut br0_p = [[CIv::ZERO; 10]; 9];
    let mut n_br0 = 0usize;
    let mut br_w = [Iv::ZERO; 9];
    let mut br_p = [[Iv::ZERO; 10]; 9];
    let mut n_br = 0usize;
    let dz2 = dz.sqr();
    let r_inv_over_z2 = r_inv / z0.norm_sq();
    if !r_inv_over_z2.is_finite() {
        return None;
    }

    if idx == 0 {
        for r in 2..=k_fixed {
            if e_quad_rem[r].hi > 0.0 {
                br_w[n_br] = e_quad_rem[r];
                for j in 0..=m {
                    br_p[n_br][j] = tbl[r][j] * r_p[j];
                }
                n_br += 1;
            }
        }
    } else {
        for j in 0..=m {
            let mut c = CIv::ZERO;
            for r in 0..=k_fixed {
                if j + r >= 2 {
                    let scale = Iv::from_i64(COMB11_I64[j + r][2]) * tbl[r][j] * r_p[j];
                    c = c + (e_c[r] * z0_p[j + r - 2]).scale(scale);
                }
            }
            sh2_poly[j] = c;
        }
        let mut dzk = dz2 * dz;
        for q in 3..10 {
            let mut sum_j = Iv::ZERO;
            for j in 0..=m {
                let mut c = CIv::ZERO;
                for r in 0..=k_fixed {
                    if j + r >= q {
                        let scale = Iv::from_i64(COMB11_I64[j + r][q]) * tbl[r][j] * r_p[j];
                        c = c + (e_c[r] * z0_p[j + r - q]).scale(scale);
                    }
                }
                sum_j = sum_j + c.norm();
            }
            rem_const = rem_const + sum_j * dzk;
            dzk = dzk * dz;
        }
        for s in 0..k_fixed {
            if others_idx[s] == 0 {
                continue;
            }
            let dp = others_d[s];
            cross1_w[n_c1] = dp * dz;
            for j in 0..=m {
                let mut c = CIv::ZERO;
                for r in 1..=k_fixed {
                    let scale = Iv::from_i64((j + r) as i64) * tbl[r][j] * r_p[j];
                    c = c + (de_c[s][r] * z0_p[j + r - 1]).scale(scale);
                }
                cross1_p[n_c1][j] = c;
            }
            n_c1 += 1;
            let mut dzq = dz2;
            for q in 2..10 {
                let mut sum_j = Iv::ZERO;
                for j in 0..=m {
                    let mut c = CIv::ZERO;
                    for r in 1..=k_fixed {
                        if j + r >= q {
                            let scale = Iv::from_i64(COMB11_I64[j + r][q]) * tbl[r][j] * r_p[j];
                            c = c + (de_c[s][r] * z0_p[j + r - q]).scale(scale);
                        }
                    }
                    sum_j = sum_j + c.norm();
                }
                rem_const = rem_const + sum_j * dp * dzq;
                dzq = dzq * dz;
            }
        }
        for r in 2..=k_fixed {
            if e_quad_rem[r].hi > 0.0 {
                br0_w[n_br0] = e_quad_rem[r];
                for j in 0..=m {
                    br0_p[n_br0][j] = z0_p[j + r].scale(tbl[r][j] * r_p[j]);
                }
                n_br0 += 1;
                let mut dzq = dz;
                for q in 1..10 {
                    let mut sum_j = Iv::ZERO;
                    for j in 0..=m {
                        if j + r >= q {
                            sum_j = sum_j
                                + Iv::from_i64(COMB11_I64[j + r][q])
                                    * z0_abs_p[j + r - q]
                                    * tbl[r][j].abs()
                                    * r_p[j];
                        }
                    }
                    rem_const = rem_const + e_quad_rem[r] * sum_j * dzq;
                    dzq = dzq * dz;
                }
            }
        }
    }

    if !rem_lip.is_finite() || !rem_const.is_finite() {
        return None;
    }

    Some(SlotTaylor {
        idx,
        deg,
        c_poly,
        d_poly,
        rem_lip,
        rem_const,
        dz2,
        r_inv_over_z2,
        sh2_poly,
        n_c1,
        cross1_w,
        cross1_p,
        n_br0,
        br0_w,
        br0_p,
        n_br,
        br_w,
        br_p,
    })
}

/// Independently verify a deserialized `OP_LEAF_GWS` certificate on `(boxes, r_cur_i)`
/// using 100% sound outward-rounded interval arithmetic + Rouché-certified `BigInt` Schur-Cohn.
pub fn verify_gws_leaf(
    boxes: &[PolarBox],
    r_cur_i: i64,
    n_code: u8,
    weights_q28: &[(i32, i32)],
) -> bool {
    let k_fixed = boxes.len();
    if k_fixed > 8 || weights_q28.len() != k_fixed + 1 || r_cur_i <= 0 || r_cur_i > S_I {
        return false;
    }
    let circle = match cached_circle_table(n_code) {
        Some(t) => t,
        None => return false,
    };
    let tbl = gws_table(k_fixed);
    let r_max = Iv::from_ratio_i64(r_cur_i, S_I);

    let mut centers = [CIv::ZERO; 10];
    let mut rads = [Iv::ZERO; 10];
    centers[0] = CIv::ONE;
    rads[0] = Iv::ZERO;
    for (i, b) in boxes.iter().enumerate() {
        let (c, rad) = b.center_and_radius_iv();
        if !c.is_finite() || !rad.is_finite() {
            return false;
        }
        centers[i + 1] = c;
        // Use exact real upper bound `d_p = rad.hi >= B_p.radius` consistently everywhere
        rads[i + 1] = Iv::point(rad.hi);
    }
    let var_rads = &rads[1..=k_fixed];

    let mut q_sum = Iv::ZERO;
    for &(qr, qi) in weights_q28 {
        let q = CIv::new(Iv::from_i64(qr as i64), Iv::from_i64(qi as i64));
        q_sum = q_sum + q.norm();
    }
    if !q_sum.is_finite() || q_sum.lo <= 0.0 {
        return false;
    }

    let mut slots: Vec<SlotTaylor> = Vec::with_capacity(k_fixed + 1);
    let mut act_w: Vec<CIv> = Vec::with_capacity(k_fixed + 1);
    let mut act_abs: Vec<Iv> = Vec::with_capacity(k_fixed + 1);
    for (idx, &(qr, qi)) in weights_q28.iter().enumerate() {
        if qr == 0 && qi == 0 {
            continue;
        }
        let sp = match build_slot_taylor(tbl, &centers[..=k_fixed], &rads[..=k_fixed], idx, r_max) {
            Some(v) => v,
            None => return false,
        };
        let qw = CIv::new(
            Iv::from_i64(qr as i64) / q_sum,
            Iv::from_i64(qi as i64) / q_sum,
        );
        if !qw.is_finite() {
            return false;
        }
        slots.push(sp);
        act_w.push(qw);
        act_abs.push(qw.norm());
    }
    if slots.is_empty() {
        return false;
    }

    let deg = slots[0].deg;
    let n_act = slots.len();
    let n_pts = circle.pts.len();
    let max_delta = circle.max_delta;
    let h = Iv::PI / Iv::from_i64(n_pts as i64);

    let mut cs = [CIv::ZERO; 10];
    for a in 0..n_act {
        for j in 0..deg {
            cs[j] = cs[j] + slots[a].c_poly[j] * act_w[a];
        }
    }

    // 1. Rouché-certified exact BigInt Schur-Cohn zero-freeness on `|u| <= 1`.
    //    `delta_sc` rigorously bounds `sup_{|u|=1} |f_{u_c}(u) - f_tilde(u)|`.
    //    Because Step 2 proves `min_{|u|=1} |f_{u_c}(u)| > 1.0`, checking `delta_sc < 1.0`
    //    guarantees `|f_{u_c}(u) - f_tilde(u)| < |f_{u_c}(u)|` on `|u| = 1`, transferring
    //    zero-freeness of `f_tilde` to `f_{u_c}` by Rouché's theorem with 0 rounding trust.
    let delta_sc = match schur_cohn_rouche_iv(&cs[..deg]) {
        Some(d) if d.is_finite() && d < 1.0 => d,
        _ => return false,
    };
    let _ = delta_sc;

    // 2. Combined-derivative arc Lipschitz + 2nd-order angular Taylor lower bound on `|u| = 1`
    let mut m2_ang = Iv::ZERO;
    for j in 1..deg {
        m2_ang = m2_ang + Iv::from_i64((j * j) as i64) * cs[j].norm();
    }
    let mut d_comb = [[CIv::ZERO; 10]; 9];
    let mut d_err_lip = Iv::ZERO;
    for p in 0..k_fixed {
        for a in 0..n_act {
            for j in 0..deg {
                d_comb[p][j] = d_comb[p][j] + slots[a].d_poly[p][j] * act_w[a];
            }
        }
        for j in 1..deg {
            d_err_lip = d_err_lip + Iv::from_i64(j as i64) * d_comb[p][j].norm() * var_rads[p];
        }
    }
    let mut rem_lip_tot = Iv::ZERO;
    for a in 0..n_act {
        rem_lip_tot = rem_lip_tot + act_abs[a] * slots[a].rem_lip;
    }
    let arc2 = Iv::HALF * m2_ang * h.sqr() + (d_err_lip + rem_lip_tot) * h;
    if !arc2.is_finite() {
        return false;
    }
    let arc2_hi = arc2.hi;

    // Compile sound Complex-Ball Horner evaluators once before the circle loop
    let cs_ball = match CertPoly::from_civ(&cs[..deg], max_delta) {
        Some(p) => p,
        None => return false,
    };
    // Tangent derivative polynomial `b_tan(u) = i * u * f'(u) = sum_{j=1}^{deg-1} (i * j * cs[j]) u^j`
    let mut btan_coeffs = [CIv::ZERO; 10];
    for j in 1..deg {
        let jc = cs[j].scale(Iv::from_i64(j as i64));
        btan_coeffs[j] = CIv::new(-jc.im, jc.re);
    }
    let btan_ball = match CertPoly::from_civ(&btan_coeffs[..deg], max_delta) {
        Some(p) => p,
        None => return false,
    };

    let mut d_comb_balls = [cs_ball; 9];
    for p in 0..k_fixed {
        d_comb_balls[p] = match CertPoly::from_civ(&d_comb[p][..deg], max_delta) {
            Some(b) => b,
            None => return false,
        };
    }
    let mut slot_rems: Vec<SlotRemEval> = Vec::with_capacity(n_act);
    let mut act_abs_hi = [0.0f64; 10];
    for a in 0..n_act {
        if !act_abs[a].is_finite() {
            return false;
        }
        act_abs_hi[a] = act_abs[a].hi;
        match SlotRemEval::build(&slots[a], max_delta) {
            Some(ev) => slot_rems.push(ev),
            None => return false,
        }
    }

    let neg_h = -h;
    let h_hi = h.hi;
    for &(u_re, u_im) in &circle.pts {
        let v_norm_lo = cs_ball.eval_norm_lower(u_re, u_im);
        if !v_norm_lo.is_finite() || v_norm_lo <= 1.0 {
            return false;
        }
        let mut d_err_hi = 0.0f64;
        for p in 0..k_fixed {
            let term = up_nonneg(d_comb_balls[p].eval_norm_upper(u_re, u_im) * var_rads[p].hi);
            d_err_hi = up_nonneg(d_err_hi + term);
        }
        let mut rm_hi = 0.0f64;
        for a in 0..n_act {
            let term = up_nonneg(act_abs_hi[a] * slot_rems[a].eval_rem_upper(u_re, u_im));
            rm_hi = up_nonneg(rm_hi + term);
        }
        let err_tot_hi = up_nonneg(up_nonneg(d_err_hi + rm_hi) + arc2_hi);
        if !err_tot_hi.is_finite() {
            return false;
        }
        // Fast reject: `seg_min <= |v|`, so if `|v| - err_tot <= 1.0` no tangent refinement can pass
        if down(v_norm_lo - err_tot_hi) <= 1.0 {
            return false;
        }

        // Fast 100%-sound triangle-inequality arc lower bound:
        // `min_{t in [-h, h]} |v + t * b_tan| >= |v| - h * |b_tan|`
        let b_norm_hi = btan_ball.eval_norm_upper(u_re, u_im);
        let seg_lb_tri = down(v_norm_lo - up_nonneg(h_hi * b_norm_hi));
        if seg_lb_tri.is_finite() && down(seg_lb_tri - err_tot_hi) > 1.0 {
            continue;
        }

        // Exact interval tangent-segment minimizer when triangle bound is tight:
        // `t_star = clamp(-<v, b_tan> / |b_tan|^2, -h, h)`
        let v = cs_ball.eval_civ(u_re, u_im);
        let b_tan = btan_ball.eval_civ(u_re, u_im);
        let b2 = b_tan.norm_sq();
        let seg_min_lo = if b2.is_finite() && b2.lo > 0.0 {
            let dot = v.re * b_tan.re + v.im * b_tan.im;
            let t_star = (-dot / b2).clamp_iv(neg_h, h);
            let seg_lb_quad = (v + b_tan.scale(t_star)).norm().lo;
            seg_lb_quad.max(seg_lb_tri)
        } else {
            seg_lb_tri
        };

        if !seg_min_lo.is_finite() {
            return false;
        }
        let lb_lo = down(seg_min_lo - err_tot_hi);
        // Strict `lb_lo > 1.0` with ZERO ad-hoc cushions
        if !lb_lo.is_finite() || lb_lo <= 1.0 {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    fn horner_civ_ref(poly: &[CIv], u: CIv) -> CIv {
        let mut acc = CIv::ZERO;
        for &c in poly.iter().rev() {
            acc = acc * u + c;
        }
        acc
    }

    #[test]
    fn test_cert_poly_matches_reference_civ() {
        let table = cached_circle_table(2).unwrap(); // N = 128
        let poly = [
            CIv::new(Iv::from_ratio_i64(11, 3), Iv::from_ratio_i64(-7, 5)),
            CIv::new(Iv::from_ratio_i64(-2, 7), Iv::from_ratio_i64(5, 9)),
            CIv::new(Iv::from_ratio_i64(13, 11), Iv::from_ratio_i64(-3, 13)),
            CIv::new(Iv::from_ratio_i64(-1, 6), Iv::from_ratio_i64(4, 15)),
            CIv::new(Iv::from_ratio_i64(7, 17), Iv::from_ratio_i64(2, 19)),
        ];
        let cp = CertPoly::from_civ(&poly, table.max_delta).unwrap();
        assert!(cp.err < 1e-12, "unexpectedly wide err {}", cp.err);
        for k in 0..128 {
            let u_iv = CIv::unit_circle_pt(k, 128);
            let ref_val = horner_civ_ref(&poly, u_iv);
            let (ur, ui) = table.pts[k];
            let ball_val = cp.eval_civ(ur, ui);
            // Both intervals enclose the exact mathematical value, so they MUST overlap
            assert!(ball_val.re.overlaps(ref_val.re));
            assert!(ball_val.im.overlaps(ref_val.im));
            let n_hi = cp.eval_norm_upper(ur, ui);
            let n_lo = cp.eval_norm_lower(ur, ui);
            assert!(n_hi >= ref_val.norm().lo);
            assert!(n_lo <= ref_val.norm().hi);
            assert!((n_hi - ref_val.norm().hi).abs() < 1e-11);
            assert!((n_lo - ref_val.norm().lo).abs() < 1e-11);
        }
    }
}
