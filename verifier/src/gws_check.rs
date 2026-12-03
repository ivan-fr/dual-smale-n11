//! Strictly read-only verifier for `OP_LEAF_GWS` (`0x10`) leaves,
//! matching Lean 4 `DualSmale11.BoxNodeClosed.of_gws_combo`.

use crate::geometry::{schur_cohn_exact, PolarBox, C};
use std::sync::OnceLock;

static PTS32: OnceLock<Vec<C>> = OnceLock::new();
static PTS64: OnceLock<Vec<C>> = OnceLock::new();
static PTS128: OnceLock<Vec<C>> = OnceLock::new();
static PTS512: OnceLock<Vec<C>> = OnceLock::new();
static PTS2048: OnceLock<Vec<C>> = OnceLock::new();
static TABLES: OnceLock<Vec<Vec<Vec<f64>>>> = OnceLock::new();

const COMB11: [[f64; 11]; 11] = {
    let mut c = [[0.0; 11]; 11];
    let mut i = 0;
    while i < 11 {
        c[i][0] = 1.0;
        let mut j = 1;
        while j <= i {
            c[i][j] = c[i - 1][j - 1] + c[i - 1][j];
            j += 1;
        }
        i += 1;
    }
    c
};

fn circle_pts(n: usize) -> Vec<C> {
    (0..n)
        .map(|k| {
            let th = std::f64::consts::TAU * (k as f64) / (n as f64);
            C::new(th.cos(), th.sin())
        })
        .collect()
}

fn cached_circle_pts(n_code: u8) -> Option<&'static [C]> {
    match n_code {
        0 => Some(PTS32.get_or_init(|| circle_pts(32)).as_slice()),
        1 => Some(PTS64.get_or_init(|| circle_pts(64)).as_slice()),
        2 => Some(PTS128.get_or_init(|| circle_pts(128)).as_slice()),
        3 => Some(PTS512.get_or_init(|| circle_pts(512)).as_slice()),
        4 => Some(PTS2048.get_or_init(|| circle_pts(2048)).as_slice()),
        _ => None,
    }
}

fn make_table_n11(k_fixed: usize) -> Vec<Vec<f64>> {
    let m = 9 - k_fixed;
    let mut tbl = vec![vec![0.0; m + 1]; k_fixed + 1];
    for r in 0..=k_fixed {
        for j in 0..=m {
            let sgn = if (j + r) % 2 == 0 { 1.0 } else { -1.0 };
            tbl[r][j] = sgn * 11.0 * COMB11[m][j] / ((j + r + 1) * (j + r + 2)) as f64;
        }
    }
    tbl
}

fn gws_table(k_fixed: usize) -> &'static [Vec<f64>] {
    let all = TABLES.get_or_init(|| (0..=8).map(make_table_n11).collect());
    &all[k_fixed]
}

#[inline(always)]
fn horner_c(poly: &[C], u: C) -> C {
    let mut acc = C::ZERO;
    for &c in poly.iter().rev() {
        acc = acc * u + c;
    }
    acc
}

#[inline(always)]
fn horner_r(poly: &[f64], u: C) -> C {
    let mut acc = C::ZERO;
    for &c in poly.iter().rev() {
        acc = C::new(acc.re * u.re - acc.im * u.im + c, acc.re * u.im + acc.im * u.re);
    }
    acc
}

fn elem_sym_and_derivs(vals: &[C], l: usize) -> ([C; 10], [[C; 10]; 9]) {
    let mut e = [C::ZERO; 10];
    e[0] = C::ONE;
    for i in 0..l {
        let v = vals[i];
        for r in (1..=l).rev() {
            e[r] = e[r] + e[r - 1] * v;
        }
    }
    let mut derivs = [[C::ZERO; 10]; 9];
    for skip in 0..l {
        let mut sub = [C::ZERO; 10];
        sub[0] = C::ONE;
        for j in 0..l {
            if j == skip { continue; }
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

fn elem_sym_rems(abs_vals: &[f64], rads: &[f64], l: usize) -> ([f64; 10], [f64; 10]) {
    let mut p_hi = [0.0f64; 10];
    let mut p_c = [0.0f64; 10];
    p_hi[0] = 1.0;
    p_c[0] = 1.0;
    for p in 0..l {
        let hi = abs_vals[p] + rads[p];
        let cc = abs_vals[p];
        for r in (1..=l).rev() {
            p_hi[r] += p_hi[r - 1] * hi;
            p_c[r] += p_c[r - 1] * cc;
        }
    }
    let mut lin = [0.0f64; 10];
    for skip in 0..l {
        let mut sub = [0.0f64; 10];
        sub[0] = 1.0;
        for j in 0..l {
            if j == skip { continue; }
            let cc = abs_vals[j];
            for r in (1..l).rev() {
                sub[r] += sub[r - 1] * cc;
            }
        }
        let rs = rads[skip];
        for r in 1..=l {
            lin[r] += rs * sub[r - 1];
        }
    }
    let mut tot = [0.0f64; 10];
    let mut quad = [0.0f64; 10];
    for r in 0..=l {
        tot[r] = (p_hi[r] - p_c[r]).max(0.0);
        quad[r] = (p_hi[r] - p_c[r] - lin[r]).max(0.0);
    }
    (tot, quad)
}

struct SlotTaylor {
    idx: usize,
    deg: usize,
    c_poly: [C; 10],
    d_poly: [[C; 10]; 9],
    rem_lip: f64,
    rem_const: f64,
    dz2: f64,
    r_inv_over_z2: f64,
    sh2_poly: [C; 10],
    n_c1: usize,
    cross1_w: [f64; 9],
    cross1_p: [[C; 10]; 9],
    n_br0: usize,
    br0_w: [f64; 9],
    br0_p: [[C; 10]; 9],
    n_br: usize,
    br_w: [f64; 9],
    br_p: [[f64; 10]; 9],
}

impl SlotTaylor {
    #[inline(always)]
    fn eval_rem_at(&self, u: C) -> f64 {
        let deg = self.deg;
        if self.idx == 0 {
            let mut rm = 0.0;
            for b in 0..self.n_br {
                rm += self.br_w[b] * horner_r(&self.br_p[b][..deg], u).norm();
            }
            rm
        } else {
            let d_self = horner_c(&self.d_poly[self.idx - 1][..deg], u).norm();
            let mut rm = self.rem_const
                + d_self * self.r_inv_over_z2
                + horner_c(&self.sh2_poly[..deg], u).norm() * self.dz2;
            for c_i in 0..self.n_c1 {
                rm += self.cross1_w[c_i] * horner_c(&self.cross1_p[c_i][..deg], u).norm();
            }
            for b_i in 0..self.n_br0 {
                rm += self.br0_w[b_i] * horner_c(&self.br0_p[b_i][..deg], u).norm();
            }
            rm
        }
    }
}

fn build_slot_taylor(
    tbl: &[Vec<f64>],
    centers: &[C],
    rads: &[f64],
    idx: usize,
    r_max: f64,
) -> Option<SlotTaylor> {
    let k_fixed = centers.len() - 1;
    let m = 9 - k_fixed;
    let deg = m + 1;
    let c0 = centers[idx];
    let d0 = rads[idx];
    let c0_abs = c0.norm();
    let rho0 = c0_abs - d0;
    if rho0 <= 1e-6 || (idx > 0 && d0 >= c0_abs * 0.45) {
        return None;
    }

    let mut others_idx = [0usize; 9];
    let mut others_c = [C::ZERO; 9];
    let mut others_abs = [0.0f64; 9];
    let mut others_d = [0.0f64; 9];
    let mut oi = 0usize;
    for j in 0..=k_fixed {
        if j == idx { continue; }
        others_idx[oi] = j;
        others_c[oi] = centers[j];
        others_abs[oi] = centers[j].norm();
        others_d[oi] = rads[j];
        oi += 1;
    }

    let (e_c, de_c) = elem_sym_and_derivs(&others_c, k_fixed);
    let (e_tot_rem, e_quad_rem) = elem_sym_rems(&others_abs, &others_d, k_fixed);

    let z0 = c0.inv();
    let z0_abs = z0.norm();
    let mut z0_p = [C::ONE; 11];
    let mut z0_abs_p = [1.0f64; 11];
    for p in 1..11 {
        z0_p[p] = z0_p[p - 1] * z0;
        z0_abs_p[p] = z0_abs_p[p - 1] * z0_abs;
    }
    let mut r_p = [1.0f64; 10];
    for j in 1..=m { r_p[j] = r_p[j - 1] * r_max; }

    let mut c_poly = [C::ZERO; 10];
    for j in 0..=m {
        let mut cj = C::ZERO;
        for r in 0..=k_fixed {
            cj = cj + (e_c[r] * z0_p[j + r]).scale(tbl[r][j] * r_p[j]);
        }
        c_poly[j] = cj;
    }

    let dz = if idx == 0 { 0.0 } else { d0 / (c0_abs * rho0) };
    let r_inv = if idx == 0 { 0.0 } else { (d0 * d0) / (c0_abs * c0_abs * rho0) };
    let neg_z2 = -(z0 * z0);
    let z_hi = 1.0 / rho0;
    let mut z_hi_p = [1.0f64; 11];
    for p in 1..11 { z_hi_p[p] = z_hi_p[p - 1] * z_hi; }

    let mut d_poly = [[C::ZERO; 10]; 9];
    for s in 0..k_fixed {
        if others_idx[s] == 0 { continue; }
        let var_p = others_idx[s] - 1;
        for j in 0..=m {
            let mut coeff = C::ZERO;
            for r in 1..=k_fixed {
                coeff = coeff + (de_c[s][r] * z0_p[j + r]).scale(tbl[r][j] * r_p[j]);
            }
            d_poly[var_p][j] = coeff;
        }
    }
    if idx > 0 {
        let var_p = idx - 1;
        for j in 0..=m {
            let mut coeff = C::ZERO;
            for r in 0..=k_fixed {
                if j + r >= 1 {
                    coeff = coeff + (e_c[r] * z0_p[j + r - 1] * neg_z2).scale(((j + r) as f64) * tbl[r][j] * r_p[j]);
                }
            }
            d_poly[var_p][j] = coeff;
        }
    }

    let mut rem_lip = 0.0f64;
    for j in 1..=m {
        let mut rem_j = 0.0;
        for r in 0..=k_fixed {
            let mut t_rem = e_quad_rem[r] * z_hi_p[j + r];
            if idx > 0 {
                let z_diff = (z_hi_p[j + r] - z0_abs_p[j + r]).max(0.0);
                let z_quad = (z_diff - ((j + r) as f64) * z0_abs_p[(j + r).saturating_sub(1)] * dz).max(0.0);
                t_rem += e_tot_rem[r] * z_diff + e_c[r].norm() * z_quad;
            }
            rem_j += tbl[r][j].abs() * r_p[j] * t_rem;
        }
        rem_lip += (j as f64) * rem_j;
    }

    let mut rem_const = 0.0f64;
    let mut sh2_poly = [C::ZERO; 10];
    let mut cross1_w = [0.0f64; 9];
    let mut cross1_p = [[C::ZERO; 10]; 9];
    let mut n_c1 = 0usize;
    let mut br0_w = [0.0f64; 9];
    let mut br0_p = [[C::ZERO; 10]; 9];
    let mut n_br0 = 0usize;
    let mut br_w = [0.0f64; 9];
    let mut br_p = [[0.0f64; 10]; 9];
    let mut n_br = 0usize;
    let dz2 = dz * dz;
    let r_inv_over_z2 = r_inv / z0.norm_sq();

    if idx == 0 {
        for r in 2..=k_fixed {
            if e_quad_rem[r] > 0.0 {
                br_w[n_br] = e_quad_rem[r];
                for j in 0..=m { br_p[n_br][j] = tbl[r][j] * r_p[j]; }
                n_br += 1;
            }
        }
    } else {
        for j in 0..=m {
            let mut c = C::ZERO;
            for r in 0..=k_fixed {
                if j + r >= 2 {
                    c = c + (e_c[r] * z0_p[j + r - 2]).scale(COMB11[j + r][2] * tbl[r][j] * r_p[j]);
                }
            }
            sh2_poly[j] = c;
        }
        let mut dzk = dz * dz * dz;
        for q in 3..10 {
            let mut sum_j = 0.0;
            for j in 0..=m {
                let mut c = C::ZERO;
                for r in 0..=k_fixed {
                    if j + r >= q {
                        c = c + (e_c[r] * z0_p[j + r - q]).scale(COMB11[j + r][q] * tbl[r][j] * r_p[j]);
                    }
                }
                sum_j += c.norm();
            }
            rem_const += sum_j * dzk;
            dzk *= dz;
        }
        for s in 0..k_fixed {
            if others_idx[s] == 0 { continue; }
            let dp = others_d[s];
            cross1_w[n_c1] = dp * dz;
            for j in 0..=m {
                let mut c = C::ZERO;
                for r in 1..=k_fixed {
                    c = c + (de_c[s][r] * z0_p[j + r - 1]).scale(((j + r) as f64) * tbl[r][j] * r_p[j]);
                }
                cross1_p[n_c1][j] = c;
            }
            n_c1 += 1;
            let mut dzq = dz * dz;
            for q in 2..10 {
                let mut sum_j = 0.0;
                for j in 0..=m {
                    let mut c = C::ZERO;
                    for r in 1..=k_fixed {
                        if j + r >= q {
                            c = c + (de_c[s][r] * z0_p[j + r - q]).scale(COMB11[j + r][q] * tbl[r][j] * r_p[j]);
                        }
                    }
                    sum_j += c.norm();
                }
                rem_const += sum_j * dp * dzq;
                dzq *= dz;
            }
        }
        for r in 2..=k_fixed {
            if e_quad_rem[r] > 0.0 {
                br0_w[n_br0] = e_quad_rem[r];
                for j in 0..=m { br0_p[n_br0][j] = z0_p[j + r].scale(tbl[r][j] * r_p[j]); }
                n_br0 += 1;
                let mut dzq = dz;
                for q in 1..10 {
                    let mut sum_j = 0.0;
                    for j in 0..=m {
                        if j + r >= q {
                            sum_j += COMB11[j + r][q] * z0_abs_p[j + r - q] * tbl[r][j].abs() * r_p[j];
                        }
                    }
                    rem_const += e_quad_rem[r] * sum_j * dzq;
                    dzq *= dz;
                }
            }
        }
    }

    Some(SlotTaylor {
        idx, deg, c_poly, d_poly, rem_lip,
        rem_const, dz2, r_inv_over_z2, sh2_poly,
        n_c1, cross1_w, cross1_p,
        n_br0, br0_w, br0_p,
        n_br, br_w, br_p,
    })
}

/// Independently verify a deserialized `OP_LEAF_GWS` certificate on `(boxes, r_max)`.
pub fn verify_gws_leaf(
    boxes: &[PolarBox],
    r_max: f64,
    n_code: u8,
    weights_q28: &[(i32, i32)],
) -> bool {
    let k_fixed = boxes.len();
    if k_fixed > 8 || weights_q28.len() != k_fixed + 1 || r_max <= 0.0 {
        return false;
    }
    let pts = match cached_circle_pts(n_code) {
        Some(p) => p,
        None => return false,
    };
    let tbl = gws_table(k_fixed);

    let mut centers = [C::ZERO; 10];
    let mut rads = [0.0f64; 10];
    centers[0] = C::ONE;
    rads[0] = 0.0;
    for (i, b) in boxes.iter().enumerate() {
        let ((re, im), rad) = b.center_and_radius_f64();
        centers[i + 1] = C::new(re, im);
        rads[i + 1] = rad;
    }
    let var_rads = &rads[1..=k_fixed];

    let mut q_sum = 0.0f64;
    for &(qr, qi) in weights_q28 {
        q_sum += C::new(qr as f64, qi as f64).norm();
    }
    if q_sum <= 1e-6 {
        return false;
    }
    let inv_qs = 1.0 / q_sum;

    let mut slots: Vec<SlotTaylor> = Vec::with_capacity(k_fixed + 1);
    let mut act_w: Vec<C> = Vec::with_capacity(k_fixed + 1);
    let mut act_abs: Vec<f64> = Vec::with_capacity(k_fixed + 1);
    for (idx, &(qr, qi)) in weights_q28.iter().enumerate() {
        if qr == 0 && qi == 0 {
            continue;
        }
        let sp = match build_slot_taylor(tbl, &centers[..=k_fixed], &rads[..=k_fixed], idx, r_max) {
            Some(v) => v,
            None => return false,
        };
        let qw = C::new(qr as f64 * inv_qs, qi as f64 * inv_qs);
        slots.push(sp);
        act_w.push(qw);
        act_abs.push(qw.norm());
    }
    if slots.is_empty() {
        return false;
    }

    let deg = slots[0].deg;
    let n_act = slots.len();
    let n_pts = pts.len();
    let h = std::f64::consts::PI / (n_pts as f64);

    let mut cs = [C::ZERO; 10];
    for a in 0..n_act {
        for j in 0..deg {
            cs[j] = cs[j] + slots[a].c_poly[j] * act_w[a];
        }
    }

    // 1. Exact BigInt Schur-Cohn zero-freeness check on the closed unit disk `|u| <= 1`
    let scale = 1e9;
    let mut c_re = [0i128; 10];
    let mut c_im = [0i128; 10];
    for j in 0..deg {
        c_re[j] = (cs[j].re * scale).round() as i128;
        c_im[j] = (cs[j].im * scale).round() as i128;
    }
    if !schur_cohn_exact(&c_re[..deg], &c_im[..deg]) {
        return false;
    }

    // 2. Combined-derivative arc Lipschitz + 2nd-order angular Taylor lower bound on `|u| = 1`
    let mut m2_ang = 0.0;
    for j in 1..deg {
        m2_ang += (j * j) as f64 * cs[j].norm();
    }
    let mut d_comb = [[C::ZERO; 10]; 9];
    let mut d_err_lip = 0.0f64;
    for p in 0..k_fixed {
        for a in 0..n_act {
            for j in 0..deg {
                d_comb[p][j] = d_comb[p][j] + slots[a].d_poly[p][j] * act_w[a];
            }
        }
        for j in 1..deg {
            d_err_lip += (j as f64) * d_comb[p][j].norm() * var_rads[p];
        }
    }
    let mut rem_lip_tot = 0.0f64;
    for a in 0..n_act {
        rem_lip_tot += act_abs[a] * slots[a].rem_lip;
    }
    let arc2 = 0.5 * m2_ang * h * h + (d_err_lip + rem_lip_tot) * h;

    for &u in pts {
        let v = horner_c(&cs[..deg], u);
        if v.norm() <= 1.00001 {
            return false;
        }
        let mut d_err = 0.0;
        for p in 0..k_fixed {
            d_err += horner_c(&d_comb[p][..deg], u).norm() * var_rads[p];
        }
        let mut rm = 0.0;
        for a in 0..n_act {
            rm += act_abs[a] * slots[a].eval_rem_at(u);
        }
        let mut pv = C::ZERO;
        for j in (1..deg).rev() {
            pv = pv * u + cs[j].scale(j as f64);
        }
        let upv = u * pv;
        let b_tan = C::new(-upv.im, upv.re);
        let b2 = b_tan.norm_sq();
        let seg_min = if b2 > 1e-24 {
            let dot = v.re * b_tan.re + v.im * b_tan.im;
            let t_star = (-dot / b2).clamp(-h, h);
            (v + b_tan.scale(t_star)).norm()
        } else {
            v.norm()
        };
        let err_tot = d_err + rm + arc2;
        let lb = seg_min - err_tot * (1.0 + 1e-10) - 1e-11;
        if lb <= 1.00001 {
            return false;
        }
    }
    true
}
