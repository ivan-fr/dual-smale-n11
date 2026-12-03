//! Strictly read-only verifier for `OP_LEAF_SOS` (`0x11`) leaves,
//! matching Lean 4 `DualSmale11.BoxNodeClosed.of_polar_schur_sos` and
//! `DualSmale11.box_weighted_young_cauchy_lower_bound`.

use crate::geometry::{PolarBox, C};

const COMB: [[f64; 12]; 12] = {
    let mut c = [[0.0; 12]; 12];
    let mut i = 0;
    while i < 12 {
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

/// One manifestly PSD Gram block `W = sum_e v_e * v_e^*` for either:
/// - `kind == 0`: ordinary Gauss-Lucas derivative `d_order` (`0 <= d_order < m`), or
/// - `kind == 1`: iterated exterior Laguerre polar derivative `d_order` (`1 <= d_order < m`)
///   at exterior pole `|pole| >= 1`.
#[derive(Clone)]
pub struct SosGramBlock {
    pub kind: u8,
    pub d_order: u8,
    pub pole: C,
    pub modes: Vec<Vec<C>>,
}

/// Deserialized, reconstructed SOS certificate ready for read-only Cholesky verification.
#[derive(Clone)]
pub struct SosCert {
    pub m: usize,
    pub lam: Vec<f64>,
    pub betas: Vec<Vec<f64>>,
    pub s_mat: Vec<C>,
    pub s_frob: f64,
}

/// Reconstruct `(S_tot, s_frob_sum)` directly from raw manifestly-PSD `SosGramBlock`s
/// using ONLY pure un-normalized combinatorial operators `L_raw`.
pub fn reconstruct_s_mat(m: usize, blocks: &[SosGramBlock]) -> Option<(Vec<C>, f64)> {
    let mp1 = m + 1;
    let mut s_tot = vec![C::ZERO; mp1 * mp1];
    let mut s_frob_sum = 0.0f64;

    for blk in blocks {
        let d = blk.d_order as usize;
        if d >= m || blk.kind > 1 {
            return None;
        }
        if blk.kind == 1 {
            if d == 0 || !blk.pole.re.is_finite() || !blk.pole.im.is_finite() {
                return None;
            }
            if blk.pole.norm_sq() < 1.0 - 1e-12 {
                return None;
            }
        }
        let big_m = m - d;
        let m1 = big_m + 1;

        let mut w_mat = vec![C::ZERO; big_m * big_m];
        for v in &blk.modes {
            if v.len() != big_m {
                return None;
            }
            for &x in v {
                if !x.re.is_finite() || !x.im.is_finite() {
                    return None;
                }
            }
            for r in 0..big_m {
                for c in 0..big_m {
                    w_mat[r * big_m + c] = w_mat[r * big_m + c] + v[r] * v[c].conj();
                }
            }
        }

        let mut l_raw = vec![C::ZERO; m1 * mp1];
        if blk.kind == 0 {
            for r in 0..m1 {
                let val = (COMB[m - r][d] / COMB[m][d]) * COMB[m][r];
                l_raw[r * mp1 + r] = C::new(val, 0.0);
            }
        } else {
            let mut cur = vec![C::ZERO; mp1 * mp1];
            for r in 0..mp1 {
                cur[r * mp1 + r] = C::ONE;
            }
            for step in 1..=d {
                let deg = m - step + 1;
                let inv_deg = 1.0 / (deg as f64);
                let mut next = vec![C::ZERO; deg * mp1];
                for r in 0..deg {
                    let a_l = blk.pole.scale(((deg - r) as f64) * inv_deg);
                    let a_r = ((r + 1) as f64) * inv_deg;
                    for col in 0..mp1 {
                        next[r * mp1 + col] =
                            a_l * cur[r * mp1 + col] + cur[(r + 1) * mp1 + col].scale(a_r);
                    }
                }
                cur = next;
            }
            for r in 0..m1 {
                for col in 0..mp1 {
                    l_raw[r * mp1 + col] = cur[r * mp1 + col].scale(COMB[m][col]);
                }
            }
        }

        let mut a_mat = vec![C::ZERO; m1 * m1];
        for i in 0..big_m {
            for p in 0..=i {
                for q in 0..=i {
                    let wqp = w_mat[q * big_m + p];
                    if wqp.re == 0.0 && wqp.im == 0.0 {
                        continue;
                    }
                    let r1 = i - p;
                    let c1 = i - q;
                    a_mat[r1 * m1 + c1] = a_mat[r1 * m1 + c1] + wqp;
                    let r2 = big_m - i + q;
                    let c2 = big_m - i + p;
                    a_mat[r2 * m1 + c2] = a_mat[r2 * m1 + c2] - wqp;
                }
            }
        }

        let mut tmp = vec![C::ZERO; m1 * mp1];
        for r in 0..m1 {
            for k in 0..m1 {
                let ark = a_mat[r * m1 + k];
                if ark.re == 0.0 && ark.im == 0.0 {
                    continue;
                }
                for col in 0..mp1 {
                    tmp[r * mp1 + col] = tmp[r * mp1 + col] + ark * l_raw[k * mp1 + col];
                }
            }
        }
        let mut s_blk = vec![C::ZERO; mp1 * mp1];
        for a in 0..mp1 {
            for r in 0..m1 {
                let l_ra_c = l_raw[r * mp1 + a].conj();
                if l_ra_c.re == 0.0 && l_ra_c.im == 0.0 {
                    continue;
                }
                for b in 0..mp1 {
                    s_blk[a * mp1 + b] = s_blk[a * mp1 + b] + l_ra_c * tmp[r * mp1 + b];
                }
            }
        }
        let mut f2 = 0.0f64;
        for idx in 0..(mp1 * mp1) {
            f2 += s_blk[idx].norm_sq();
            s_tot[idx] = s_tot[idx] + s_blk[idx];
        }
        s_frob_sum += f2.sqrt();
    }

    for r in 0..mp1 {
        s_tot[r * mp1 + r].im = 0.0;
        for c in (r + 1)..mp1 {
            let avg = (s_tot[r * mp1 + c] + s_tot[c * mp1 + r].conj()).scale(0.5);
            s_tot[r * mp1 + c] = avg;
            s_tot[c * mp1 + r] = avg.conj();
        }
    }
    Some((s_tot, s_frob_sum))
}

struct SlotTaylorData {
    b0: Vec<C>,
    d_rows_scaled: Vec<Vec<C>>,
    rho_i2: f64,
}

fn compute_slot_taylor_data(boxes: &[PolarBox], r_max: f64, m: usize) -> Option<Vec<SlotTaylorData>> {
    let k_fixed = boxes.len();
    let k_slots = k_fixed + 1;
    let mp1 = m + 1;
    if k_slots + m != 10 {
        return None;
    }

    let mut centers = Vec::with_capacity(k_slots);
    let mut rads = Vec::with_capacity(k_slots);
    centers.push(C::ONE);
    rads.push(0.0);
    let mut has_rad = false;
    for b in boxes {
        let ((cr, ci), dr) = b.center_and_radius_f64();
        centers.push(C::new(cr, ci));
        rads.push(dr);
        if dr > 0.0 {
            has_rad = true;
        }
    }

    let mut out = Vec::with_capacity(k_slots);
    for i in 0..k_slots {
        let ci = centers[i];
        let di = rads[i];
        let ci_abs = ci.norm();
        let rho_i = ci_abs - di;
        if rho_i <= 1e-6 || (i > 0 && di >= ci_abs * 0.45) {
            if i == 0 {
                return None;
            }
            out.push(SlotTaylorData {
                b0: vec![C::ZERO; mp1],
                d_rows_scaled: vec![vec![C::ZERO; mp1]; k_fixed],
                rho_i2: 0.0,
            });
            continue;
        }
        let inv_ci = ci.inv();
        let inv_ci_abs = 1.0 / ci_abs;
        let inv_rho = 1.0 / rho_i;

        let others_idx: Vec<usize> = (0..k_slots).filter(|&j| j != i).collect();
        let l = others_idx.len();
        let mut e_c = vec![C::ZERO; l + 1];
        e_c[0] = C::ONE;
        let mut p_c = vec![0.0f64; l + 1];
        let mut p_hi = vec![0.0f64; l + 1];
        p_c[0] = 1.0;
        p_hi[0] = 1.0;
        for &j in &others_idx {
            let cj = centers[j];
            let ca = cj.norm();
            let ch = ca + rads[j];
            for s in (1..=l).rev() {
                e_c[s] = e_c[s] + e_c[s - 1] * cj;
                p_c[s] += p_c[s - 1] * ca;
                p_hi[s] += p_hi[s - 1] * ch;
            }
        }
        let mut de_c = Vec::with_capacity(l);
        let mut lin_e = vec![0.0f64; l + 1];
        for (pos, &skip_j) in others_idx.iter().enumerate() {
            let mut sub_c = vec![C::ZERO; l];
            let mut sub_abs = vec![0.0f64; l];
            sub_c[0] = C::ONE;
            sub_abs[0] = 1.0;
            for (pos2, &j) in others_idx.iter().enumerate() {
                if pos2 == pos { continue; }
                let cj = centers[j];
                let ca = cj.norm();
                for s in (1..l).rev() {
                    sub_c[s] = sub_c[s] + sub_c[s - 1] * cj;
                    sub_abs[s] += sub_abs[s - 1] * ca;
                }
            }
            let mut dvec = vec![C::ZERO; l + 1];
            for s in 1..=l {
                dvec[s] = sub_c[s - 1];
                lin_e[s] += rads[skip_j] * sub_abs[s - 1];
            }
            de_c.push(dvec);
        }
        let e_tot_rem: Vec<f64> = (0..=l).map(|s| (p_hi[s] - p_c[s]).max(0.0)).collect();
        let e_quad_rem: Vec<f64> = (0..=l).map(|s| (p_hi[s] - p_c[s] - lin_e[s]).max(0.0)).collect();

        let mut inv_ci_p = [C::ONE; 12];
        let mut inv_ca_p = [1.0f64; 12];
        let mut inv_rho_p = [1.0f64; 12];
        let mut rmax_p = [1.0f64; 12];
        for t in 1..12 {
            inv_ci_p[t] = inv_ci_p[t - 1] * inv_ci;
            inv_ca_p[t] = inv_ca_p[t - 1] * inv_ci_abs;
            inv_rho_p[t] = inv_rho_p[t - 1] * inv_rho;
            rmax_p[t] = rmax_p[t - 1] * r_max;
        }

        let mut b0 = vec![C::ZERO; mp1];
        let mut d_rows_scaled: Vec<Vec<C>> = vec![vec![C::ZERO; mp1]; k_fixed];
        let mut rho_i2 = 0.0f64;

        for r in 0..mp1 {
            let sgn_r = if r % 2 == 0 { 1.0 } else { -1.0 };
            let scale_r = rmax_p[r] * COMB[m][r];
            let mut rem2_r = 0.0f64;
            for s in 0..=l {
                let t = s + r;
                let sgn_t = if t % 2 == 0 { 1.0 } else { -1.0 };
                let coef = sgn_r * sgn_t * scale_r * 11.0 / ((t + 1) * (t + 2)) as f64;
                let coef_abs = coef.abs();
                b0[r] = b0[r] + (e_c[s] * inv_ci_p[t]).scale(coef);
                if has_rad {
                    if i > 0 && t > 0 {
                        d_rows_scaled[i - 1][r] = d_rows_scaled[i - 1][r]
                            - (e_c[s] * inv_ci_p[t + 1]).scale(coef * (t as f64));
                    }
                    for (pos, &slot_j) in others_idx.iter().enumerate() {
                        if slot_j == 0 { continue; }
                        d_rows_scaled[slot_j - 1][r] = d_rows_scaled[slot_j - 1][r]
                            + (de_c[pos][s] * inv_ci_p[t]).scale(coef);
                    }
                    let (dz_tot, dz_quad) = if di == 0.0 || t == 0 {
                        (0.0, 0.0)
                    } else {
                        let tot = (inv_rho_p[t] - inv_ca_p[t]).max(0.0);
                        let lin = (t as f64) * di * inv_ca_p[t + 1];
                        (tot, (tot - lin).max(0.0))
                    };
                    let term_rem2 = e_c[s].norm() * dz_quad
                        + e_quad_rem[s] * inv_ca_p[t]
                        + e_tot_rem[s] * dz_tot;
                    rem2_r += coef_abs * term_rem2;
                }
            }
            rho_i2 += rem2_r;
        }
        rho_i2 *= 1.0 + 1e-12;
        for p in 0..k_fixed {
            let dp = rads[p + 1];
            for v in &mut d_rows_scaled[p] {
                *v = v.scale(dp);
            }
        }
        out.push(SlotTaylorData { b0, d_rows_scaled, rho_i2 });
    }
    Some(out)
}

fn hermitian_cholesky_check(a: &[C], n: usize, min_pivot_floor: f64) -> bool {
    let mut l = vec![C::ZERO; n * n];
    for i in 0..n {
        for j in 0..=i {
            let mut sum = a[i * n + j];
            for k in 0..j {
                sum = sum - l[i * n + k] * l[j * n + k].conj();
            }
            if i == j {
                let diag = sum.re;
                if !diag.is_finite() || diag <= min_pivot_floor {
                    return false;
                }
                l[i * n + i] = C::new(diag.sqrt(), 0.0);
            } else {
                let ljj = l[j * n + j].re;
                l[i * n + j] = sum.scale(1.0 / ljj);
            }
        }
    }
    true
}

/// Strictly read-only zero-trust verification of `cert` on `(boxes, r_max)`.
pub fn verify_sos_leaf(cert: &SosCert, boxes: &[PolarBox], r_max: f64) -> bool {
    let m = cert.m;
    let mp1 = m + 1;
    let k_fixed = boxes.len();
    let k_slots = k_fixed + 1;
    if cert.lam.len() != k_slots || cert.betas.len() != k_slots || k_slots + m != 10 {
        return false;
    }
    let tdata = match compute_slot_taylor_data(boxes, r_max, m) {
        Some(v) => v,
        None => return false,
    };
    let has_rad = boxes.iter().any(|b| b.center_and_radius_f64().1 > 0.0);
    let nn = mp1 * mp1;
    let mut c_cert = [C::ZERO; 100];

    for i in 0..k_slots {
        let li = cert.lam[i];
        if li == 0.0 {
            continue;
        }
        let td = &tdata[i];
        if !has_rad {
            for a in 0..mp1 {
                let b0a = td.b0[a].conj().scale(li);
                for b in 0..mp1 {
                    c_cert[a * mp1 + b] = c_cert[a * mp1 + b] + b0a * td.b0[b];
                }
            }
        } else {
            let bi = &cert.betas[i];
            if bi.len() != k_slots {
                return false;
            }
            let b_sum: f64 = bi.iter().sum();
            if b_sum >= 1.0 - 1e-9 {
                return false;
            }
            let theta = 1.0 - b_sum;
            let keep = li * theta;
            for a in 0..mp1 {
                let b0a = td.b0[a].conj().scale(keep);
                for b in 0..mp1 {
                    c_cert[a * mp1 + b] = c_cert[a * mp1 + b] + b0a * td.b0[b];
                }
            }
            for p in 0..k_fixed {
                let bp = bi[p];
                if bp <= 0.0 {
                    return false;
                }
                let sc = li * (theta / bp) * (1.0 + 1e-11);
                let dr = &td.d_rows_scaled[p];
                for a in 0..mp1 {
                    let da = dr[a].conj().scale(sc);
                    for b in 0..mp1 {
                        c_cert[a * mp1 + b] = c_cert[a * mp1 + b] - da * dr[b];
                    }
                }
            }
            let b0 = bi[k_fixed];
            if b0 <= 0.0 {
                return false;
            }
            c_cert[0].re -= li * (theta / b0) * (1.0 + 1e-11) * td.rho_i2 * td.rho_i2;
        }
    }

    let mut norm_acc = 0.0f64;
    for idx in 0..nn {
        norm_acc += c_cert[idx].norm_sq();
    }
    let m_frob = norm_acc.sqrt();
    for idx in 0..nn {
        c_cert[idx] = c_cert[idx] - cert.s_mat[idx];
    }
    let eps_fp = 1e-11 * (m_frob + cert.s_frob + 1.0);
    for r in 0..mp1 {
        let diag = c_cert[r * mp1 + r].re - eps_fp - if r == 0 { 1.0 + 1e-8 } else { 0.0 };
        if diag <= 1e-10 {
            return false;
        }
        c_cert[r * mp1 + r] = C::new(diag, 0.0);
        for c in (r + 1)..mp1 {
            let avg = (c_cert[r * mp1 + c] + c_cert[c * mp1 + r].conj()).scale(0.5);
            c_cert[r * mp1 + c] = avg;
            c_cert[c * mp1 + r] = avg.conj();
        }
    }
    hermitian_cholesky_check(&c_cert[..nn], mp1, 1e-10)
}
