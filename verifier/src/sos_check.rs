//! Strictly read-only, 100% sound interval-arithmetic verifier for `OP_LEAF_SOS` (`0x11`)
//! leaves, matching Lean 4 `DualSmale11.BoxNodeClosed.of_polar_schur_sos` and
//! `DualSmale11.box_weighted_young_cauchy_lower_bound`.
//!
//! Uses:
//! - Strict exterior Laguerre pole verification `norm_sq_iv(pole).lo >= 1.0`,
//! - Outward-rounded `Iv`/`CIv` Gram matrix reconstruction `S_tot` and Taylor box bounds,
//! - Certified `lam_sum` subtraction (zero tolerance assumption on `sum(lam) == 1`),
//! - Sylvester / Rump outward-rounded interval Hermitian Cholesky (`d_i.lo > 0.0` for every pivot),
//! - ZERO ad-hoc floating-point cushions anywhere.

use crate::geometry::{PolarBox, S_I};
use crate::interval::{CIv, Iv};

const COMB_I64: [[i64; 12]; 12] = {
    let mut c = [[0i64; 12]; 12];
    let mut i = 0;
    while i < 12 {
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

/// One manifestly PSD Gram block `W = sum_e v_e * v_e^*` for either:
/// - `kind == 0`: ordinary Gauss-Lucas derivative `d_order` (`0 <= d_order < m`), or
/// - `kind == 1`: iterated exterior Laguerre polar derivative `d_order` (`1 <= d_order < m`)
///   at exterior pole `|pole| >= 1`.
#[derive(Clone)]
pub struct SosGramBlock {
    pub kind: u8,
    pub d_order: u8,
    pub pole: CIv,
    pub modes: Vec<Vec<CIv>>,
}

/// Deserialized, interval-reconstructed SOS certificate ready for sound interval Cholesky verification.
#[derive(Clone)]
pub struct SosCert {
    pub m: usize,
    pub lam: Vec<Iv>,
    pub lam_sum: Iv,
    pub betas: Vec<Vec<Iv>>,
    pub s_mat: Vec<CIv>,
}

/// Reconstruct the interval enclosure `S_tot` directly from raw manifestly-PSD `SosGramBlock`s
/// using ONLY pure un-normalized combinatorial operators `L_raw` in outward-rounded `CIv`/`Iv`.
pub fn reconstruct_s_mat(m: usize, blocks: &[SosGramBlock]) -> Option<Vec<CIv>> {
    let mp1 = m + 1;
    let mut s_tot = vec![CIv::ZERO; mp1 * mp1];

    for blk in blocks {
        let d = blk.d_order as usize;
        if d >= m || blk.kind > 1 {
            return None;
        }
        if blk.kind == 1 {
            if d == 0 || !blk.pole.is_finite() {
                return None;
            }
            // Strict certified exterior Laguerre pole check: `|pole|^2 >= 1` (ZERO cushion)
            let p_ns = blk.pole.norm_sq();
            if !p_ns.is_finite() || p_ns.lo < 1.0 {
                return None;
            }
        }
        let big_m = m - d;
        let m1 = big_m + 1;

        let mut w_mat = vec![CIv::ZERO; big_m * big_m];
        for v in &blk.modes {
            if v.len() != big_m {
                return None;
            }
            for &x in v {
                if !x.is_finite() {
                    return None;
                }
            }
            for r in 0..big_m {
                // Diagonal is real `|v[r]|^2`
                w_mat[r * big_m + r].re = w_mat[r * big_m + r].re + v[r].norm_sq();
                for c in (r + 1)..big_m {
                    let prod = v[r] * v[c].conj();
                    w_mat[r * big_m + c] = w_mat[r * big_m + c] + prod;
                    w_mat[c * big_m + r] = w_mat[c * big_m + r] + prod.conj();
                }
            }
        }

        let mut l_raw = vec![CIv::ZERO; m1 * mp1];
        if blk.kind == 0 {
            for r in 0..m1 {
                let val = Iv::from_ratio_i64(COMB_I64[m - r][d] * COMB_I64[m][r], COMB_I64[m][d]);
                l_raw[r * mp1 + r] = CIv::from_real(val);
            }
        } else {
            let mut cur = vec![CIv::ZERO; mp1 * mp1];
            for r in 0..mp1 {
                cur[r * mp1 + r] = CIv::ONE;
            }
            for step in 1..=d {
                let deg = m - step + 1;
                let mut next = vec![CIv::ZERO; deg * mp1];
                for r in 0..deg {
                    let a_l = blk
                        .pole
                        .scale(Iv::from_ratio_i64((deg - r) as i64, deg as i64));
                    let a_r = Iv::from_ratio_i64((r + 1) as i64, deg as i64);
                    for col in 0..mp1 {
                        next[r * mp1 + col] =
                            a_l * cur[r * mp1 + col] + cur[(r + 1) * mp1 + col].scale(a_r);
                    }
                }
                cur = next;
            }
            for r in 0..m1 {
                for col in 0..mp1 {
                    l_raw[r * mp1 + col] =
                        cur[r * mp1 + col].scale(Iv::from_i64(COMB_I64[m][col]));
                }
            }
        }

        let mut a_mat = vec![CIv::ZERO; m1 * m1];
        for i in 0..big_m {
            for p in 0..=i {
                for q in 0..=i {
                    let wqp = w_mat[q * big_m + p];
                    if wqp.is_zero() {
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

        let mut tmp = vec![CIv::ZERO; m1 * mp1];
        for r in 0..m1 {
            for k in 0..m1 {
                let ark = a_mat[r * m1 + k];
                if ark.is_zero() {
                    continue;
                }
                for col in 0..mp1 {
                    tmp[r * mp1 + col] = tmp[r * mp1 + col] + ark * l_raw[k * mp1 + col];
                }
            }
        }
        for a in 0..mp1 {
            for r in 0..m1 {
                let l_ra_c = l_raw[r * mp1 + a].conj();
                if l_ra_c.is_zero() {
                    continue;
                }
                for b in 0..mp1 {
                    s_tot[a * mp1 + b] = s_tot[a * mp1 + b] + l_ra_c * tmp[r * mp1 + b];
                }
            }
        }
    }

    // Exact mathematical S_tot is Hermitian (`S_rr in R`, `S_rc = conj(S_cr)`),
    // so `0.5 * (S_rc + conj(S_cr))` strictly encloses `S_rc` and `Re(S_rr)` encloses `S_rr`.
    for r in 0..mp1 {
        let diag_re = s_tot[r * mp1 + r].re;
        if !diag_re.is_finite() {
            return None;
        }
        s_tot[r * mp1 + r] = CIv::from_real(diag_re);
        for c in (r + 1)..mp1 {
            let avg = (s_tot[r * mp1 + c] + s_tot[c * mp1 + r].conj()).scale(Iv::HALF);
            if !avg.is_finite() {
                return None;
            }
            s_tot[r * mp1 + c] = avg;
            s_tot[c * mp1 + r] = avg.conj();
        }
    }
    Some(s_tot)
}

struct SlotTaylorData {
    b0: Vec<CIv>,
    d_rows_scaled: Vec<Vec<CIv>>,
    rho_i2: Iv,
}

fn compute_slot_taylor_data(
    boxes: &[PolarBox],
    r_cur_i: i64,
    m: usize,
    active_lam: &[Iv],
) -> Option<Vec<Option<SlotTaylorData>>> {
    let k_fixed = boxes.len();
    let k_slots = k_fixed + 1;
    let mp1 = m + 1;
    if k_slots + m != 10 || r_cur_i <= 0 || r_cur_i > S_I {
        return None;
    }
    let r_max = Iv::from_ratio_i64(r_cur_i, S_I);

    let mut centers = Vec::with_capacity(k_slots);
    let mut rads = Vec::with_capacity(k_slots);
    centers.push(CIv::ONE);
    rads.push(Iv::ZERO);
    let mut has_rad = false;
    for b in boxes {
        let (c, rad) = b.center_and_radius_iv();
        if !c.is_finite() || !rad.is_finite() {
            return None;
        }
        centers.push(c);
        // Use exact real upper bound `d_p = rad.hi >= B_p.radius` consistently everywhere
        rads.push(Iv::point(rad.hi));
        if b.r_lo != b.r_hi || b.t_lo != b.t_hi {
            has_rad = true;
        }
    }

    let mut rmax_p = [Iv::ONE; 12];
    for t in 1..12 {
        rmax_p[t] = rmax_p[t - 1] * r_max;
    }

    let mut out = Vec::with_capacity(k_slots);
    for i in 0..k_slots {
        if active_lam[i].is_zero() {
            out.push(None);
            continue;
        }
        let ci = centers[i];
        let di = rads[i];
        let ci_abs = ci.norm();
        let rho_i = ci_abs - di;
        if !ci_abs.is_finite() || ci_abs.lo <= 0.0 || !rho_i.is_finite() || rho_i.lo <= 0.0 {
            if i == 0 {
                return None;
            }
            // Sound conservative fallback: `0 <= lam[i] * ||11 Q_i||^2` while keeping `lam[i]` in `lam_sum`
            out.push(None);
            continue;
        }
        let inv_ci = ci.inv();
        let inv_ci_abs = Iv::ONE / ci_abs;
        let inv_rho = Iv::ONE / rho_i;
        if !inv_ci.is_finite() || !inv_ci_abs.is_finite() || !inv_rho.is_finite() {
            return None;
        }

        let others_idx: Vec<usize> = (0..k_slots).filter(|&j| j != i).collect();
        let l = others_idx.len();
        let mut e_c = vec![CIv::ZERO; l + 1];
        e_c[0] = CIv::ONE;
        let mut p_c = vec![Iv::ZERO; l + 1];
        let mut p_hi = vec![Iv::ZERO; l + 1];
        p_c[0] = Iv::ONE;
        p_hi[0] = Iv::ONE;
        for &j in &others_idx {
            let cj = centers[j];
            let ca = cj.norm();
            let ch = ca + rads[j];
            for s in (1..=l).rev() {
                e_c[s] = e_c[s] + e_c[s - 1] * cj;
                p_c[s] = p_c[s] + p_c[s - 1] * ca;
                p_hi[s] = p_hi[s] + p_hi[s - 1] * ch;
            }
        }
        let mut de_c = Vec::with_capacity(l);
        let mut lin_e = vec![Iv::ZERO; l + 1];
        for (pos, &skip_j) in others_idx.iter().enumerate() {
            let mut sub_c = vec![CIv::ZERO; l];
            let mut sub_abs = vec![Iv::ZERO; l];
            sub_c[0] = CIv::ONE;
            sub_abs[0] = Iv::ONE;
            for (pos2, &j) in others_idx.iter().enumerate() {
                if pos2 == pos {
                    continue;
                }
                let cj = centers[j];
                let ca = cj.norm();
                for s in (1..l).rev() {
                    sub_c[s] = sub_c[s] + sub_c[s - 1] * cj;
                    sub_abs[s] = sub_abs[s] + sub_abs[s - 1] * ca;
                }
            }
            let mut dvec = vec![CIv::ZERO; l + 1];
            for s in 1..=l {
                dvec[s] = sub_c[s - 1];
                lin_e[s] = lin_e[s] + rads[skip_j] * sub_abs[s - 1];
            }
            de_c.push(dvec);
        }
        let e_tot_rem: Vec<Iv> = (0..=l).map(|s| (p_hi[s] - p_c[s]).max_zero()).collect();
        let e_quad_rem: Vec<Iv> = (0..=l)
            .map(|s| ((p_hi[s] - p_c[s]) - lin_e[s]).max_zero())
            .collect();

        let mut inv_ci_p = [CIv::ONE; 12];
        let mut inv_ca_p = [Iv::ONE; 12];
        let mut inv_rho_p = [Iv::ONE; 12];
        for t in 1..12 {
            inv_ci_p[t] = inv_ci_p[t - 1] * inv_ci;
            inv_ca_p[t] = inv_ca_p[t - 1] * inv_ci_abs;
            inv_rho_p[t] = inv_rho_p[t - 1] * inv_rho;
        }

        let mut b0 = vec![CIv::ZERO; mp1];
        let mut d_rows_scaled: Vec<Vec<CIv>> = vec![vec![CIv::ZERO; mp1]; k_fixed];
        let mut rho_i2 = Iv::ZERO;

        for r in 0..mp1 {
            let sgn_r = if r % 2 == 0 { 1i64 } else { -1i64 };
            let mut rem2_r = Iv::ZERO;
            for s in 0..=l {
                let t = s + r;
                let sgn_t = if t % 2 == 0 { 1i64 } else { -1i64 };
                let num = sgn_r * sgn_t * 11 * COMB_I64[m][r];
                let den = ((t + 1) * (t + 2)) as i64;
                let coef = Iv::from_ratio_i64(num, den) * rmax_p[r];
                let coef_abs = coef.abs();
                b0[r] = b0[r] + (e_c[s] * inv_ci_p[t]).scale(coef);
                if has_rad {
                    if i > 0 && t > 0 {
                        d_rows_scaled[i - 1][r] = d_rows_scaled[i - 1][r]
                            - (e_c[s] * inv_ci_p[t + 1]).scale(coef * Iv::from_i64(t as i64));
                    }
                    for (pos, &slot_j) in others_idx.iter().enumerate() {
                        if slot_j == 0 {
                            continue;
                        }
                        d_rows_scaled[slot_j - 1][r] = d_rows_scaled[slot_j - 1][r]
                            + (de_c[pos][s] * inv_ci_p[t]).scale(coef);
                    }
                    let (dz_tot, dz_quad) = if di.is_zero() || t == 0 {
                        (Iv::ZERO, Iv::ZERO)
                    } else {
                        let tot_raw = inv_rho_p[t] - inv_ca_p[t];
                        let lin = Iv::from_i64(t as i64) * di * inv_ca_p[t + 1];
                        (tot_raw.max_zero(), (tot_raw - lin).max_zero())
                    };
                    let term_rem2 = e_c[s].norm() * dz_quad
                        + e_quad_rem[s] * inv_ca_p[t]
                        + e_tot_rem[s] * dz_tot;
                    rem2_r = rem2_r + coef_abs * term_rem2;
                }
            }
            rho_i2 = rho_i2 + rem2_r;
        }
        if !rho_i2.is_finite() {
            return None;
        }
        for p in 0..k_fixed {
            let dp = rads[p + 1];
            for v in &mut d_rows_scaled[p] {
                *v = v.scale(dp);
            }
        }
        out.push(Some(SlotTaylorData {
            b0,
            d_rows_scaled,
            rho_i2,
        }));
    }
    Some(out)
}

/// Sylvester / Rump outward-rounded interval Hermitian Cholesky (`H = L * L^*`).
///
/// Only reads the lower triangle (`i >= j`) and real diagonal (`a[i*n + i].re`).
/// If every diagonal pivot satisfies `d_i.is_finite() && d_i.lo > 0.0`, then EVERY
/// exact Hermitian matrix contained in the interval matrix `a` is strictly positive
/// definite (`H > 0`) with 100% mathematical certainty (ZERO ad-hoc cushions).
fn interval_hermitian_cholesky(a: &[CIv], n: usize) -> bool {
    if n == 0 || n > 10 || a.len() < n * n {
        return false;
    }
    let mut l = [CIv::ZERO; 100];
    for i in 0..n {
        for j in 0..i {
            let mut sum = a[i * n + j];
            for k in 0..j {
                sum = sum - l[i * n + k] * l[j * n + k].conj();
            }
            let ljj = l[j * n + j].re;
            let lij = CIv::new(sum.re / ljj, sum.im / ljj);
            if !lij.is_finite() {
                return false;
            }
            l[i * n + j] = lij;
        }
        let mut diag = a[i * n + i].re;
        for k in 0..i {
            diag = diag - l[i * n + k].norm_sq();
        }
        if !diag.is_finite() || diag.lo <= 0.0 {
            return false;
        }
        let lii = match diag.sqrt_strict() {
            Some(s) if s.lo > 0.0 => s,
            _ => return false,
        };
        l[i * n + i] = CIv::from_real(lii);
    }
    true
}

/// Strictly read-only, 100% sound interval-arithmetic verification of `cert` on `(boxes, r_cur_i)`.
pub fn verify_sos_leaf(cert: &SosCert, boxes: &[PolarBox], r_cur_i: i64) -> bool {
    let m = cert.m;
    let mp1 = m + 1;
    let k_fixed = boxes.len();
    let k_slots = k_fixed + 1;
    if cert.lam.len() != k_slots
        || cert.betas.len() != k_slots
        || k_slots + m != 10
        || !cert.lam_sum.is_finite()
        || cert.lam_sum.lo <= 0.0
    {
        return false;
    }
    let tdata = match compute_slot_taylor_data(boxes, r_cur_i, m, &cert.lam) {
        Some(v) => v,
        None => return false,
    };
    let has_rad = boxes
        .iter()
        .any(|b| b.r_lo != b.r_hi || b.t_lo != b.t_hi);
    let nn = mp1 * mp1;
    let mut h_mat = [CIv::ZERO; 100];

    for i in 0..k_slots {
        let li = cert.lam[i];
        if li.is_zero() {
            continue;
        }
        if !li.is_finite() || li.lo < 0.0 {
            return false;
        }
        let td = match &tdata[i] {
            Some(v) => v,
            None => continue, // Sound conservative 0 <= lam[i] * ||11 Q_i||^2
        };
        if !has_rad {
            for a in 0..mp1 {
                h_mat[a * mp1 + a].re = h_mat[a * mp1 + a].re + td.b0[a].norm_sq() * li;
                let b0a = td.b0[a].conj().scale(li);
                for b in 0..a {
                    h_mat[a * mp1 + b] = h_mat[a * mp1 + b] + b0a * td.b0[b];
                }
            }
        } else {
            let bi = &cert.betas[i];
            if bi.len() != k_slots {
                return false;
            }
            let mut b_sum = Iv::ZERO;
            for &bp in bi {
                if !bp.is_finite() || bp.lo <= 0.0 {
                    return false;
                }
                b_sum = b_sum + bp;
            }
            let theta = Iv::ONE - b_sum;
            if !theta.is_finite() || theta.lo <= 0.0 {
                return false;
            }
            let keep = li * theta;
            for a in 0..mp1 {
                h_mat[a * mp1 + a].re = h_mat[a * mp1 + a].re + td.b0[a].norm_sq() * keep;
                let b0a = td.b0[a].conj().scale(keep);
                for b in 0..a {
                    h_mat[a * mp1 + b] = h_mat[a * mp1 + b] + b0a * td.b0[b];
                }
            }
            for p in 0..k_fixed {
                let sc = li * (theta / bi[p]);
                let dr = &td.d_rows_scaled[p];
                for a in 0..mp1 {
                    h_mat[a * mp1 + a].re = h_mat[a * mp1 + a].re - dr[a].norm_sq() * sc;
                    let da = dr[a].conj().scale(sc);
                    for b in 0..a {
                        h_mat[a * mp1 + b] = h_mat[a * mp1 + b] - da * dr[b];
                    }
                }
            }
            let b_last = bi[k_fixed];
            let pen0 = li * (theta / b_last) * td.rho_i2.sqr();
            h_mat[0].re = h_mat[0].re - pen0;
        }
    }

    // Subtract `S_tot` and `lam_sum * E_{00}` on the lower triangle + real diagonal.
    // Proving `H = M_box - S_tot - (sum_i lam_i) E_{00} > 0` implies for `a_0 = 1`:
    //   `sum_i lam_i ||11 Q_i||^2 >= M_box(a) > S_tot(a) + sum_i lam_i >= sum_i lam_i`
    // hence `max_i ||11 Q_i|| > 1` with ZERO assumption that `sum_i lam_i == 1`!
    for a in 0..mp1 {
        h_mat[a * mp1 + a].re = h_mat[a * mp1 + a].re - cert.s_mat[a * mp1 + a].re;
        for b in 0..a {
            h_mat[a * mp1 + b] = h_mat[a * mp1 + b] - cert.s_mat[a * mp1 + b];
        }
    }
    h_mat[0].re = h_mat[0].re - cert.lam_sum;

    interval_hermitian_cholesky(&h_mat[..nn], mp1)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_interval_hermitian_cholesky() {
        // 2x2 Hermitian positive definite: [[2, 1+i], [1-i, 3]] -> det = 6 - 2 = 4 > 0
        let pd = [
            CIv::from_real(Iv::TWO),
            CIv::point(1.0, 1.0),
            CIv::point(1.0, -1.0),
            CIv::from_real(Iv::from_i64(3)),
        ];
        assert!(interval_hermitian_cholesky(&pd, 2));

        // 2x2 Hermitian indefinite: [[2, 2+i], [2-i, 2]] -> det = 4 - 5 = -1 < 0
        let indef = [
            CIv::from_real(Iv::TWO),
            CIv::point(2.0, 1.0),
            CIv::point(2.0, -1.0),
            CIv::from_real(Iv::TWO),
        ];
        assert!(!interval_hermitian_cholesky(&indef, 2));

        // Singular matrix [[1, 1], [1, 1]] must fail strict PD check
        let sing = [CIv::ONE, CIv::ONE, CIv::ONE, CIv::ONE];
        assert!(!interval_hermitian_cholesky(&sing, 2));
    }
}
