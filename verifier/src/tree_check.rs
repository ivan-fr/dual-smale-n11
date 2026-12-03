//! Strictly read-only, 100% sound parser & recursive verifier for `DSM11V1\0` proof trees,
//! aligned 1-to-1 with `DualSmale11/ProofTree.lean`.

use crate::geometry::{PolarBox, S_I};
use crate::gws_check::verify_gws_leaf;
use crate::interval::{CIv, Iv};
use crate::sos_check::{reconstruct_s_mat, verify_sos_leaf, SosCert, SosGramBlock};
use sha2::{Digest, Sha256};

pub const DSM11_MAGIC: [u8; 8] = *b"DSM11V1\0";

pub const STAGE_1B: u8 = 0;
pub const STAGE_1D: u8 = 1;
pub const STAGE_TASK2VAR: u8 = 2;

const OP_SPLIT_R: u8 = 0x01;
const OP_SPLIT_T: u8 = 0x02;
const OP_EMPTY_ORDER: u8 = 0x03;
const OP_STAGE0_W1_PRUNE: u8 = 0x04;
const OP_STAGE0_EXTRACT: u8 = 0x05;
const OP_RCUT_DROP: u8 = 0x06;
const OP_LEAF_GWS: u8 = 0x10;
const OP_LEAF_SOS: u8 = 0x11;

pub fn sha256_hex(bytes: &[u8]) -> String {
    let d: [u8; 32] = Sha256::digest(bytes).into();
    let mut s = String::with_capacity(64);
    for &b in &d {
        use std::fmt::Write;
        let _ = write!(&mut s, "{:02x}", b);
    }
    s
}

#[derive(Default, Debug, Clone)]
pub struct VerifyReport {
    pub stage: u8,
    pub task_id: u32,
    pub k_init: usize,
    pub ord_from: usize,
    pub req_out: bool,
    pub req_w1_out: bool,
    pub r_init_i: i64,
    pub init_boxes: Vec<PolarBox>,
    pub num_sos_certs: usize,
    pub leaf_gws: usize,
    pub leaf_sos: usize,
    pub empty_order: usize,
    pub s0_w1_prune: usize,
    pub s0_extract: usize,
    pub rcut_drops: usize,
    pub splits: usize,
    pub leaves_by_k: [usize; 10],
}

struct ByteReader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> ByteReader<'a> {
    fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }
    fn read_u8(&mut self) -> Result<u8, String> {
        if self.pos >= self.buf.len() {
            return Err("Unexpected EOF reading u8".into());
        }
        let v = self.buf[self.pos];
        self.pos += 1;
        Ok(v)
    }
    fn read_u16(&mut self) -> Result<u16, String> {
        if self.pos + 2 > self.buf.len() {
            return Err("Unexpected EOF reading u16".into());
        }
        let v = u16::from_le_bytes(self.buf[self.pos..self.pos + 2].try_into().unwrap());
        self.pos += 2;
        Ok(v)
    }
    fn read_u32(&mut self) -> Result<u32, String> {
        if self.pos + 4 > self.buf.len() {
            return Err("Unexpected EOF reading u32".into());
        }
        let v = u32::from_le_bytes(self.buf[self.pos..self.pos + 4].try_into().unwrap());
        self.pos += 4;
        Ok(v)
    }
    fn read_i32(&mut self) -> Result<i32, String> {
        if self.pos + 4 > self.buf.len() {
            return Err("Unexpected EOF reading i32".into());
        }
        let v = i32::from_le_bytes(self.buf[self.pos..self.pos + 4].try_into().unwrap());
        self.pos += 4;
        Ok(v)
    }
    fn read_f64(&mut self) -> Result<f64, String> {
        if self.pos + 8 > self.buf.len() {
            return Err("Unexpected EOF reading f64".into());
        }
        let v = f64::from_le_bytes(self.buf[self.pos..self.pos + 8].try_into().unwrap());
        self.pos += 8;
        if !v.is_finite() {
            return Err("Non-finite f64 in certificate".into());
        }
        Ok(v)
    }
}

pub fn verify_cert_bytes(bytes: &[u8]) -> Result<VerifyReport, String> {
    if bytes.len() < 8 || bytes[0..8] != DSM11_MAGIC {
        return Err("Invalid DSM11V1 magic header".into());
    }
    let mut rd = ByteReader::new(&bytes[8..]);
    let stage = rd.read_u8()?;
    let task_id = rd.read_u32()?;
    let k_init = rd.read_u8()? as usize;
    let ord_from = rd.read_u8()? as usize;
    let req_out = rd.read_u8()? != 0;
    let req_w1_out = rd.read_u8()? != 0;
    let r_init_i = rd.read_i32()? as i64;
    if r_init_i < 0 || r_init_i > S_I || k_init > 9 {
        return Err("Invalid header r_init_i or k_init".into());
    }
    let mut init_boxes = Vec::with_capacity(k_init);
    for _ in 0..k_init {
        let b = PolarBox {
            q: rd.read_u8()?,
            r_lo: rd.read_i32()? as i64,
            r_hi: rd.read_i32()? as i64,
            t_lo: rd.read_i32()? as i64,
            t_hi: rd.read_i32()? as i64,
        };
        if !b.is_valid() {
            return Err(format!("Invalid init PolarBox {:?}", b));
        }
        init_boxes.push(b);
    }

    let num_certs = rd.read_u32()? as usize;
    let mut certs = Vec::with_capacity(num_certs);
    for cid in 0..num_certs {
        let m = rd.read_u8()? as usize;
        let k_slots = rd.read_u8()? as usize;
        if m == 0 || m > 9 || k_slots != 10 - m {
            return Err(format!("Cert {}: invalid m={} k_slots={}", cid, m, k_slots));
        }
        let mut lam = Vec::with_capacity(k_slots);
        let mut lam_sum = Iv::ZERO;
        for _ in 0..k_slots {
            let li = rd.read_f64()?;
            if li < 0.0 {
                return Err(format!("Cert {}: negative lam {}", cid, li));
            }
            let li_iv = Iv::point(li);
            lam.push(li_iv);
            lam_sum = lam_sum + li_iv;
        }
        if !lam_sum.is_finite() || lam_sum.lo <= 0.0 {
            return Err(format!("Cert {}: non-positive lam sum {:?}", cid, lam_sum));
        }
        let mut betas = Vec::with_capacity(k_slots);
        for _ in 0..k_slots {
            let mut bi = Vec::with_capacity(k_slots);
            let mut bsum = Iv::ZERO;
            for _ in 0..k_slots {
                let bp = rd.read_f64()?;
                if bp <= 0.0 {
                    return Err(format!("Cert {}: non-positive beta {}", cid, bp));
                }
                let bp_iv = Iv::point(bp);
                bi.push(bp_iv);
                bsum = bsum + bp_iv;
            }
            if !bsum.is_finite() || bsum.hi >= 1.0 {
                return Err(format!("Cert {}: beta row sum {:?} >= 1", cid, bsum));
            }
            betas.push(bi);
        }
        let n_blocks = rd.read_u8()? as usize;
        let mut blocks = Vec::with_capacity(n_blocks);
        for _ in 0..n_blocks {
            let kind = rd.read_u8()?;
            let d_order = rd.read_u8()?;
            let pole = CIv::point(rd.read_f64()?, rd.read_f64()?);
            let n_modes = rd.read_u8()? as usize;
            if (d_order as usize) >= m {
                return Err(format!(
                    "Cert {}: invalid d_order {} for m={}",
                    cid, d_order, m
                ));
            }
            let big_m = m - (d_order as usize);
            let mut modes = Vec::with_capacity(n_modes);
            for _ in 0..n_modes {
                let mut v = Vec::with_capacity(big_m);
                for _ in 0..big_m {
                    v.push(CIv::point(rd.read_f64()?, rd.read_f64()?));
                }
                modes.push(v);
            }
            blocks.push(SosGramBlock {
                kind,
                d_order,
                pole,
                modes,
            });
        }
        let s_mat = reconstruct_s_mat(m, &blocks)
            .ok_or_else(|| format!("Cert {}: failed SosGramBlock reconstruction", cid))?;
        certs.push(SosCert {
            m,
            lam,
            lam_sum,
            betas,
            s_mat,
        });
    }

    let mut rep = VerifyReport {
        stage,
        task_id,
        k_init,
        ord_from,
        req_out,
        req_w1_out,
        r_init_i,
        init_boxes: init_boxes.clone(),
        num_sos_certs: num_certs,
        ..Default::default()
    };

    verify_node(
        &mut rd,
        &certs,
        &init_boxes,
        r_init_i,
        ord_from,
        req_out,
        req_w1_out,
        &mut rep,
    )?;

    if rd.pos != rd.buf.len() {
        return Err(format!("Trailing {} unparsed bytes", rd.buf.len() - rd.pos));
    }
    Ok(rep)
}

fn verify_node(
    rd: &mut ByteReader<'_>,
    certs: &[SosCert],
    boxes_in: &[PolarBox],
    r_in_i: i64,
    ord_from: usize,
    req_out: bool,
    req_w1_out: bool,
    rep: &mut VerifyReport,
) -> Result<(), String> {
    let k = boxes_in.len();
    for b in boxes_in {
        if !b.is_valid() {
            return Err(format!("Invalid box {:?} at k={}", b, k));
        }
    }
    let op = rd.read_u8()?;

    // Rule 3 (`ProofTree.of_empty_order`): strict `rHi < rLo`
    if op == OP_EMPTY_ORDER {
        for i in ord_from..k {
            for j in (i + 1)..k {
                if boxes_in[i].r_hi < boxes_in[j].r_lo {
                    rep.empty_order += 1;
                    return Ok(());
                }
            }
        }
        return Err(format!("Invalid OP_EMPTY_ORDER at k={}", k));
    }

    // Rules 4 & 5 (`ProofTree.of_clip_rHi` + `ProofTree.of_tighten_R`)
    let mut boxes = boxes_in.to_vec();
    for i in ord_from..k {
        for j in (i + 1)..k {
            if boxes[i].r_hi < boxes[j].r_lo {
                return Err(format!("Unpruned empty order before op 0x{:02x}", op));
            }
            if boxes[j].r_hi > boxes[i].r_hi {
                boxes[j].r_hi = boxes[i].r_hi;
            }
        }
    }
    let mut r_cur_i = r_in_i;
    if ord_from < k {
        r_cur_i = r_cur_i.min(boxes[k - 1].r_hi);
    }

    match op {
        OP_SPLIT_R => {
            let idx = rd.read_u8()? as usize;
            if idx >= k || boxes[idx].r_lo >= boxes[idx].r_hi {
                return Err(format!("Invalid OP_SPLIT_R idx={}", idx));
            }
            rep.splits += 1;
            let (l, r) = boxes[idx].split_r();
            let mut bl = boxes.clone();
            bl[idx] = l;
            verify_node(rd, certs, &bl, r_cur_i, ord_from, req_out, req_w1_out, rep)?;
            let mut br = boxes;
            br[idx] = r;
            verify_node(rd, certs, &br, r_cur_i, ord_from, req_out, req_w1_out, rep)?;
            Ok(())
        }
        OP_SPLIT_T => {
            let idx = rd.read_u8()? as usize;
            if idx >= k || boxes[idx].t_lo >= boxes[idx].t_hi {
                return Err(format!("Invalid OP_SPLIT_T idx={}", idx));
            }
            rep.splits += 1;
            let (l, r) = boxes[idx].split_t();
            let mut bl = boxes.clone();
            bl[idx] = l;
            verify_node(rd, certs, &bl, r_cur_i, ord_from, req_out, req_w1_out, rep)?;
            let mut br = boxes;
            br[idx] = r;
            verify_node(rd, certs, &br, r_cur_i, ord_from, req_out, req_w1_out, rep)?;
            Ok(())
        }
        OP_STAGE0_W1_PRUNE => {
            if !req_w1_out || k == 0 {
                return Err("OP_STAGE0_W1_PRUNE without req_w1_out".into());
            }
            if !boxes[0].inside_stage0_ball() {
                return Err(format!(
                    "OP_STAGE0_W1_PRUNE failed: {:?}",
                    boxes[0].dist_to_one_bounds_iv()
                ));
            }
            rep.s0_w1_prune += 1;
            Ok(())
        }
        OP_STAGE0_EXTRACT => {
            if !req_out || k >= 9 {
                return Err("OP_STAGE0_EXTRACT without req_out or k>=9".into());
            }
            for (i, b) in boxes.iter().enumerate() {
                if !b.inside_stage0_ball() {
                    return Err(format!(
                        "OP_STAGE0_EXTRACT failed on slot {}: {:?}",
                        i,
                        b.dist_to_one_bounds_iv()
                    ));
                }
            }
            rep.s0_extract += 1;
            for q in 0..4u8 {
                let mut child = Vec::with_capacity(k + 1);
                child.push(PolarBox::full_quad(q, 0, r_cur_i));
                child.extend_from_slice(&boxes);
                verify_node(rd, certs, &child, r_cur_i, ord_from + 1, false, true, rep)?;
            }
            Ok(())
        }
        OP_RCUT_DROP => {
            let r_cut_i = rd.read_i32()? as i64;
            if r_cut_i < 0 || r_cut_i > r_cur_i || k >= 9 || (req_w1_out && k == 0) {
                return Err(format!(
                    "Invalid OP_RCUT_DROP r_cut_i={} r_cur_i={}",
                    r_cut_i, r_cur_i
                ));
            }
            rep.rcut_drops += 1;
            verify_node(
                rd, certs, &boxes, r_cut_i, ord_from, req_out, req_w1_out, rep,
            )?;
            for q in 0..4u8 {
                let mut child = boxes.clone();
                child.push(PolarBox::full_quad(q, r_cut_i, r_cur_i));
                verify_node(rd, certs, &child, r_cur_i, ord_from, req_out, req_w1_out, rep)?;
            }
            Ok(())
        }
        OP_LEAF_GWS => {
            if r_cur_i <= 0 {
                return Err("OP_LEAF_GWS requires r_cur_i > 0".into());
            }
            let n_code = rd.read_u8()?;
            let mut weights_q28 = Vec::with_capacity(k + 1);
            for _ in 0..=k {
                weights_q28.push((rd.read_i32()?, rd.read_i32()?));
            }
            if !verify_gws_leaf(&boxes, r_cur_i, n_code, &weights_q28) {
                return Err(format!("OP_LEAF_GWS failed at k={} r_i={}", k, r_cur_i));
            }
            rep.leaf_gws += 1;
            rep.leaves_by_k[k] += 1;
            Ok(())
        }
        OP_LEAF_SOS => {
            if r_cur_i <= 0 {
                return Err("OP_LEAF_SOS requires r_cur_i > 0".into());
            }
            let cid = rd.read_u16()? as usize;
            let cert = certs
                .get(cid)
                .ok_or_else(|| format!("Invalid SOS cert_id {}", cid))?;
            if cert.m != 9 - k {
                return Err(format!(
                    "SOS cert {} m={} != 9-k={}",
                    cid,
                    cert.m,
                    9 - k
                ));
            }
            if !verify_sos_leaf(cert, &boxes, r_cur_i) {
                return Err(format!(
                    "OP_LEAF_SOS failed for cert {} at k={} r_i={}",
                    cid, k, r_cur_i
                ));
            }
            rep.leaf_sos += 1;
            rep.leaves_by_k[k] += 1;
            Ok(())
        }
        _ => Err(format!("Unknown opcode 0x{:02x}", op)),
    }
}
