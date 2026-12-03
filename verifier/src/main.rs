//! Standalone read-only zero-trust certificate verifier for the Degree n = 11
//! Dual Smale Mean Value Conjecture (`DSM11V1\0`).
//!
//! Contains ZERO search logic, ZERO SDP solver dependencies, and ZERO heuristics.
//! Verifies individual `.bin` proof trees or a complete Ordering B certificate directory
//! (including exact domain coverage and SHA-256 Merkle root matching `manifest.json`).

mod geometry;
mod gws_check;
mod interval;
mod sos_check;
mod tree_check;

use geometry::{split_grid, PolarBox, S_I};
use rayon::prelude::*;
use serde::Deserialize;
use sha2::{Digest, Sha256};
use std::env;
use std::fs;
use std::path::Path;
use std::process;
use std::time::Instant;
use tree_check::{sha256_hex, verify_cert_bytes, STAGE_1B, STAGE_1D, STAGE_TASK2VAR};

#[derive(Deserialize)]
struct ManifestEntry {
    path: String,
    bytes: usize,
    sha256: String,
    leaves: usize,
}

#[derive(Deserialize)]
struct ProofManifest {
    format: String,
    ordering: String,
    scale_i: i64,
    r_1b_i: i64,
    r_1d_i: i64,
    nr1: usize,
    nt1: usize,
    nr2: usize,
    nt2: usize,
    num_tasks: usize,
    unclosed: usize,
    total_leaves: usize,
    merkle_root_sha256: String,
    files: Vec<ManifestEntry>,
}

fn verify_single_file(path: &Path) -> Result<(), String> {
    let t0 = Instant::now();
    let bytes = fs::read(path).map_err(|e| format!("Failed to read {}: {}", path.display(), e))?;
    let digest = sha256_hex(&bytes);
    let rep = verify_cert_bytes(&bytes)?;
    println!(
        "[VERIFIED] {} | stage={} tid={} k_init={} | leaves={} (gws={}, sos={}) | by_k={:?} | certs={} | s0_ext={} s0_prn={} empty={} | {} bytes | sha256={} | {:.3}s",
        path.display(),
        rep.stage,
        rep.task_id,
        rep.k_init,
        rep.leaf_gws + rep.leaf_sos,
        rep.leaf_gws,
        rep.leaf_sos,
        &rep.leaves_by_k[..=6],
        rep.num_sos_certs,
        rep.s0_extract,
        rep.s0_w1_prune,
        rep.empty_order,
        bytes.len(),
        digest,
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

fn verify_complete_dir(dir: &Path) -> Result<(), String> {
    let t0 = Instant::now();
    let mpath = dir.join("manifest.json");
    let mraw = fs::read_to_string(&mpath)
        .map_err(|e| format!("Failed to read {}: {}", mpath.display(), e))?;
    let manifest: ProofManifest = serde_json::from_str(&mraw)
        .map_err(|e| format!("Invalid manifest.json: {}", e))?;

    if manifest.format != "DSM11V1" || manifest.ordering != "OrderingB" {
        return Err(format!("Unsupported format/ordering: {}/{}", manifest.format, manifest.ordering));
    }
    if manifest.scale_i != S_I || manifest.unclosed != 0 {
        return Err(format!("Invalid scale_i={} or unclosed={}", manifest.scale_i, manifest.unclosed));
    }

    // Build exact expected Ordering B cover matching DualSmale11.dual_smale_11_of_orderingB_polarCover
    let r1b_i = manifest.r_1b_i;
    let r1d_i = manifest.r_1d_i;
    if r1b_i <= 0 || r1b_i > S_I || r1d_i <= 0 || r1d_i > S_I {
        return Err(format!("Invalid r_1b_i={} or r_1d_i={}", r1b_i, r1d_i));
    }
    let mut expected_tasks: Vec<(usize, PolarBox, PolarBox)> = Vec::new();
    for q1 in 0..2u8 {
        for b1 in split_grid(q1, r1b_i, S_I, manifest.nr1, manifest.nt1) {
            if b1.r_hi <= r1d_i {
                continue;
            }
            for q2 in 0..4u8 {
                for b2 in split_grid(q2, r1d_i, b1.r_hi, manifest.nr2, manifest.nt2) {
                    if b2.r_lo < b1.r_hi {
                        expected_tasks.push((expected_tasks.len(), b1, b2));
                    }
                }
            }
        }
    }
    if expected_tasks.len() != manifest.num_tasks {
        return Err(format!(
            "Task count mismatch: expected {} from grid, manifest has {}",
            expected_tasks.len(),
            manifest.num_tasks
        ));
    }
    if manifest.files.len() != 3 + expected_tasks.len() {
        return Err(format!(
            "Manifest file count {} != 3 + {}",
            manifest.files.len(),
            expected_tasks.len()
        ));
    }

    // Verify every single file in parallel: SHA-256 + header domain coverage + full proof tree
    let results: Result<Vec<(String, String, usize, usize, usize)>, String> = manifest
        .files
        .par_iter()
        .enumerate()
        .map(|(idx, entry)| {
            let fpath = dir.join(&entry.path);
            let bytes = fs::read(&fpath)
                .map_err(|e| format!("Failed to read {}: {}", fpath.display(), e))?;
            if bytes.len() != entry.bytes {
                return Err(format!("{}: byte size {} != manifest {}", entry.path, bytes.len(), entry.bytes));
            }
            let digest = sha256_hex(&bytes);
            if digest != entry.sha256 {
                return Err(format!("{}: SHA-256 mismatch", entry.path));
            }
            let rep = verify_cert_bytes(&bytes)
                .map_err(|e| format!("{}: {}", entry.path, e))?;

            // Exact domain-coverage check against Lean 4 master theorem
            match idx {
                0 => {
                    if entry.path != "stage1b.bin"
                        || rep.stage != STAGE_1B
                        || rep.k_init != 0
                        || rep.ord_from != 0
                        || !rep.req_out
                        || rep.req_w1_out
                        || rep.r_init_i != r1b_i
                    {
                        return Err("stage1b.bin header does not match Stage 1b domain".into());
                    }
                }
                1 | 2 => {
                    let q1 = (idx - 1) as u8;
                    let expected_box = PolarBox::full_quad(q1, r1b_i, S_I);
                    if entry.path != format!("stage1d_q{}.bin", q1)
                        || rep.stage != STAGE_1D
                        || rep.k_init != 1
                        || rep.ord_from != 0
                        || !rep.req_out
                        || rep.req_w1_out
                        || rep.r_init_i != r1d_i
                        || rep.init_boxes != vec![expected_box]
                    {
                        return Err(format!("stage1d_q{}.bin header does not match Stage 1d domain", q1));
                    }
                }
                _ => {
                    let (tid, b1, b2) = expected_tasks[idx - 3];
                    if entry.path != format!("tasks/tid_{:04}.bin", tid)
                        || rep.stage != STAGE_TASK2VAR
                        || rep.task_id as usize != tid
                        || rep.k_init != 2
                        || rep.ord_from != 0
                        || !rep.req_out
                        || rep.req_w1_out
                        || rep.r_init_i != b2.r_hi
                        || rep.init_boxes != vec![b1, b2]
                    {
                        return Err(format!("{} header does not match Ordering B grid cell {}", entry.path, tid));
                    }
                }
            }
            let leaves = rep.leaf_gws + rep.leaf_sos;
            if leaves != entry.leaves {
                return Err(format!("{}: leaf count {} != manifest {}", entry.path, leaves, entry.leaves));
            }
            Ok((entry.path.clone(), digest, leaves, rep.leaf_gws, rep.leaf_sos))
        })
        .collect();

    let verified = results?;

    // Recompute Merkle root over ordered (path, sha256)
    let mut mh = Sha256::new();
    mh.update(b"DualSmale11/ManifestMerkleV1\0");
    let mut tot_leaves = 0usize;
    let mut tot_gws = 0usize;
    let mut tot_sos = 0usize;
    for (path, digest, leaves, gws, sos) in &verified {
        mh.update(path.as_bytes());
        mh.update(b"\0");
        mh.update(digest.as_bytes());
        mh.update(b"\n");
        tot_leaves += *leaves;
        tot_gws += *gws;
        tot_sos += *sos;
    }
    let computed_root: String = mh.finalize().iter().map(|b| format!("{:02x}", b)).collect();
    if computed_root != manifest.merkle_root_sha256 {
        return Err(format!(
            "Merkle root mismatch: computed {} != manifest {}",
            computed_root, manifest.merkle_root_sha256
        ));
    }
    if tot_leaves != manifest.total_leaves {
        return Err(format!("Total leaves {} != manifest {}", tot_leaves, manifest.total_leaves));
    }

    println!("================================================================================");
    println!("DEGREE n = 11 DUAL SMALE PROOF — 100% INDEPENDENTLY VERIFIED (ZERO-TRUST)");
    println!("  Verified files     : {} (stage1b + 2*stage1d + {} tasks)", verified.len(), expected_tasks.len());
    println!("  Total leaves       : {} (GWS = {}, SOS = {})", tot_leaves, tot_gws, tot_sos);
    println!("  Unclosed           : 0");
    println!("  Merkle root SHA256 : {}", computed_root);
    println!("  Verification wall  : {:.2}s", t0.elapsed().as_secs_f64());
    println!("================================================================================");
    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() != 3 {
        eprintln!("Usage:");
        eprintln!("  {} file <certificate.bin>", args[0]);
        eprintln!("  {} dir  <certificates_dir>", args[0]);
        process::exit(2);
    }
    let res = match args[1].as_str() {
        "file" => verify_single_file(Path::new(&args[2])),
        "dir" => verify_complete_dir(Path::new(&args[2])),
        other => Err(format!("Unknown mode '{}' (expected 'file' or 'dir')", other)),
    };
    if let Err(e) = res {
        eprintln!("[VERIFICATION FAILED] {}", e);
        process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    #[test]
    fn test_stage1_certificates_if_present() {
        let out_certs = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../rust/out_certs");
        for name in ["stage1b.bin", "stage1d_q0.bin", "stage1d_q1.bin"] {
            let p = out_certs.join(name);
            if p.exists() {
                let bytes = fs::read(&p).expect("read stage1 cert");
                let rep = verify_cert_bytes(&bytes)
                    .unwrap_or_else(|e| panic!("{} failed sound verification: {}", name, e));
                assert!(rep.leaf_gws + rep.leaf_sos > 0);
            }
        }
    }
}
