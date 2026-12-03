# Minimal Standalone Read-Only Certificate Verifier (`DSM11V1`)

This crate is a tiny, self-contained, **read-only** verifier for the Degree $n = 11$ Dual Smale Mean Value Conjecture proof certificates (`DSM11V1\0` binary format).

It contains **zero** branch-and-bound search logic, **zero** SDP/optimization dependencies, and **zero** heuristics. Every structural and leaf verification step corresponds 1-to-1 to a machine-checked pure-kernel theorem in [`../lean/DualSmale11/ProofTree.lean`](../lean/DualSmale11/ProofTree.lean):

- **Stereographic `PolarBox` geometry** (`src/geometry.rs`) $\leftrightarrow$ `DualSmale11/PolarBox.lean`
- **Exact `BigInt` Schur–Cohn zero-freeness + combined-derivative arc check** (`src/gws_check.rs`) $\leftrightarrow$ `DualSmale11/SchurCohn.lean`, `DualSmale11/KVarGWS.lean`, `BoxNodeClosed.of_gws_combo`
- **Manifestly-PSD Schur–Cohn–Fujiwara + Exterior Laguerre Polar SOS + Weighted-$\beta$ Box Bound + Strict Hermitian Cholesky** (`src/sos_check.rs`) $\leftrightarrow$ `DualSmale11/SchurFujiwaraSOS.lean`, `BoxNodeClosed.of_polar_schur_sos`
- **Proof-tree opcodes (`OP_SPLIT_R/T`, `OP_EMPTY_ORDER`, `OP_STAGE0_W1_PRUNE`, `OP_STAGE0_EXTRACT`, `OP_RCUT_DROP`) + Ordering B gap-free cover + SHA-256 Merkle root** (`src/tree_check.rs`, `src/main.rs`) $\leftrightarrow$ `DualSmale11.dual_smale_11_of_orderingB_polarCover`

## Usage

```bash
cargo build --release

# Verify a single DSM11V1 certificate file
./target/release/dual-smale-n11-verifier file path/to/stage1b.bin

# Independently verify a complete Ordering B certificate directory + SHA-256 Merkle root
./target/release/dual-smale-n11-verifier dir path/to/certs_dir
```
