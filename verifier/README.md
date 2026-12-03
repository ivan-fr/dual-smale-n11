# Minimal Standalone Read-Only Sound Certificate Verifier (`DSM11V1`)

This crate is a tiny, self-contained, **read-only**, **100% mathematically sound** verifier for the Degree $n = 11$ Dual Smale Mean Value Conjecture proof certificates (`DSM11V1\0` binary format).

It contains **zero** branch-and-bound search logic, **zero** SDP/optimization dependencies, **zero** heuristics, **zero** uncertified `libm` trigonometry, and **zero** ad-hoc floating-point cushions. Every structural and leaf verification step corresponds 1-to-1 to a machine-checked pure-kernel theorem in [`../lean/DualSmale11/ProofTree.lean`](../lean/DualSmale11/ProofTree.lean):

- **IEEE-754 outward-rounded real & complex interval arithmetic** (`src/interval.rs`): self-contained `Iv`/`CIv` using `f64::next_down`/`f64::next_up` (exact outward enclosure for all finite IEEE-754 `+`, `-`, `*`, `/`, `sqrt`, including subnormals and signed zeros, propagating overflow/NaN to `[-inf, +inf]`), plus certified degree-16/17 Taylor `cos`/`sin` with exact Lagrange remainder bounds and exact integer octant reduction for unit-circle points.
- **Stereographic `PolarBox` interval geometry + Rouché-certified exact `BigInt` Schur–Cohn** (`src/geometry.rs`) $\leftrightarrow$ `DualSmale11/PolarBox.lean`, `DualSmale11/SchurCohn.lean`: proves zero-freeness of an exact dyadic approximation $\tilde f$ via arbitrary-precision integer Schur–Cohn and transfers zero-freeness to the exact box-center polynomial $f_{u_c}$ via Rouché's theorem using the certified interval coefficient error $\Delta_{\mathrm{sc}} = \sum |c_j - \tilde c_j| < 1 < \min_{|\zeta|=1} |f_{u_c}(\zeta)|$.
- **Sound interval GWS combined-derivative arc check** (`src/gws_check.rs`) $\leftrightarrow$ `DualSmale11/KVarGWS.lean`, `BoxNodeClosed.of_gws_combo`: exact rational combinatorial tables in `Iv`, certified unit-circle enclosures, outward-rounded Taylor/Lipschitz arc bounds, and strict `lb.lo > 1.0`.
- **Sound interval Schur–Cohn–Fujiwara + Exterior Laguerre Polar SOS + Interval Hermitian Cholesky** (`src/sos_check.rs`) $\leftrightarrow$ `DualSmale11/SchurFujiwaraSOS.lean`, `BoxNodeClosed.of_polar_schur_sos`: strict exterior pole check `|pole|^2 >= 1` (`norm_sq.lo >= 1.0`), outward-rounded `CIv` Gram reconstruction and weighted-$\beta$ Young–Cauchy box bounds, certified `lam_sum` subtraction (zero tolerance assumption on $\sum \lambda_i = 1$), and Sylvester/Rump outward-rounded interval Hermitian Cholesky (`d_i.lo > 0.0` for every pivot).
- **Proof-tree opcodes (`OP_SPLIT_R/T`, `OP_EMPTY_ORDER`, `OP_STAGE0_W1_PRUNE`, `OP_STAGE0_EXTRACT`, `OP_RCUT_DROP`) + Ordering B gap-free cover + SHA-256 Merkle root** (`src/tree_check.rs`, `src/main.rs`) $\leftrightarrow$ `DualSmale11.dual_smale_11_of_orderingB_polarCover`.

## Usage

```bash
cargo test --release
cargo build --release

# Verify a single DSM11V1 certificate file
./target/release/dual-smale-n11-verifier file path/to/stage1b.bin

# Independently verify a complete Ordering B certificate directory + SHA-256 Merkle root
./target/release/dual-smale-n11-verifier dir path/to/certs_dir
```
