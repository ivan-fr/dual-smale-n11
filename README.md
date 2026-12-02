# Dual Smale Mean Value Conjecture — Degree 11 (Stage-0 Analytic Foundation)

Pure-kernel Lean 4.36.0 formalization of the **Zero-Box Explicit-Radius Stage-0 Local Ball Theorems** for the Dual Smale Mean Value Conjecture (Degree `n = 11` and Universal All-Degree `n ≥ 5`), proved via the **Exact Order-`n` Factorization Integral** and the **Weighted-`L^2` (`k = 1`) Quantitative Curvature Functional**.

## Key Results (Pure Kernel — Zero Boxes, Zero `sorry`, Strictly `[propext, Classical.choice, Quot.sound]`)

1. **Exact All-Degree (`n ≥ 2`) Factorization Integral** (`DualSmale11.exact_factorization_integral`):
   $$n\,Q_j(1 + d) = (1 + d_j)\,C_n(d) + \Delta_{n,j}(d),$$
   where $C_n(d) = \sum_{r=0}^{n-1}\frac{(-1)^r}{\binom{n-1}{r}} e_r(d)$ is independent of $j$, and the residual $\Delta_{n,j}(d) = O(\|d_j\|^2 \|d\|^{n-1})$ is given by an exact Beta-weighted integral along $[0, 1]$.

2. **Universal All-Degree (`n ≥ 5`) Centered Local Ball** (`DualSmale11.all_n_centered_local_ball`, `DualSmale11.all_n_stage0_centered_polynomial`):
   For **every** degree $n \ge 5$ and every normalized polynomial $P \in \mathbb{C}[X]$ whose inverse critical points satisfy $\|w_j - \bar{w}\| \le \frac{1}{4}\|\bar{w}\|$ ($\bar{w} \ne 0$), either $\exists \zeta$ with $P'(\zeta) = 0$ and $|P(\zeta)/\zeta| > 1/n$, or $P(z) = (1 - (1 - cz)^n)/(nc)$.

3. **Sharp Degree-11 Centered Local Ball** (`DualSmale11.degree11_centered_local_ball`, `DualSmale11.degree11_stage0_centered_polynomial`):
   Explicit centered relative radius **$\rho = 9/25 = 0.36$** with explicit curvature $\mu = 3/10$.

4. **Degree-11 Unit-Disk Stage-0 Local Ball at $\delta = 1/5 = 0.20$** (`DualSmale11.degree11_stage0_unit_disk_ball`, `DualSmale11.degree11_stage0_unit_disk_polynomial`):
   For **all** 10 inverse critical points simultaneously ($w_0 = 1$, $\|w_j\| \le 1$, $\|w_j - 1\| \le 1/5$), the Dual Smale conjecture holds strictly (unless all $w_j = 1$) with **zero boxes** — doubling the classical $\delta = 1/10$ radius ($2^8 = 256\times$ reduction in 8D singular corner volume) and eliminating the Stage-0 outer boundary altogether.

5. **Degree-11 Unrestricted Disk Local Ball at $\delta = 1/6$** (`DualSmale11.degree11_unrestricted_disk_ball`, `DualSmale11.degree11_stage0_unrestricted_polynomial`):
   Holds on $\|w_j - 1\| \le 1/6$ with no unit-disk or normalization hypothesis.
