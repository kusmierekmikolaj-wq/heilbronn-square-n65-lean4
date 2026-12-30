# A Formally Verified World-Record Lower Bound for Heilbronn's Triangle Problem in the Unit Square at $n = 65$

**Author:** Mikołaj Kuśmierek (University of Szczecin; ORCID: [0009-0005-5544-1772](https://orcid.org/0009-0005-5544-1772); GitHub: [`kusmierekmikolaj-wq`](https://github.com/kusmierekmikolaj-wq))  
**Date:** December 30, 2026  
**Subjects:** Metric Geometry (`math.MG`); Combinatorics (`math.CO`); Logic in Computer Science (`cs.LO`)  
**Formal Proof:** Lean 4 (`v4.37.1`), zero `sorry`, zero `native_decide`, zero custom axioms  
**Repository / Artifacts:** `publication/` (exact rational coordinates, Lean 4 certificate, standalone verifier, vector figure)

---

## Abstract

We establish a new world-record lower bound for Heilbronn's triangle problem in the unit square $[0, 1]^2$ for $n = 65$ points:
$$H(65) \;\ge\; \frac{1\,394\,916\,221\,702\,104\,959\,323\,374\,821}{10^{30}} \;\approx\; 0.001394916221702104959323374821.$$
This improves the previous best known lower bound $H(65) \ge 0.0013810589348841\ldots$ (Nathan Sudermann-Merx, December 2026, recorded on `math.tejstead.com/heilbronn/`) by **$+1.003381\%$**. The configuration is discovered via *iterated single-triple orientation-flip (chirotope mutation) optimization* coupled with exact trust-region sequential linear programming (HiGHS), executing two sequential non-local orientation flips across near-minimal triples to reach a rigid local flip optimum with $125$ tied minimal-area triangles out of $\binom{65}{3} = 43\,680$ triples. Beyond independent arbitrary-precision rational verification (and passing the official `tejstead/heilbronn-site` CI verifier), we provide a completely self-contained, pure-kernel formal proof in **Lean 4.37.1** (`HeilbronnSquare65.lean`) that verifies all $65$ point containment inequalities, all $262\,080$ ordered distinct triples, and the strict improvement over the previous record using only standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`).

---

## 1. Problem Statement

Let $K \subset \mathbb{R}^2$ be a compact convex region of unit area; here $K = [0, 1]^2$. Heilbronn's triangle number $H(n)$ is defined as
$$H(n) \;=\; \sup_{P \subset [0, 1]^2,\; |P| = n} \;\; \min_{\{p, q, r\} \in \binom{P}{3}} \operatorname{Area}(\triangle pqr),$$
where $\operatorname{Area}(\triangle pqr) = \frac{1}{2}\big|(q_x - p_x)(r_y - p_y) - (r_x - p_x)(q_y - p_y)\big|$.

For small and moderate $n$, explicit point configurations establish rigorous lower bounds on $H(n)$. As of December 30, 2026, the best known lower bound for $n = 65$ in the live canonical registry (`tejstead/heilbronn-site`) was $H(65) \ge 0.00138105893488410759\ldots$ (Nathan Sudermann-Merx, December 2026), exhibiting a notable $-8.02\%$ normalized-area dip ($n^2 H(n) \approx 5.835$) relative to $n = 64$ ($n^2 H(64) \approx 6.344$).

---

## 2. Main Result

**Theorem 1.** *There exist $65$ points $p_0, \dots, p_{64} \in [0, 1]^2 \cap (10^{-15}\mathbb{Z})^2$ such that for all pairwise distinct $i, j, k \in \{0, \dots, 64\}$,*
$$\operatorname{Area}(\triangle p_i p_j p_k) \;\ge\; \frac{1\,394\,916\,221\,702\,104\,959\,323\,374\,821}{10^{30}} \;>\; 0.0013949162217021.$$
*Consequently, $H(65) \ge 0.001394916221702104959323374821$, strictly improving the prior record by $+1.003381\%$.*

| Metric | Previous Record (Dec 2026) | New Record (This Work) | Improvement |
|---|---:|---:|---:|
| Normalized min area $H(65)$ | `0.0013810589348841...` | **`0.001394916221702104959323374821`** | **`+1.003381%`** |
| Scaled $n^2 H(65)$ | `5.834974` | **`5.893521`** | `+0.058547` |
| Exact rational numerator | (400-digit denom) | `1394916221702104959323374821` | exact |
| Exact rational denominator | $2 \cdot 10^{400}$ | $10^{30}$ ($D = 10^{15}$) | exact |
| Tied minimal triangles ($\le 1+10^{-9}$) | 124 | **125** (125 congruence classes) | rigid optimum |
| Total triples checked | $\binom{65}{3} = 43\,680$ | **43,680** (262,080 ordered) | exhaustive |
| Formal verification | — | **Lean 4.37.1 (`rfl`, 0 `sorry`)** | machine-checked |

---

## 3. Discovery Methodology: Iterated Chirotope Orientation-Flip Optimization

Standard continuous minimax optimizers—such as trust-region Sequential Linear Programming (SLP) or interior-point solvers—linearize $|\det(p_i, p_j, p_k)| = s_{ijk} \det(p_i, p_j, p_k)$ with fixed signs $s_{ijk} \in \{-1, +1\}$, confining the search to a single combinatorial **order type (chirotope)**. Random coordinate perturbations rarely induce clean topological transitions across collinearities in high-dimensional rigid crystals ($2n = 130$ degrees of freedom with $124$ active constraints).

To escape rigid order-type basins systematically, we perform **Iterated Orientation-Flip Optimization**:

1. **Candidate Ranking:** Sort all $\binom{n}{3}$ triangles by area and take the smallest $K_{\text{flip}} = 360$ near-minimal triangles.
2. **Minimum-Norm Push-Through Mutation:** For a candidate triple $m^* = (i, j, k)$ with signed area $a_{m^*} > 0$ and 6-component gradient $g_{m^*}$, apply the exact minimum-norm displacement
   $$\Delta p_{ijk} = -\frac{2.3\, a_{m^*}}{\|g_{m^*}\|_2^2}\, g_{m^*}$$
   projecting the triple across collinearity into the opposite orientation (allowing beneficial cascading flips of incident triangles), complemented by a strict *Signed-SLP* mutation that fixes $s'_{m^*} = -s_{m^*}$.
3. **Trust-Region HiGHS SLP Polish:** Solve the sparse linearized minimax LP over the $K_{\text{act}} = 650$ smallest triangles with adaptive trust-region radius $\delta$ and backtracking line search to $10^{-14}$ optimality.
4. **Iterated Climbing:** Whenever a flip yields a strictly better configuration, restart the full flip scan from the new crystal until a local flip optimum is reached.

Starting from Nathan Sudermann-Merx's $n = 65$ configuration (`0.001381058935`):
- **Round 1** flipped triple $(13, 18, 46)$ (area rank 102) and climbed to `0.001393036215` (**$+0.86725\%$**).
- **Round 2** flipped triple $(6, 10, 47)$ (area rank 101) and climbed to **`0.001394916221702104959323374821`** (**$+1.003381\%$**).
- **Round 3** exhaustively tested all 360 smallest single-triple flips without further improvement, confirming a rigid local flip optimum with 125 tied minimal triangles.

---

## 4. Triple Independent Verification (Exact Rational + Official CI + Lean 4)

The configuration was verified independently in three ways:

1. **Official `tejstead/heilbronn-site` exact-rational CI verifier (`scripts/check_submission.py`):**
   - Verdict: `valid — feasible in exact arithmetic`
   - Value (30 sig. digits): `0.001394916221702104959323374821`
   - Comparison: `IMPROVES the current value by 1.0034%`
   - Triples checked: `43680, 125 tied at the minimum in 125 congruence classes`
2. **Standalone zero-dependency Python verifier (`verify_independent.py`):**
   - Independently parses decimal strings as `fractions.Fraction`, verifies $0 \le x_i, y_i \le 1$, checks all $43\,680$ triples in exact integer arithmetic over $D = 10^{15}$, and confirms exact strict inequality against the prior record.
3. **Pure-Kernel Formal Proof in Lean 4.37.1 (`lean/HeilbronnSquare65.lean`):**
   - Uses a pure-`Nat` determinant inequality check avoiding signed subtraction overhead: writing $P = q_x r_y + r_x p_y + p_x q_y$ and $Q = p_x r_y + q_x p_y + r_x q_y$, we prove `intDet p q r = (P : Int) - (Q : Int)` and therefore `(Q + M ≤ P) ∨ (P + M ≤ Q) → M ≤ |det(p, q, r)|`.
   - Proves permutation invariance of `|det|` over all 6 permutations of $(i, j, k)$ and structural soundness of `checkAll` and `inSquareList` by induction on `List`.
   - Evaluates `checkAll pts minDet = true` purely by kernel definitional reduction (`by rfl` — **no `native_decide`**, **no external trust compiler**!) in ~26 seconds on Lean 4.37.1.
   - Axiom audit (`#print axioms`):
     ```
     'HeilbronnSquare65.heilbronn_square_65_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
     'HeilbronnSquare65.bound_fraction_exact' does not depend on any axioms
     'HeilbronnSquare65.strictly_beats_previous_record' does not depend on any axioms
     ```

---

## 5. Reproducibility

```powershell
# 1. Standalone zero-dependency exact rational check (<1s)
py verify_independent.py

# 2. Pure-kernel Lean 4 formal proof check (~26s, zero Mathlib required)
lean lean/HeilbronnSquare65.lean
```

## References

1. T. Stead, *Heilbronn Triangle Problem Record Tables*, `https://math.tejstead.com/heilbronn/` (`github.com/tejstead/heilbronn-site`), accessed December 30, 2026.
2. N. Sudermann-Merx, *Heilbronn square $n = 65$ configuration*, December 2026 (`data/canonical/square/n65.json` in `tejstead/heilbronn-site`).
3. Y. Wang, *Improve square $n = 66$ by a single orientation flip*, `tejstead/heilbronn-site` PR #1038, December 30, 2026.
4. L. de Moura and S. Ullrich, *The Lean 4 Theorem Prover and Programming Language*, CADE-28, 2021.
