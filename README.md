# Heilbronn Triangle Problem in the Unit Square ($n = 65$) — Formally Verified World Record (Lean 4)

**Author:** Mikołaj Kuśmierek (University of Szczecin; ORCID: [`0009-0005-5544-1772`](https://orcid.org/0009-0005-5544-1772))  
**Date:** December 30, 2026  
**Zenodo DOI:** [`10.5281/zenodo.25806811`](https://doi.org/10.5281/zenodo.25806811)  
**Official Record PR (Merged):** [`tejstead/heilbronn-site#1039`](https://github.com/tejstead/heilbronn-site/pull/1039)

New world-record lower bound for Heilbronn's triangle problem in the unit square $[0, 1]^2$ at $n = 65$:

$$H(65) \;\ge\; \frac{1\,394\,916\,221\,702\,104\,959\,323\,374\,821}{10^{30}} \;\approx\; 0.001394916221702104959323374821 \qquad (+1.003381\%)$$

improving the previous December 2026 record ($0.0013810589348841\ldots$, Nathan Sudermann-Merx, [`math.tejstead.com/heilbronn/`](https://math.tejstead.com/heilbronn/)) by **$+1.003381\%$**, discovered via iterated single-triple orientation-flip optimization + trust-region HiGHS sequential linear programming, and **formally proved in Lean 4.37.1** with zero `sorry` and zero `native_decide`.

<p align="center">
  <img src="square_n65_figure.svg" alt="Heilbronn square n=65 world record configuration" width="520"/>
</p>

## Independent & Formal Verification

1. **Pure-Kernel Formal Proof in Lean 4.37.1** ([`lean/HeilbronnSquare65.lean`](lean/HeilbronnSquare65.lean)):
   - Self-contained (zero Mathlib / external dependencies), compiles in ~26 s:
     ```bash
     lean lean/HeilbronnSquare65.lean
     ```
   - Zero `sorry`, zero `native_decide`. `#print axioms` output:
     ```text
     'HeilbronnSquare65.heilbronn_square_65_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
     'HeilbronnSquare65.bound_fraction_exact' does not depend on any axioms
     'HeilbronnSquare65.strictly_beats_previous_record' does not depend on any axioms
     ```
2. **Standalone Zero-Dependency Exact-Rational Python Verifier** ([`verify_independent.py`](verify_independent.py)):
   ```bash
   python3 verify_independent.py
   ```
3. **Official `tejstead/heilbronn-site` CI Verifier:** passes `scripts/check_submission.py` (`valid — feasible in exact arithmetic`, `IMPROVES the current value by 1.0034%`, `43680 triples checked, 125 tied at the minimum in 125 congruence classes`).

## Contents

- [`lean/HeilbronnSquare65.lean`](lean/HeilbronnSquare65.lean) — Self-contained Lean 4.37.1 formal proof
- [`data/square-n65/coordinates.txt`](data/square-n65/coordinates.txt) — Exact 15-decimal rational coordinates ($D = 10^{15}$)
- [`data/square-n65/meta.json`](data/square-n65/meta.json) — Provenance metadata
- [`verify_independent.py`](verify_independent.py) — Standalone stdlib-only exact rational verifier
- [`paper/Heilbronn_Square_n65_Lean4_Preprint.pdf`](paper/Heilbronn_Square_n65_Lean4_Preprint.pdf) — Preprint PDF (plus [`.md`](paper/PAPER_Heilbronn_Square_n65_Lean4.md) and [`.tex`](paper/PAPER_Heilbronn_Square_n65_Lean4.tex))
- [`square_n65_figure.svg`](square_n65_figure.svg) — Vector diagram of the 65 points and 125 tied minimal triangles
