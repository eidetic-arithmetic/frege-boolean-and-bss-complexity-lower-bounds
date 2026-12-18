# Near-Optimal Quadratic De Morgan Frege Lower Bounds, Superlinear Boolean Bounds at Arbitrarily Slow Degree Growth, and Real/Complex Polynomial Hierarchy Separation and Collapse

A unified manuscript and standalone Lean 4.36.0 formalization establishing three families of complexity lower bounds and structural theorems across propositional proof complexity, unrestricted Boolean circuit complexity, and Blum–Shub–Smale (BSS) algebraic complexity. Pillar I is unconditional; Pillars II and III(ii) assume OpenAI's November 24, 2026 tensor-volume, ports-dichotomy, local-compression, and border-circuit lower bound theorems.

Jason Gray. Assisted by OpenAI Astra and Anthropic Claude.

[Read the paper (PDF)](papers/frege-boolean-and-bss-complexity-lower-bounds/Frege-Boolean-and-BSS-Complexity-Lower-Bounds.pdf) · [LaTeX source](papers/frege-boolean-and-bss-complexity-lower-bounds/Frege-Boolean-and-BSS-Complexity-Lower-Bounds.tex) · [Proof audit](papers/frege-boolean-and-bss-complexity-lower-bounds/PROOF-AUDIT.md)

## The results

- **Theorem 1.1 (Expander De Morgan Frege Lower Bounds and Tradeoffs — unconditional).** For Tseitin parity contradictions on $n$-vertex bounded-degree expanders, any De Morgan Frege refutation with $L$ lines of which $b$ syntactically distinct lines exceed size $S \in [n, n^2]$ satisfies $S(b+1)t(1+\log(n/t))^2 \ge c n^2$ whenever $t = \lceil\log(n+L)\rceil + b \le n$. Consequently, every line-size cap $S \in [n, n^2]$ forces $\log(n+L) = \Omega(n^2/(S(1+\log(S/n))^2))$, a linear cap $S \le C_0 n$ forces fully exponential length $\exp(\Omega_{C_0}(n))$, and uncapped proofs require total written size $\Omega(n^2 \log\log n / \log^3 n)$.
- **Theorem 1.2 (Tight Hamming-Graph Tradeoff and Stieltjes Moment Bounds — unconditional).** On fixed-dimensional Hamming graphs $[q]^D$ with $N = q^{D+1}$ and balanced expanded parity premises, direct coordinate routing removes all logarithmic losses, yielding the tight length–size tradeoff $\log L = \Theta(N^2/S + \log N)$ throughout $N \le S \le N^2$ and uncapped total written size $\Omega(N^2 \log\log N / \log N)$. Using positive Stieltjes derivative transport, dyadically path-admissible proofs satisfy $\sum_F s(F)^p \ge c_{B,\beta,p} N^{2p}$ for every $p \ge 1$, and arbitrary proof trees obey the same $p$-th moment bound under the recursively doubled padded cost $C(F) \le |F|_{\text{leaves}}(1 + 2\gamma)^{\max_\ell d(\ell)}$.
- **Theorem 1.3 (Superlinear Unrestricted Boolean Bounds at Slowly Growing Degree and Quartic Dichotomy — assuming OpenAI's Nov 24, 2026 tensor-volume and ports-dichotomy theorems).**
  1. An explicit polynomial-time family of homogeneous set-multilinear Boolean polynomials over $\mathbb{F}_2$ on $n$ bits of degree $O((\log\log n)^{1-\varepsilon})$ requires $\Omega(n(\log\log n)^\gamma)$ trivalent $\mathbb{F}_3$-volume and unrestricted binary Boolean gates at *every* sufficiently large $n$.
  2. For any polynomial-time degree schedule $d_0 \le d(n) \le \log n$, an explicit degree-$\le d(n)$ family requires $\Omega(n d(n)^c)$ trivalent $\mathbb{F}_3$-volume and unrestricted binary Boolean gates infinitely often.
  3. An exact **fixed-degree quartic dichotomy** holds: either one explicit homogeneous set-multilinear quartic family requires superlinear Boolean size infinitely often, or every divergent polynomial-time degree schedule $d(n) \le \log n$ achieves $\Omega(n d(n)^c)$ size at *all* sufficiently large lengths.
- **Theorem 1.4 (BSS Alternation Extraction, $\mathrm{PH}_{\mathbb{R}}/\mathrm{PH}_{\mathbb{C}}$ Separation, Universal Quartic Collapse, and Uniform Compilation).**
  1. *(Unconditional.)* Any real $k$-block first-order formula of size $s$ defining the graph of a degree-$D$ real polynomial $f$ (even with $f(x)$ merely isolated at one generic input) forces $\operatorname{border\text{-}size}(f) \le (s+D+2)^{C(k+1)}$.
  2. *(Assuming OpenAI's Nov 24, 2026 border-circuit lower bound.)* Every $k$-block real or complex formula of size $s$ recognizing the graph of $\mathrm{Perm}_N$ or $\mathrm{HC}_N$ obeys $(k+1)\log(s+N+2) \ge c \log^2 N / (\log\log N)^2$; thus polynomial size requires $\Omega(\log N / (\log\log N)^2)$ quantifier blocks and $\mathrm{Perm}, \mathrm{HC} \notin \mathrm{PH}_{\mathbb{R}} \cup \mathrm{PH}_{\mathbb{C}}$.
  3. *(Unconditional.)* Every real polynomial $f$ with $\operatorname{border\text{-}size}(f) \le b$ admits a single universal quartic test $y = f(x) \iff \forall z \in \mathbb{R}^t,\; \sum_i q_i(x,y,z)^2 > 0$ of size $\operatorname{poly}(b+m+D+2)$, collapsing nonuniform $\mathrm{PH}_{\mathbb{R}}$ to $\mathrm{coNP}_{\mathbb{R}}$ on polynomial graphs.
  4. *(Unconditional.)* Any real existential verifier $G(x,y)$ that accepts $f(x)$ on a positive-measure set and errs only on a measure-zero set compiles uniformly in polynomial time into a total universal quartic test without real advice.

## Formalization status

| Paper result | Status | Lean declarations |
| --- | --- | --- |
| §2.1–2.2 — Electrical-network Joule SOS duality, Dirichlet energy Cauchy–Schwarz bound, logarithmic interface inversion, layer-cake rank summation, and harmonic bound | Lean (unconditional) | `joule_sum_of_squares_duality`, `joule_power_polarization_identity`, `dirichlet_energy_cauchy_schwarz_lower_bound`, `frege_log_interface_inversion`, `sum_ge_of_rank_lower_bounds`, `harmonic_sum_ge_log` |
| Theorem 1.1(ii)–(iii) — Expander length–size tradeoff, linear-cap exponential length, and uncapped total size | Lean / Paper | `frege_length_size_tradeoff`, `frege_linear_cap_exponential_length`, `frege_uncapped_total_size` (over `ExpanderFregeInterface`) |
| §2.3 & Theorem 1.2(i)–(ii) — Hamming $2/N$ path-edge probability, walk drift, exact tradeoff lower bound, and uncapped total size | Lean / Paper | `hamming_path_edge_prob_eq_two_div_N`, `symmetric_walk_sq_norm_drift_eq_two` (unconditional); `hamming_exact_tradeoff`, `hamming_uncapped_total_size` (over `HammingFregeInterface`) |
| Lemma 2.2 & Theorem 1.2(iii) — Stieltjes mixed-child merger derivative (`HasDerivAt`), scale-change transport, padded-tree inflation, and moment corollaries | Lean (unconditional) / Paper | `stieltjes_mixed_child_merger_hasDerivAt`, `stieltjes_scale_change_bound`, `padded_cost_inflation_bound`, `moment_cap_tradeoff`, `quadratic_total_forces_large_line` |
| Lemmas 3.1 & 3.3 — Affine contraction, common linear seed pigeonhole/fiber cardinality, butterfly multiplicative-weights potential drop, and batch-compression contradiction | Lean / Paper | `affine_contraction_iter`, `common_linear_seed_pigeonhole_exists`, `common_linear_seed_surj_and_fiber_card`, `butterfly_mw_telescoping`, `butterfly_mw_average_load_bound`, `multiplicative_weights_potential_drop` (unconditional); `batch_descent_contradiction` (over `OpenAIBatchVolumeBound`) |
| Theorem 1.3(i)–(iii) — Slowly growing degree, all-large-length bound, and fixed-degree quartic dichotomy | Lean / Paper | `slow_degree_superlinear_bound`, `all_large_lengths_iterated_log_bound`, `fixed_degree_quartic_dichotomy` (interface reductions) |
| Theorem 3.4 — Question-rank concavity product lower bound | Lean (unconditional) / Paper | `question_rank_product_lower_bound` |
| Lemmas 4.3 & 4.4(b) — Vandermonde projection nonvanishing/separation and linear-in-blocks degree recurrence | Lean (unconditional) | `vandermonde_projection_nonvanishing`, `vandermonde_separates_finite_points`, `alternation_degree_recurrence` |
| Theorem 1.4(ii) — Alternation–size tradeoff and $\mathrm{Perm}, \mathrm{HC} \notin \mathrm{PH}_{\mathbb{R}} \cup \mathrm{PH}_{\mathbb{C}}$ | Lean / Paper | `alternation_size_tradeoff`, `poly_size_requires_growing_blocks`, `not_in_PH_R`, `not_in_PH_C` (over `BSSExtractionAndBorderModel`) |
| Theorem 1.4(iii)–(iv) — Universal quartic characterization, SOS gadget, $st=1$ division elimination, SOS system reduction, nonuniform collapse TFAE, contaminated-observation compiler, and integer isolation | Lean (unconditional) / Paper | `universal_inequality_characterizes_graph`, `strict_positivity_sum_of_squares_equiv`, `division_elimination_equiv`, `universal_quartic_division_free_equiv`, `quartic_sos_system_reduction`, `nonuniform_PH_R_collapse_tfae`, `contaminated_sample_stability_characterizes_graph`, `integer_output_isolation_from_quarter_bound` |

The formalization is built in Lean 4.36.0 with Mathlib v4.36.0. The [axiom audit](Lean/AXIOM-AUDIT.txt) covers 44 declarations (30 unconditionally proved lemmas covering the concrete Joule SOS/Dirichlet, Hamming $2/N$, Stieltjes `HasDerivAt`, common-seed, butterfly multiplicative-weights, Vandermonde projection, and $st=1$ universal-quartic engines, plus 10 quantitative reductions over typed interfaces and 4 high-level conditional interface reductions), all depending only on `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`, zero `native_decide`, and zero custom axioms. See [PROOF-AUDIT.md](papers/frege-boolean-and-bss-complexity-lower-bounds/PROOF-AUDIT.md) for the exact claim-by-claim fidelity breakdown.

## Reproduce

Install [elan](https://github.com/leanprover/elan). From the repository root, run:

```sh
bash scripts/verify.sh
```

This checks `SHA256SUMS`, fetches the Mathlib cache, builds the Lean library, runs `Audit.lean`, and compares the axiom output against `Lean/AXIOM-AUDIT.txt`. Set `VERIFY_LOG_DIR` to choose the log directory, or pass `--checks-only` to check the manifest without running Lean.

For the Lean build alone:

```sh
cd Lean
lake exe cache get
lake build
lake env lean Audit.lean
```

To build the manuscript:

```sh
cd papers/frege-boolean-and-bss-complexity-lower-bounds
pdflatex -interaction=nonstopmode -halt-on-error Frege-Boolean-and-BSS-Complexity-Lower-Bounds.tex
pdflatex -interaction=nonstopmode -halt-on-error Frege-Boolean-and-BSS-Complexity-Lower-Bounds.tex
pdflatex -interaction=nonstopmode -halt-on-error Frege-Boolean-and-BSS-Complexity-Lower-Bounds.tex
```

## License

The Lean formalization and code are distributed under the [MIT License](LICENSE). The manuscript (PDF and LaTeX source) is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Part of the Eidetic Arithmetic release program.
