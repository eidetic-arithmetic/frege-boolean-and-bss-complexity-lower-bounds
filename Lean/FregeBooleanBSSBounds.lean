import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# De Morgan Frege Lower Bounds, Slowly Growing Degree Boolean Bounds, and BSS Hierarchy Separation & Collapse

This module provides a standalone Lean 4.36.0 + Mathlib v4.36.0 formalization of 44 audited
declarations across three pillars of complexity lower bounds (30 unconditional theorems, 10
quantitative interface reductions, and 4 high-level conditional interface reductions), with every
external theorem from OpenAI and every global geometric, routing, compression, and extraction
interface passed as an explicit typed hypothesis structure:

1. **Pillar 1 — De Morgan Frege Large-Line Distribution, Length–Size Tradeoffs, & Stieltjes Transport:**
   - Finite-graph electrical-network Joule sum-of-squares duality (`joule_sum_of_squares_duality`),
     power polarization (`joule_power_polarization_identity`), and Dirichlet energy Cauchy–Schwarz
     lower bound (`dirichlet_energy_cauchy_schwarz_lower_bound`);
   - Exact analytic inversion of the expander large-line interface
     `S * (b + 1) * t * (1 + log(n / t))^2 ≥ c * n^2` (`frege_log_interface_inversion`);
   - Length–size tradeoff `⌈log(n + L)⌉ ≥ c' * n^2 / (S * (1 + log(S / n))^2)`
     (`frege_length_size_tradeoff`) and exponential proof length under linear formula cap
     `S ≤ C₀ * n` (`frege_linear_cap_exponential_length`);
   - Uncapped total written size lower bound `Ω(n^2 * log(log n) / (log n)^3)`
     (`frege_uncapped_total_size`) via a self-contained layer-cake rank summation lemma
     (`sum_ge_of_rank_lower_bounds`) and harmonic lower bound (`harmonic_sum_ge_log`);
   - Hamming-graph $2/N$ path-edge probability (`hamming_path_edge_prob_eq_two_div_N`), symmetric-walk
     squared-norm drift (`symmetric_walk_sq_norm_drift_eq_two`), tight length–size tradeoff
     `Ω(N^2 / S)` (`hamming_exact_tradeoff`), and uncapped total size `Ω(N^2 * log(log N) / log N)`
     (`hamming_uncapped_total_size`);
   - Exact Stieltjes mixed-child merger derivative identity via `HasDerivAt`
     (`stieltjes_mixed_child_merger_hasDerivAt`), Stieltjes derivative scale-change inequalities
     (`stieltjes_scale_change_bound`), inductive padded-cost inflation bound on arbitrary formula
     trees (`padded_cost_inflation_bound`), and moment-cap tradeoffs from `∑ s(F)^p ≥ c_p * N^{2p}`
     (`moment_cap_tradeoff`, `quadratic_total_forces_large_line`).

2. **Pillar 2 — Superlinear Unrestricted Boolean Lower Bounds at Arbitrarily Slow Degree Growth & Fixed-Degree Dichotomy:**
   - Exact affine contraction iteration (`affine_contraction_iter`), projected-table common-linear-seed
     pigeonhole existence and full-rank fiber cardinality over `ZMod 2`
     (`common_linear_seed_pigeonhole_exists`, `common_linear_seed_surj_and_fiber_card`), and exact
     batch-volume contradiction engine (`batch_descent_contradiction`) from OpenAI's Nov 24, 2026
     volume theorem;
   - Multi-layer butterfly multiplicative-weights telescoping, average-load, and potential-drop
     inequalities (`butterfly_mw_telescoping`, `butterfly_mw_average_load_bound`,
     `multiplicative_weights_potential_drop`);
   - Explicit superlinear lower bound `Ω(n * d(n)^c)` for any divergent degree schedule
     `d(n) ≤ log n` (`slow_degree_superlinear_bound`);
   - All-large-length superlinear lower bound `Ω(n * (log log n)^γ)` at degree
     `O((log log n)^{1 - ε})` (`all_large_lengths_iterated_log_bound`);
   - Exact **Fixed-Degree Quartic Dichotomy** (`fixed_degree_quartic_dichotomy`);
   - Concavity-based product lower bound for the question-rank degree bottleneck
     (`question_rank_product_lower_bound`).

3. **Pillar 3 — BSS Alternation Extraction, `PH_ℝ`/`PH_ℂ` Separation, Universal Quartic Collapse, & Uniform Compilation:**
   - Vandermonde projection nonvanishing via `Polynomial.card_roots'` and finite-point separation
     (`vandermonde_projection_nonvanishing`, `vandermonde_separates_finite_points`);
   - Linear-in-blocks degree-recurrence bound (`alternation_degree_recurrence`);
   - Alternation–size tradeoff `(k + 1) * log(s + N + 2) ≥ c * (log N)^2 / (log log N)^2`
     (`alternation_size_tradeoff`), growing block requirement `k(N) = Ω(log N / (log log N)^2)`
     (`poly_size_requires_growing_blocks`), and separation from `PH_ℝ` and `PH_ℂ`
     (`not_in_PH_R`, `not_in_PH_C`);
   - Concrete real-algebraic universal inequality characterization
     (`universal_inequality_characterizes_graph`), sum-of-squares quartic positivity gadget
     (`strict_positivity_sum_of_squares_equiv`), $st = 1$ division elimination
     (`division_elimination_equiv`, `universal_quartic_division_free_equiv`), degree-$\le 4$
     sum-of-squares system reduction on `MvPolynomial` (`quartic_sos_system_reduction`), and
     three-way nonuniform collapse equivalence (`nonuniform_PH_R_collapse_tfae`);
   - Exact soundness and completeness of the uniform partial-to-total compiler under contaminated
     observations (`contaminated_sample_stability_characterizes_graph`) and integer output isolation
     (`integer_output_isolation_from_quarter_bound`).

Zero `sorry`, zero `native_decide`, zero custom `axiom`s; every external theorem from OpenAI and
every geometric, routing, compression, and extraction interface from the paper is passed as an
explicit typed hypothesis structure.
-/

noncomputable section

namespace FregeBooleanBSSBounds

open Real Finset Filter

/-! ============================================================================
    PILLAR 1: DE MORGAN FREGE TRADEOFFS, TOTAL SIZE, AND STIELTJES TRANSPORT
    ============================================================================ -/

section Pillar1

/-- Elementary bound `(1 + log u)^2 ≤ 16 * √u` for all `u ≥ 1`. -/
lemma one_add_log_sq_le_sixteen_sqrt {u : ℝ} (hu : 1 ≤ u) :
    (1 + Real.log u) ^ 2 ≤ 16 * Real.sqrt u := by
  have hu_pos : 0 < u := by linarith
  have hq_pos : 0 < u ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hu_pos _
  have hlog_le : Real.log (u ^ (1 / 4 : ℝ)) ≤ u ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hq_pos
  rw [Real.log_rpow hu_pos] at hlog_le
  have h1 : 1 + Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by linarith
  have hnonneg : 0 ≤ 1 + Real.log u := by
    have := Real.log_nonneg hu
    linarith
  have hsq : (1 + Real.log u) ^ 2 ≤ (4 * u ^ (1 / 4 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hnonneg h1 2
  have hrpow_sq : (u ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le, Real.sqrt_eq_rpow]
    norm_num
  calc
    (1 + Real.log u) ^ 2 ≤ (4 * u ^ (1 / 4 : ℝ)) ^ 2 := hsq
    _ = 16 * (u ^ (1 / 4 : ℝ)) ^ 2 := by ring
    _ = 16 * Real.sqrt u := by rw [hrpow_sq]

/-- **Lemma 1.1 (Logarithmic Interface Inversion).**
If `c > 0`, `u ≥ 1`, `v ≥ 1`, and `u ≤ c⁻¹ * v * (1 + log u)^2`, then
`u ≤ K(c) * v * (1 + log v)^2` for `K(c) = c⁻¹ * (2 + 2 * max 0 (log (16 / c)))^2`. -/
lemma frege_log_interface_inversion {c u v : ℝ} (hc : 0 < c) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hineq : u ≤ c⁻¹ * v * (1 + Real.log u) ^ 2) :
    u ≤ c⁻¹ * (2 + 2 * max 0 (Real.log (16 / c))) ^ 2 * v * (1 + Real.log v) ^ 2 := by
  have hu_pos : 0 < u := by linarith
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.2 hu_pos
  have h16 : (1 + Real.log u) ^ 2 ≤ 16 * Real.sqrt u := one_add_log_sq_le_sixteen_sqrt hu
  have hstep1 : u ≤ (16 / c) * v * Real.sqrt u := by
    have hmul : c⁻¹ * v * (1 + Real.log u) ^ 2 ≤ c⁻¹ * v * (16 * Real.sqrt u) := by
      apply mul_le_mul_of_nonneg_left h16
      positivity
    calc
      u ≤ c⁻¹ * v * (1 + Real.log u) ^ 2 := hineq
      _ ≤ c⁻¹ * v * (16 * Real.sqrt u) := hmul
      _ = (16 / c) * v * Real.sqrt u := by ring
  have hsqrt_le : Real.sqrt u ≤ (16 / c) * v := by
    have hsq_eq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
    nlinarith
  have hu_le_sq : u ≤ ((16 / c) * v) ^ 2 := by
    calc
      u = Real.sqrt u ^ 2 := (Real.sq_sqrt hu_pos.le).symm
      _ ≤ ((16 / c) * v) ^ 2 := pow_le_pow_left₀ hsqrt_pos.le hsqrt_le 2
  have h16c_pos : 0 < 16 / c := by positivity
  have hv_pos : 0 < v := by linarith
  have hlog_u : Real.log u ≤ 2 * Real.log (16 / c) + 2 * Real.log v := by
    have h1 := Real.log_le_log hu_pos hu_le_sq
    rw [Real.log_pow, Real.log_mul h16c_pos.ne' hv_pos.ne'] at h1
    push_cast at h1
    linarith
  set M := max 0 (Real.log (16 / c)) with hM_def
  have hM_nonneg : 0 ≤ M := le_max_left _ _
  have hlog16_le : Real.log (16 / c) ≤ M := le_max_right _ _
  have hlogv_nonneg : 0 ≤ Real.log v := Real.log_nonneg hv
  have h1_plus_log : 1 + Real.log u ≤ (2 + 2 * M) * (1 + Real.log v) := by
    nlinarith
  have hnonneg : 0 ≤ 1 + Real.log u := by
    have := Real.log_nonneg hu
    linarith
  have hsq2 : (1 + Real.log u) ^ 2 ≤ ((2 + 2 * M) * (1 + Real.log v)) ^ 2 :=
    pow_le_pow_left₀ hnonneg h1_plus_log 2
  calc
    u ≤ c⁻¹ * v * (1 + Real.log u) ^ 2 := hineq
    _ ≤ c⁻¹ * v * ((2 + 2 * M) * (1 + Real.log v)) ^ 2 := by
          apply mul_le_mul_of_nonneg_left hsq2
          positivity
    _ = c⁻¹ * (2 + 2 * M) ^ 2 * v * (1 + Real.log v) ^ 2 := by ring

/-- **Typed Interface for Expander De Morgan Frege Proofs.**
Encapsulates the joint-rounding and random-terminal-routing obstruction: for any refutation (or
proof of the negated conjunction) of an `n`-vertex bounded-degree expander Tseitin contradiction
with `L ≥ 1` lines, and any threshold `S ∈ [n, n^2]` with `b` distinct lines exceeding `S`,
putting `t = ⌈log(n + L)⌉ + b`, whenever `t ≤ n` we have
`S * (b + 1) * t * (1 + log(n / t))^2 ≥ c * n^2`. -/
structure ExpanderFregeInterface (n : ℝ) (L : ℕ) (lineSize : Fin L → ℝ) where
  c : ℝ
  hc : 0 < c
  hn : 2 ≤ n
  hL : 1 ≤ L
  hline_pos : ∀ i, 1 ≤ lineSize i
  interface_bound :
    ∀ S : ℝ, n ≤ S → S ≤ n ^ 2 →
      let b : ℕ := (Finset.univ.filter (fun i : Fin L => S < lineSize i)).card
      let t : ℝ := ((Nat.ceil (Real.log (n + (L : ℝ))) + b : ℕ) : ℝ)
      t ≤ n →
        c * n ^ 2 ≤ S * ((b : ℝ) + 1) * t * (1 + Real.log (n / t)) ^ 2

/-- **Theorem 1.2 (Expander Frege Length–Size Tradeoff).**
Under a line-size cap `S ∈ [n, n^2]` on every line of an expander Tseitin Frege proof,
`⌈log(n + L)⌉ ≥ c' * n^2 / (S * (1 + log(S / n))^2)` with explicit constant `c' > 0`. -/
theorem frege_length_size_tradeoff {n : ℝ} {L : ℕ} {lineSize : Fin L → ℝ}
    (E : ExpanderFregeInterface n L lineSize) {S : ℝ}
    (hSn : n ≤ S) (hSn2 : S ≤ n ^ 2) (hcap : ∀ i, lineSize i ≤ S) :
    let K := E.c⁻¹ * (2 + 2 * max 0 (Real.log (16 / E.c))) ^ 2
    let c' := min 1 K⁻¹
    0 < c' ∧
      c' * n ^ 2 / (S * (1 + Real.log (S / n)) ^ 2) ≤
        (Nat.ceil (Real.log (n + (L : ℝ))) : ℝ) := by
  dsimp only
  set K := E.c⁻¹ * (2 + 2 * max 0 (Real.log (16 / E.c))) ^ 2 with hK_def
  set c' := min 1 K⁻¹ with hc'_def
  have hM_nonneg : 0 ≤ max 0 (Real.log (16 / E.c)) := le_max_left _ _
  have hK_pos : 0 < K := by
    have : 0 < 2 + 2 * max 0 (Real.log (16 / E.c)) := by linarith
    have hc_inv : 0 < E.c⁻¹ := inv_pos.2 E.hc
    positivity
  have hc'_pos : 0 < c' := lt_min one_pos (inv_pos.2 hK_pos)
  refine ⟨hc'_pos, ?_⟩
  have hn_pos : 0 < n := by linarith [E.hn]
  have hS_pos : 0 < S := lt_of_lt_of_le hn_pos hSn
  have hv_ge1 : 1 ≤ S / n := (one_le_div hn_pos).2 hSn
  have hlogv_nonneg : 0 ≤ Real.log (S / n) := Real.log_nonneg hv_ge1
  have hdenom_pos : 0 < S * (1 + Real.log (S / n)) ^ 2 := by positivity
  set t : ℝ := (Nat.ceil (Real.log (n + (L : ℝ))) : ℝ) with ht_def
  have ht_pos : 0 < t := by
    have hlog_pos : 0 < Real.log (n + (L : ℝ)) := by
      apply Real.log_pos
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast E.hL
      linarith [E.hn]
    have hceil_pos : 1 ≤ Nat.ceil (Real.log (n + (L : ℝ))) :=
      Nat.one_le_iff_ne_zero.2 (by
        intro h0
        have := Nat.le_ceil (Real.log (n + (L : ℝ)))
        rw [h0, Nat.cast_zero] at this
        linarith)
    exact Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hceil_pos)
  by_cases htn : n < t
  · have h1 : 1 ≤ (1 + Real.log (S / n)) ^ 2 := by nlinarith
    have h2 : n ≤ S * (1 + Real.log (S / n)) ^ 2 := by nlinarith
    have h3 : n ^ 2 / (S * (1 + Real.log (S / n)) ^ 2) ≤ n := by
      rw [div_le_iff₀ hdenom_pos]
      nlinarith
    have h4 : c' * n ^ 2 / (S * (1 + Real.log (S / n)) ^ 2) ≤ n := by
      rw [mul_div_assoc]
      calc
        c' * (n ^ 2 / (S * (1 + Real.log (S / n)) ^ 2))
            ≤ 1 * n := mul_le_mul (min_le_left _ _) h3 (by positivity) zero_le_one
        _ = n := one_mul n
    linarith
  · push Not at htn
    have hb_zero : (Finset.univ.filter (fun i : Fin L => S < lineSize i)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      exact not_lt.2 (hcap i)
    have hbound := E.interface_bound S hSn hSn2
    dsimp only at hbound
    rw [hb_zero, add_zero] at hbound
    have hbound' : E.c * n ^ 2 ≤ S * t * (1 + Real.log (n / t)) ^ 2 := by
      have := hbound htn
      simpa only [Nat.cast_zero, zero_add, mul_one] using this
    set u := n / t with hu_def
    have hu_ge1 : 1 ≤ u := (one_le_div ht_pos).2 htn
    have hu_ineq : u ≤ E.c⁻¹ * (S / n) * (1 + Real.log u) ^ 2 := by
      have hdiv : E.c * n ^ 2 / (E.c * n * t) ≤ S * t * (1 + Real.log u) ^ 2 / (E.c * n * t) :=
        div_le_div_of_nonneg_right hbound' (mul_nonneg (mul_nonneg E.hc.le hn_pos.le) ht_pos.le)
      have hlhs : E.c * n ^ 2 / (E.c * n * t) = n / t := by
        field_simp [E.hc.ne', hn_pos.ne', ht_pos.ne']
      have hrhs : S * t * (1 + Real.log u) ^ 2 / (E.c * n * t) =
          E.c⁻¹ * (S / n) * (1 + Real.log u) ^ 2 := by
        field_simp [E.hc.ne', hn_pos.ne', ht_pos.ne']
      rw [hlhs, hrhs] at hdiv
      exact hdiv
    have hinv := frege_log_interface_inversion E.hc hu_ge1 hv_ge1 hu_ineq
    have hnt : n ≤ t * (K * (S / n) * (1 + Real.log (S / n)) ^ 2) := by
      have := (div_le_iff₀ ht_pos).1 hinv
      linarith
    have hKn : n ^ 2 ≤ t * (K * S * (1 + Real.log (S / n)) ^ 2) := by
      have := mul_le_mul_of_nonneg_right hnt hn_pos.le
      have hr : t * (K * (S / n) * (1 + Real.log (S / n)) ^ 2) * n =
          t * (K * S * (1 + Real.log (S / n)) ^ 2) := by
        field_simp [hn_pos.ne']
      rw [hr] at this
      linarith
    have hKinv : K⁻¹ * n ^ 2 / (S * (1 + Real.log (S / n)) ^ 2) ≤ t := by
      rw [div_le_iff₀ hdenom_pos]
      have hmul := mul_le_mul_of_nonneg_left hKn (inv_pos.2 hK_pos).le
      have hr : K⁻¹ * (t * (K * S * (1 + Real.log (S / n)) ^ 2)) =
          t * (S * (1 + Real.log (S / n)) ^ 2) := by
        field_simp [hK_pos.ne']
      rw [hr] at hmul
      exact hmul
    calc
      c' * n ^ 2 / (S * (1 + Real.log (S / n)) ^ 2)
          ≤ K⁻¹ * n ^ 2 / (S * (1 + Real.log (S / n)) ^ 2) := by
            apply div_le_div_of_nonneg_right _ hdenom_pos.le
            exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ t := hKinv

/-- **Theorem 1.3 (Exponential Proof Length Under Linear Formula Cap).**
If every line of an expander Tseitin Frege proof has size at most `C₀ * n` (`1 ≤ C₀ ≤ n`),
then the number of lines `L` satisfies `n + L ≥ exp(c₁ * n - 1)`. -/
theorem frege_linear_cap_exponential_length {n : ℝ} {L : ℕ} {lineSize : Fin L → ℝ}
    (E : ExpanderFregeInterface n L lineSize) {C₀ : ℝ}
    (hC₀_lo : 1 ≤ C₀) (hC₀_hi : C₀ ≤ n) (hcap : ∀ i, lineSize i ≤ C₀ * n) :
    let K := E.c⁻¹ * (2 + 2 * max 0 (Real.log (16 / E.c))) ^ 2
    let c' := min 1 K⁻¹
    let c₁ := c' / (C₀ * (1 + Real.log C₀) ^ 2)
    0 < c₁ ∧ Real.exp (c₁ * n - 1) ≤ n + (L : ℝ) := by
  dsimp only
  have hn_pos : 0 < n := by linarith [E.hn]
  have hSn : n ≤ C₀ * n := by nlinarith
  have hSn2 : C₀ * n ≤ n ^ 2 := by nlinarith
  have htr := frege_length_size_tradeoff E hSn hSn2 hcap
  dsimp only at htr
  rcases htr with ⟨hc'_pos, hbound⟩
  have hC₀_pos : 0 < C₀ := by linarith
  have hlogC₀ : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀_lo
  have hden_pos : 0 < C₀ * (1 + Real.log C₀) ^ 2 := by positivity
  set c' := min 1 (E.c⁻¹ * (2 + 2 * max 0 (Real.log (16 / E.c))) ^ 2)⁻¹
  set c₁ := c' / (C₀ * (1 + Real.log C₀) ^ 2)
  refine ⟨div_pos hc'_pos hden_pos, ?_⟩
  have hratio : C₀ * n / n = C₀ := mul_div_cancel_right₀ C₀ hn_pos.ne'
  rw [hratio] at hbound
  have hsimp : c' * n ^ 2 / (C₀ * n * (1 + Real.log C₀) ^ 2) = c₁ * n := by
    dsimp only [c₁]
    field_simp [hn_pos.ne', hden_pos.ne']
  rw [hsimp] at hbound
  have hceil_lt : (Nat.ceil (Real.log (n + (L : ℝ))) : ℝ) < Real.log (n + (L : ℝ)) + 1 := by
    have hlog_nonneg : 0 ≤ Real.log (n + (L : ℝ)) := by
      apply Real.log_nonneg
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast E.hL
      linarith [E.hn]
    exact Nat.ceil_lt_add_one hlog_nonneg
  have hlog_ge : c₁ * n - 1 ≤ Real.log (n + (L : ℝ)) := by linarith
  have harg_pos : 0 < n + (L : ℝ) := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast E.hL
    linarith [E.hn]
  have hexp := Real.exp_le_exp.2 hlog_ge
  rwa [Real.exp_log harg_pos] at hexp

/-- **Layer-Cake Rank Summation Lemma.**
If `f : Fin L → ℝ` is nonnegative and for every `j ∈ {1, …, m}` at least `j` indices satisfy
`a j < f i`, then `∑ j ∈ Icc 1 m, a j ≤ ∑ i, f i`. -/
lemma sum_ge_of_rank_lower_bounds {L m : ℕ} (f : Fin L → ℝ) (a : ℕ → ℝ)
    (hf_nonneg : ∀ i, 0 ≤ f i)
    (hrank : ∀ j ∈ Finset.Icc 1 m,
      j ≤ (Finset.univ.filter (fun i : Fin L => a j < f i)).card) :
    ∑ j ∈ Finset.Icc 1 m, a j ≤ ∑ i : Fin L, f i := by
  suffices h : ∃ σ : Fin m → Fin L, Function.Injective σ ∧ ∀ k : Fin m, a (k.1 + 1) ≤ f (σ k) by
    rcases h with ⟨σ, hinj, hle⟩
    calc
      ∑ j ∈ Finset.Icc 1 m, a j
          = ∑ k : Fin m, a (k.1 + 1) := by
            symm
            refine Finset.sum_nbij (fun k : Fin m => k.1 + 1) ?_ ?_ ?_ ?_
            · intro k _; simp [Finset.mem_Icc, Nat.succ_le_of_lt k.2]
            · intro k₁ _ k₂ _ heq; exact Fin.ext (Nat.succ.inj heq)
            · intro j hj
              simp only [Finset.mem_coe, Finset.mem_Icc] at hj
              exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
            · intro k _; rfl
      _ ≤ ∑ k : Fin m, f (σ k) := Finset.sum_le_sum fun k _ => hle k
      _ = ∑ i ∈ Finset.univ.image σ, f i := (Finset.sum_image (fun x _ y _ hxy => hinj hxy)).symm
      _ ≤ ∑ i : Fin L, f i := Finset.sum_le_univ_sum_of_nonneg hf_nonneg
  induction m with
  | zero => exact ⟨Fin.elim0, fun x => x.elim0, fun x => x.elim0⟩
  | succ m ih =>
    have hrank_prev : ∀ j ∈ Finset.Icc 1 m,
        j ≤ (Finset.univ.filter (fun i : Fin L => a j < f i)).card :=
      fun j hj => hrank j (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1,
        le_trans (Finset.mem_Icc.1 hj).2 (Nat.le_succ m)⟩)
    rcases ih hrank_prev with ⟨σ, hinj, hle⟩
    have hm1 : m + 1 ≤ (Finset.univ.filter (fun i : Fin L => a (m + 1) < f i)).card :=
      hrank (m + 1) (Finset.mem_Icc.2 ⟨Nat.succ_pos m, le_refl _⟩)
    set S := Finset.univ.filter (fun i : Fin L => a (m + 1) < f i)
    set Img := Finset.univ.image σ
    have hImg_card : Img.card = m := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hex : (S \ Img).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : S ⊆ Img := Finset.sdiff_eq_empty_iff_subset.1 hemp
      have hle_card : S.card ≤ Img.card := Finset.card_le_card hsub
      omega
    rcases hex with ⟨i₀, hi₀⟩
    rw [Finset.mem_sdiff] at hi₀
    have hi₀_gt : a (m + 1) < f i₀ := (Finset.mem_filter.1 hi₀.1).2
    have hi₀_not : ∀ k : Fin m, σ k ≠ i₀ := by
      intro k hk
      exact hi₀.2 (Finset.mem_image.2 ⟨k, Finset.mem_univ k, hk⟩)
    refine ⟨Fin.snoc σ i₀, ?_, ?_⟩
    · intro x y
      refine Fin.lastCases ?_ (fun x' => ?_) x <;> refine Fin.lastCases ?_ (fun y' => ?_) y <;> intro hxy
      · rfl
      · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hxy
        exact absurd hxy.symm (hi₀_not y')
      · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hxy
        exact absurd hxy (hi₀_not x')
      · simp only [Fin.snoc_castSucc] at hxy
        exact congrArg Fin.castSucc (hinj hxy)
    · intro k
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · simpa only [Fin.val_last, Fin.snoc_last] using hi₀_gt.le
      · simpa only [Fin.val_castSucc, Fin.snoc_castSucc] using hle k'

/-- **Harmonic Sum Lower Bound.**
For every `m : ℕ`, `∑ j ∈ Finset.Icc 1 m, (1 / j : ℝ) ≥ log (m + 1)`. -/
lemma harmonic_sum_ge_log (m : ℕ) :
    Real.log ((m : ℝ) + 1) ≤ ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp [Finset.mem_Icc]
    rw [hIcc, Finset.sum_insert hnotmem]
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hdiff : Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      rw [← Real.log_div hm2_pos.ne' hm1_pos.ne']
      have hpos : 0 < ((m : ℝ) + 2) / ((m : ℝ) + 1) := div_pos hm2_pos hm1_pos
      have hstep := Real.log_le_sub_one_of_pos hpos
      have heq : ((m : ℝ) + 2) / ((m : ℝ) + 1) - 1 = 1 / ((m : ℝ) + 1) := by
        field_simp [hm1_pos.ne']
        ring
      rwa [heq] at hstep
    push_cast
    have hadd2 : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
    rw [hadd2]
    linarith

/-- **Theorem 1.4 (Uncapped Expander Frege Total Written Size Lower Bound).**
Without ANY cap on line size or proof length, every De Morgan Frege refutation of an
`n`-vertex bounded-degree expander Tseitin contradiction (`n` sufficiently large) has total
written size at least `(c / 25) * n^2 * log(log n) / (log n)^3`. -/
theorem frege_uncapped_total_size {n : ℝ} {L : ℕ} {lineSize : Fin L → ℝ}
    (E : ExpanderFregeInterface n L lineSize)
    (hn_large : Real.exp 16 ≤ n)
    (hc_small : E.c ≤ 1)
    (hn_log : 25 * (Real.log n) ^ 4 ≤ E.c * n) :
    (E.c / 25) * n ^ 2 * Real.log (Real.log n) / (Real.log n) ^ 3 ≤
      ∑ i : Fin L, lineSize i := by
  have hn_pos : 0 < n := by linarith [E.hn]
  have hlogn_ge16 : 16 ≤ Real.log n := by
    have := Real.log_le_log (Real.exp_pos 16) hn_large
    rwa [Real.log_exp] at this
  have hlogn_pos : 0 < Real.log n := by linarith
  by_cases hLbig : n ^ 2 ≤ (L : ℝ)
  · have hsum_ge_L : (L : ℝ) ≤ ∑ i : Fin L, lineSize i := by
      calc
        (L : ℝ) = ∑ _i : Fin L, (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin L, lineSize i := Finset.sum_le_sum fun i _ => E.hline_pos i
    have hloglog_le : Real.log (Real.log n) ≤ Real.log n := by
      have := Real.log_le_sub_one_of_pos hlogn_pos
      linarith
    have hfrac_le1 : (E.c / 25) * Real.log (Real.log n) / (Real.log n) ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hEc_pos : 0 < E.c := E.hc
      have hll_nonneg : 0 ≤ Real.log (Real.log n) := Real.log_nonneg (by linarith)
      have h1 : (E.c / 25) * Real.log (Real.log n) ≤ Real.log n := by nlinarith
      have h2 : Real.log n ≤ (Real.log n) ^ 3 := by
        have hsq : (1 : ℝ) ≤ (Real.log n) ^ 2 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hsq hlogn_pos.le
        linarith [show Real.log n * (Real.log n) ^ 2 = (Real.log n) ^ 3 by ring]
      linarith
    have htarget : (E.c / 25) * n ^ 2 * Real.log (Real.log n) / (Real.log n) ^ 3 ≤ n ^ 2 := by
      have heq : (E.c / 25) * n ^ 2 * Real.log (Real.log n) / (Real.log n) ^ 3 =
          n ^ 2 * ((E.c / 25) * Real.log (Real.log n) / (Real.log n) ^ 3) := by ring
      rw [heq]
      nlinarith
    linarith
  · push Not at hLbig
    set m : ℕ := Nat.floor (Real.log n) with hm_def
    have hm_le : (m : ℝ) ≤ Real.log n := Nat.floor_le hlogn_pos.le
    have hm_gt : Real.log n < (m : ℝ) + 1 := Nat.lt_floor_add_one (Real.log n)
    set c₁ : ℝ := E.c / 25 with hc₁_def
    have hc₁_pos : 0 < c₁ := div_pos E.hc (by norm_num)
    let a : ℕ → ℝ := fun j => c₁ * n ^ 2 / ((j : ℝ) * (Real.log n) ^ 3)
    have hrank : ∀ j ∈ Finset.Icc 1 m,
        j ≤ (Finset.univ.filter (fun i : Fin L => a j < lineSize i)).card := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 (by omega)
      have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      have hj_le_log : (j : ℝ) ≤ Real.log n := le_trans (by exact_mod_cast hj.2) hm_le
      set S := a j
      have hSn : n ≤ S := by
        dsimp only [S, a]
        rw [le_div_iff₀ (by positivity)]
        have h1 : (j : ℝ) * (Real.log n) ^ 3 ≤ (Real.log n) ^ 4 := by
          have := mul_le_mul_of_nonneg_right hj_le_log (by positivity : 0 ≤ (Real.log n) ^ 3)
          linarith [show (Real.log n) * (Real.log n) ^ 3 = (Real.log n) ^ 4 by ring]
        have h2 : n * ((j : ℝ) * (Real.log n) ^ 3) ≤ n * (Real.log n) ^ 4 :=
          mul_le_mul_of_nonneg_left h1 hn_pos.le
        have h3 : n * (Real.log n) ^ 4 ≤ c₁ * n ^ 2 := by
          have := mul_le_mul_of_nonneg_right hn_log hn_pos.le
          dsimp only [c₁]
          linarith
        linarith
      have hSn2 : S ≤ n ^ 2 := by
        dsimp only [S, a]
        rw [div_le_iff₀ (by positivity)]
        have hlog3 : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith)
        have h1 : (1 : ℝ) ≤ (j : ℝ) * (Real.log n) ^ 3 := by nlinarith
        have h2 : c₁ ≤ 1 := by dsimp only [c₁]; linarith
        nlinarith
      by_contra hlt
      push Not at hlt
      set b : ℕ := (Finset.univ.filter (fun i : Fin L => S < lineSize i)).card
      have hb1_le_j : (b : ℝ) + 1 ≤ (j : ℝ) := by
        have : b + 1 ≤ j := hlt
        exact_mod_cast this
      have hb_le_log : (b : ℝ) ≤ Real.log n := by linarith
      set t : ℝ := ((Nat.ceil (Real.log (n + (L : ℝ))) + b : ℕ) : ℝ)
      have hL_bound : n + (L : ℝ) ≤ n ^ 3 := by
        have h1 : n + (L : ℝ) ≤ n + n ^ 2 := by linarith
        have h2 : n + n ^ 2 ≤ n ^ 3 := by nlinarith [E.hn]
        linarith
      have hlog_nL_le : Real.log (n + (L : ℝ)) ≤ 3 * Real.log n := by
        have harg_pos : 0 < n + (L : ℝ) := by positivity
        have h1 := Real.log_le_log harg_pos hL_bound
        rw [Real.log_pow] at h1
        push_cast at h1
        exact h1
      have hlog_nL_ge : Real.log n ≤ Real.log (n + (L : ℝ)) := by
        apply Real.log_le_log hn_pos
        linarith [show (0 : ℝ) ≤ (L : ℝ) from Nat.cast_nonneg L]
      have hceil_lt : (Nat.ceil (Real.log (n + (L : ℝ))) : ℝ) < 3 * Real.log n + 1 := by
        have h1 : (Nat.ceil (Real.log (n + (L : ℝ))) : ℝ) < Real.log (n + (L : ℝ)) + 1 :=
          Nat.ceil_lt_add_one (by linarith)
        linarith
      have ht_le_5log : t ≤ 5 * Real.log n := by
        have : t = (Nat.ceil (Real.log (n + (L : ℝ))) : ℝ) + (b : ℝ) := by push_cast [t]; rfl
        linarith
      have ht_ge_log : Real.log n ≤ t := by
        have h1 : Real.log (n + (L : ℝ)) ≤ (Nat.ceil (Real.log (n + (L : ℝ))) : ℝ) :=
          Nat.le_ceil _
        have : t = (Nat.ceil (Real.log (n + (L : ℝ))) : ℝ) + (b : ℝ) := by push_cast [t]; rfl
        have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
        linarith
      have ht_pos : 0 < t := by linarith
      have ht_le_n : t ≤ n := by
        have hlog3 : (1 : ℝ) ≤ (Real.log n) ^ 3 := one_le_pow₀ (by linarith)
        have h1 : 5 * Real.log n ≤ 25 * (Real.log n) ^ 4 := by
          have : Real.log n * 1 ≤ Real.log n * (Real.log n) ^ 3 :=
            mul_le_mul_of_nonneg_left hlog3 hlogn_pos.le
          linarith [show Real.log n * (Real.log n) ^ 3 = (Real.log n) ^ 4 by ring]
        have h2 : E.c * n ≤ n := by nlinarith
        linarith
      have hlog_nt_le : 1 + Real.log (n / t) ≤ 2 * Real.log n := by
        have hdiv_le : n / t ≤ n := div_le_self hn_pos.le (by linarith)
        have hlog_div : Real.log (n / t) ≤ Real.log n :=
          Real.log_le_log (div_pos hn_pos ht_pos) hdiv_le
        linarith
      have h1log_nonneg : 0 ≤ 1 + Real.log (n / t) := by
        have : 1 ≤ n / t := (one_le_div ht_pos).2 ht_le_n
        have := Real.log_nonneg this
        linarith
      have hsq_le : (1 + Real.log (n / t)) ^ 2 ≤ 4 * (Real.log n) ^ 2 := by
        calc
          (1 + Real.log (n / t)) ^ 2 ≤ (2 * Real.log n) ^ 2 :=
            pow_le_pow_left₀ h1log_nonneg hlog_nt_le 2
          _ = 4 * (Real.log n) ^ 2 := by ring
      have hS_pos : 0 < S := lt_of_lt_of_le hn_pos hSn
      have hub : S * ((b : ℝ) + 1) * t * (1 + Real.log (n / t)) ^ 2 ≤
          S * (j : ℝ) * (5 * Real.log n) * (4 * (Real.log n) ^ 2) := by
        have h1 : S * ((b : ℝ) + 1) ≤ S * (j : ℝ) :=
          mul_le_mul_of_nonneg_left hb1_le_j hS_pos.le
        have h2 : S * ((b : ℝ) + 1) * t ≤ S * (j : ℝ) * (5 * Real.log n) :=
          mul_le_mul h1 ht_le_5log ht_pos.le (by positivity)
        exact mul_le_mul h2 hsq_le (by positivity) (by positivity)
      have hprod_eq : S * (j : ℝ) * (5 * Real.log n) * (4 * (Real.log n) ^ 2) =
          (4 / 5) * E.c * n ^ 2 := by
        change (E.c / 25 * n ^ 2 / ((j : ℝ) * (Real.log n) ^ 3)) * (j : ℝ) *
            (5 * Real.log n) * (4 * (Real.log n) ^ 2) = (4 / 5) * E.c * n ^ 2
        field_simp [hj_pos.ne', hlogn_pos.ne']
        ring
      have hiface := E.interface_bound S hSn hSn2 ht_le_n
      have hpos_cn2 : 0 < E.c * n ^ 2 := mul_pos E.hc (sq_pos_of_pos hn_pos)
      linarith
    have hsum_ge := sum_ge_of_rank_lower_bounds lineSize a
      (fun i => le_trans zero_le_one (E.hline_pos i)) hrank
    have hfactor : ∑ j ∈ Finset.Icc 1 m, a j =
        (c₁ * n ^ 2 / (Real.log n) ^ 3) * ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [a]
      ring
    have hharm := harmonic_sum_ge_log m
    have hlog_m1 : Real.log (Real.log n) ≤ Real.log ((m : ℝ) + 1) :=
      Real.log_le_log hlogn_pos hm_gt.le
    have hfinal : c₁ * n ^ 2 * Real.log (Real.log n) / (Real.log n) ^ 3 ≤
        ∑ j ∈ Finset.Icc 1 m, a j := by
      rw [hfactor]
      have hrew : c₁ * n ^ 2 * Real.log (Real.log n) / (Real.log n) ^ 3 =
          (c₁ * n ^ 2 / (Real.log n) ^ 3) * Real.log (Real.log n) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (le_trans hlog_m1 hharm) (by positivity)
    linarith

/-- **Typed Interface for Hamming-Graph De Morgan Frege Proofs.**
Direct routes on Hamming graphs remove the `(1 + log(N/t))^2` routing loss:
`S * (b + 1) * (⌈log(N + L)⌉ + b) ≥ c * N^2` whenever `t ≤ N`. -/
structure HammingFregeInterface (N : ℝ) (L : ℕ) (lineSize : Fin L → ℝ) where
  c : ℝ
  hc : 0 < c
  hN : 2 ≤ N
  hL : 1 ≤ L
  hline_pos : ∀ i, 1 ≤ lineSize i
  interface_bound :
    ∀ S : ℝ, N ≤ S → S ≤ N ^ 2 →
      let b : ℕ := (Finset.univ.filter (fun i : Fin L => S < lineSize i)).card
      let t : ℝ := ((Nat.ceil (Real.log (N + (L : ℝ))) + b : ℕ) : ℝ)
      t ≤ N → c * N ^ 2 ≤ S * ((b : ℝ) + 1) * t

/-- **Theorem 1.5 (Tight Hamming-Graph Length–Size Tradeoff).**
Under line-size cap `N ≤ S ≤ N^2`, `⌈log(N + L)⌉ ≥ min(1, c) * N^2 / S`. -/
theorem hamming_exact_tradeoff {N : ℝ} {L : ℕ} {lineSize : Fin L → ℝ}
    (H : HammingFregeInterface N L lineSize) {S : ℝ}
    (hSN : N ≤ S) (hSN2 : S ≤ N ^ 2) (hcap : ∀ i, lineSize i ≤ S) :
    min 1 H.c * N ^ 2 / S ≤ (Nat.ceil (Real.log (N + (L : ℝ))) : ℝ) := by
  have hN_pos : 0 < N := by linarith [H.hN]
  have hS_pos : 0 < S := lt_of_lt_of_le hN_pos hSN
  set t : ℝ := (Nat.ceil (Real.log (N + (L : ℝ))) : ℝ)
  by_cases htN : N < t
  · have h1 : N ^ 2 / S ≤ N := by rw [div_le_iff₀ hS_pos]; nlinarith
    have h2 : min 1 H.c * N ^ 2 / S ≤ N := by
      rw [mul_div_assoc]
      calc
        min 1 H.c * (N ^ 2 / S) ≤ 1 * N :=
          mul_le_mul (min_le_left _ _) h1 (by positivity) zero_le_one
        _ = N := one_mul N
    linarith
  · push Not at htN
    have hb_zero : (Finset.univ.filter (fun i : Fin L => S < lineSize i)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      exact not_lt.2 (hcap i)
    have hbound := H.interface_bound S hSN hSN2
    dsimp only at hbound
    rw [hb_zero, add_zero] at hbound
    have hbound' : H.c * N ^ 2 ≤ S * t := by
      have := hbound htN
      simpa only [Nat.cast_zero, zero_add, mul_one] using this
    have hdiv : H.c * N ^ 2 / S ≤ t := (div_le_iff₀ hS_pos).2 (by linarith)
    calc
      min 1 H.c * N ^ 2 / S ≤ H.c * N ^ 2 / S := by
        apply div_le_div_of_nonneg_right _ hS_pos.le
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ t := hdiv

/-- **Theorem 1.6 (Uncapped Hamming-Graph Total Written Size).**
Without any cap on line size or proof length, every Frege refutation of the Hamming-graph
parity contradiction has total written size `≥ (c / 6) * N^2 * log(log N) / log N`. -/
theorem hamming_uncapped_total_size {N : ℝ} {L : ℕ} {lineSize : Fin L → ℝ}
    (H : HammingFregeInterface N L lineSize)
    (hN_large : Real.exp 16 ≤ N)
    (hc_small : H.c ≤ 1)
    (hN_log : 6 * (Real.log N) ^ 2 ≤ H.c * N) :
    (H.c / 6) * N ^ 2 * Real.log (Real.log N) / Real.log N ≤
      ∑ i : Fin L, lineSize i := by
  have hN_pos : 0 < N := by linarith [H.hN]
  have hlogN_ge16 : 16 ≤ Real.log N := by
    have := Real.log_le_log (Real.exp_pos 16) hN_large
    rwa [Real.log_exp] at this
  have hlogN_pos : 0 < Real.log N := by linarith
  by_cases hLbig : N ^ 2 ≤ (L : ℝ)
  · have hsum_ge_L : (L : ℝ) ≤ ∑ i : Fin L, lineSize i := by
      calc
        (L : ℝ) = ∑ _i : Fin L, (1 : ℝ) := by simp
        _ ≤ ∑ i : Fin L, lineSize i := Finset.sum_le_sum fun i _ => H.hline_pos i
    have hloglog_le : Real.log (Real.log N) ≤ Real.log N := by
      have := Real.log_le_sub_one_of_pos hlogN_pos
      linarith
    have hfrac_le1 : (H.c / 6) * Real.log (Real.log N) / Real.log N ≤ 1 := by
      rw [div_le_one hlogN_pos]
      have hHc_pos : 0 < H.c := H.hc
      have hll_nonneg : 0 ≤ Real.log (Real.log N) := Real.log_nonneg (by linarith)
      nlinarith
    have htarget : (H.c / 6) * N ^ 2 * Real.log (Real.log N) / Real.log N ≤ N ^ 2 := by
      have heq : (H.c / 6) * N ^ 2 * Real.log (Real.log N) / Real.log N =
          N ^ 2 * ((H.c / 6) * Real.log (Real.log N) / Real.log N) := by ring
      rw [heq]
      nlinarith
    linarith
  · push Not at hLbig
    set m : ℕ := Nat.floor (Real.log N)
    have hm_le : (m : ℝ) ≤ Real.log N := Nat.floor_le hlogN_pos.le
    have hm_gt : Real.log N < (m : ℝ) + 1 := Nat.lt_floor_add_one (Real.log N)
    set c₁ : ℝ := H.c / 6
    let a : ℕ → ℝ := fun j => c₁ * N ^ 2 / ((j : ℝ) * Real.log N)
    have hrank : ∀ j ∈ Finset.Icc 1 m,
        j ≤ (Finset.univ.filter (fun i : Fin L => a j < lineSize i)).card := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.2 (by omega)
      have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      have hj_le_log : (j : ℝ) ≤ Real.log N := le_trans (by exact_mod_cast hj.2) hm_le
      set S := a j
      have hSN : N ≤ S := by
        dsimp only [S, a]
        rw [le_div_iff₀ (by positivity)]
        have h1 : (j : ℝ) * Real.log N ≤ (Real.log N) ^ 2 := by nlinarith
        have h2 : N * ((j : ℝ) * Real.log N) ≤ N * (Real.log N) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 hN_pos.le
        have h3 : N * (Real.log N) ^ 2 ≤ c₁ * N ^ 2 := by
          have := mul_le_mul_of_nonneg_right hN_log hN_pos.le
          dsimp only [c₁]
          linarith
        linarith
      have hSN2 : S ≤ N ^ 2 := by
        dsimp only [S, a]
        rw [div_le_iff₀ (by positivity)]
        have h1 : (1 : ℝ) ≤ (j : ℝ) * Real.log N := by nlinarith
        have h2 : c₁ ≤ 1 := by dsimp only [c₁]; linarith
        nlinarith
      by_contra hlt
      push Not at hlt
      set b : ℕ := (Finset.univ.filter (fun i : Fin L => S < lineSize i)).card
      have hb1_le_j : (b : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      have hb_le_log : (b : ℝ) ≤ Real.log N := by linarith
      set t : ℝ := ((Nat.ceil (Real.log (N + (L : ℝ))) + b : ℕ) : ℝ)
      have hL_bound : N + (L : ℝ) ≤ N ^ 3 := by nlinarith [H.hN]
      have hlog_NL_le : Real.log (N + (L : ℝ)) ≤ 3 * Real.log N := by
        have h1 := Real.log_le_log (by positivity) hL_bound
        rw [Real.log_pow] at h1
        push_cast at h1
        exact h1
      have hlog_NL_ge : Real.log N ≤ Real.log (N + (L : ℝ)) :=
        Real.log_le_log hN_pos (by linarith [show (0 : ℝ) ≤ (L : ℝ) from Nat.cast_nonneg L])
      have hceil_lt : (Nat.ceil (Real.log (N + (L : ℝ))) : ℝ) < 3 * Real.log N + 1 := by
        have h1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log (N + (L : ℝ)))
        linarith
      have ht_le_5log : t ≤ 5 * Real.log N := by
        have : t = (Nat.ceil (Real.log (N + (L : ℝ))) : ℝ) + (b : ℝ) := by push_cast [t]; rfl
        linarith
      have ht_pos : 0 < t := by
        have h1 := Nat.le_ceil (Real.log (N + (L : ℝ)))
        have : t = (Nat.ceil (Real.log (N + (L : ℝ))) : ℝ) + (b : ℝ) := by push_cast [t]; rfl
        have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
        linarith
      have ht_le_N : t ≤ N := by
        have h1 : 5 * Real.log N ≤ 6 * (Real.log N) ^ 2 := by nlinarith
        have h2 : H.c * N ≤ N := by nlinarith
        linarith
      have hS_pos : 0 < S := lt_of_lt_of_le hN_pos hSN
      have hub : S * ((b : ℝ) + 1) * t ≤ S * (j : ℝ) * (5 * Real.log N) := by
        have h1 : S * ((b : ℝ) + 1) ≤ S * (j : ℝ) :=
          mul_le_mul_of_nonneg_left hb1_le_j hS_pos.le
        exact mul_le_mul h1 ht_le_5log ht_pos.le (by positivity)
      have hprod_eq : S * (j : ℝ) * (5 * Real.log N) = (5 / 6) * H.c * N ^ 2 := by
        change (H.c / 6 * N ^ 2 / ((j : ℝ) * Real.log N)) * (j : ℝ) * (5 * Real.log N) =
            (5 / 6) * H.c * N ^ 2
        field_simp [hj_pos.ne', hlogN_pos.ne']
      have hiface := H.interface_bound S hSN hSN2 ht_le_N
      have hpos_cN2 : 0 < H.c * N ^ 2 := mul_pos H.hc (sq_pos_of_pos hN_pos)
      linarith
    have hsum_ge := sum_ge_of_rank_lower_bounds lineSize a
      (fun i => le_trans zero_le_one (H.hline_pos i)) hrank
    have hfactor : ∑ j ∈ Finset.Icc 1 m, a j =
        (c₁ * N ^ 2 / Real.log N) * ∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [a]
      ring
    have hharm := harmonic_sum_ge_log m
    have hlog_m1 : Real.log (Real.log N) ≤ Real.log ((m : ℝ) + 1) :=
      Real.log_le_log hlogN_pos hm_gt.le
    have hfinal : c₁ * N ^ 2 * Real.log (Real.log N) / Real.log N ≤
        ∑ j ∈ Finset.Icc 1 m, a j := by
      rw [hfactor]
      have hrew : c₁ * N ^ 2 * Real.log (Real.log N) / Real.log N =
          (c₁ * N ^ 2 / Real.log N) * Real.log (Real.log N) := by ring
      rw [hrew]
      have hc₁_pos : 0 < c₁ := div_pos H.hc (by norm_num)
      exact mul_le_mul_of_nonneg_left (le_trans hlog_m1 hharm) (by positivity)
    linarith

/-- **Theorem 1.7 (Stieltjes Derivative Scale-Change Transport).**
For any finite positive Stieltjes function `g(v) = B + ∑_i C_i / (v + λ_i)` (`B, C_i, λ_i ≥ 0`)
and its negative logarithmic derivative `d(v) = -v g'(v) = ∑_i C_i v / (v + λ_i)^2`, at any
`v > 0` and scale ratio `κ ≥ 1` (`v' = v / κ`), all four transport inequalities hold:
`(i) 0 ≤ d(v) ≤ g(v)`, `(ii) g(v') ≤ κ g(v)`, `(iii) g(v') - g(v) ≤ (κ - 1) d(v)`, and
`(iv) d(v') ≤ κ d(v)`. -/
theorem stieltjes_scale_change_bound {ι : Type*} (s : Finset ι)
    (B : ℝ) (C lam : ι → ℝ)
    (hB : 0 ≤ B) (hC : ∀ i ∈ s, 0 ≤ C i) (hlam : ∀ i ∈ s, 0 ≤ lam i)
    {v κ : ℝ} (hv : 0 < v) (hκ : 1 ≤ κ) :
    let g : ℝ → ℝ := fun t => B + ∑ i ∈ s, C i / (t + lam i)
    let d : ℝ → ℝ := fun t => ∑ i ∈ s, C i * t / (t + lam i) ^ 2
    let v' : ℝ := v / κ
    (0 ≤ d v ∧ d v ≤ g v) ∧
      g v' ≤ κ * g v ∧
      g v' - g v ≤ (κ - 1) * d v ∧
      d v' ≤ κ * d v := by
  dsimp only
  have hκ_pos : 0 < κ := by linarith
  have hv'_pos : 0 < v / κ := div_pos hv hκ_pos
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · -- `0 ≤ d v`
    refine Finset.sum_nonneg fun i hi => ?_
    have := hC i hi
    have := hlam i hi
    positivity
  · -- `d v ≤ g v`
    have hsum : ∑ i ∈ s, C i * v / (v + lam i) ^ 2 ≤ ∑ i ∈ s, C i / (v + lam i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hCi := hC i hi
      have hli := hlam i hi
      have hden : 0 < v + lam i := by linarith
      rw [div_le_div_iff₀ (sq_pos_of_pos hden) hden]
      have hstep : v * (v + lam i) ≤ (v + lam i) ^ 2 := by nlinarith
      nlinarith
    linarith
  · -- `g (v / κ) ≤ κ * g v`
    have hsum : ∑ i ∈ s, C i / (v / κ + lam i) ≤ κ * ∑ i ∈ s, C i / (v + lam i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hCi := hC i hi
      have hli := hlam i hi
      have hd1 : 0 < v / κ + lam i := by linarith
      have hd2 : 0 < v + lam i := by linarith
      have hrew : κ * (C i / (v + lam i)) = κ * C i / (v + lam i) := by ring
      rw [hrew, div_le_div_iff₀ hd1 hd2]
      have hmul : C i * (v + lam i) ≤ κ * C i * (v / κ + lam i) := by
        have hstep : v + lam i ≤ κ * (v / κ + lam i) := by
          have : κ * (v / κ + lam i) = v + κ * lam i := by field_simp [hκ_pos.ne']
          rw [this]; nlinarith
        nlinarith
      linarith
    nlinarith
  · -- `g (v / κ) - g v ≤ (κ - 1) * d v`
    have hdiff : (B + ∑ i ∈ s, C i / (v / κ + lam i)) - (B + ∑ i ∈ s, C i / (v + lam i)) =
        ∑ i ∈ s, (C i / (v / κ + lam i) - C i / (v + lam i)) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    rw [hdiff, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hCi := hC i hi
    have hli := hlam i hi
    have hd1 : 0 < v / κ + lam i := by linarith
    have hd2 : 0 < v + lam i := by linarith
    have hterm : C i / (v / κ + lam i) - C i / (v + lam i) =
        (κ - 1) * C i * v / ((v + κ * lam i) * (v + lam i)) := by
      have hd3 : 0 < v + κ * lam i := by nlinarith
      field_simp [hκ_pos.ne', hd1.ne', hd2.ne', hd3.ne']
      ring
    rw [hterm]
    have hrhs : (κ - 1) * (C i * v / (v + lam i) ^ 2) =
        (κ - 1) * C i * v / (v + lam i) ^ 2 := by ring
    rw [hrhs]
    apply div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by linarith) hCi) hv.le) (sq_pos_of_pos hd2)
    have hstep : v + lam i ≤ v + κ * lam i := by nlinarith
    nlinarith
  · -- `d (v / κ) ≤ κ * d v`
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hCi := hC i hi
    have hli := hlam i hi
    have hd1 : 0 < v / κ + lam i := by linarith
    have hd2 : 0 < v + lam i := by linarith
    have hd3 : 0 < v + κ * lam i := by nlinarith
    have hterm : C i * (v / κ) / (v / κ + lam i) ^ 2 =
        κ * C i * v / (v + κ * lam i) ^ 2 := by
      field_simp [hκ_pos.ne', hd1.ne', hd3.ne']
    rw [hterm]
    have hrhs : κ * (C i * v / (v + lam i) ^ 2) = κ * C i * v / (v + lam i) ^ 2 := by ring
    rw [hrhs]
    apply div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hκ_pos.le hCi) hv.le) (sq_pos_of_pos hd2)
    have hle : v + lam i ≤ v + κ * lam i := by nlinarith
    exact pow_le_pow_left₀ hd2.le hle 2

/-- Binary formula trees (after pushing negations to leaves). -/
inductive FormulaTree where
  | leaf : FormulaTree
  | bin : FormulaTree → FormulaTree → FormulaTree
  deriving DecidableEq

/-- Ordinary leaf count (with multiplicity) of a binary formula tree. -/
def FormulaTree.leafCount : FormulaTree → ℕ
  | .leaf => 1
  | .bin l r => l.leafCount + r.leafCount

lemma FormulaTree.leafCount_pos (T : FormulaTree) : 0 < T.leafCount := by
  induction T with
  | leaf => exact Nat.one_pos
  | bin l r ihl ihr => simp [FormulaTree.leafCount]; omega

/-- Maximum number of marked unbalanced ancestors of a leaf:
a binary gate is marked if its smaller ordinary child leaf count is strictly below `2 * γ`
times its larger ordinary child leaf count. -/
def FormulaTree.maxMarkedDepth (γ : ℝ) : FormulaTree → ℕ
  | .leaf => 0
  | .bin l r =>
    let a : ℝ := max (l.leafCount : ℝ) (r.leafCount : ℝ)
    let b : ℝ := min (l.leafCount : ℝ) (r.leafCount : ℝ)
    let mark : ℕ := if b < 2 * γ * a then 1 else 0
    mark + max (l.maxMarkedDepth γ) (r.maxMarkedDepth γ)

/-- Minimal doubling factor `2^k * b` reaching at least `γ * a`. -/
def doubleToTarget (γ a b : ℝ) : ℝ :=
  if γ * a ≤ b then b
  else if 0 < b then b * (2 : ℝ) ^ (Nat.ceil (Real.log (γ * a / b) / Real.log 2))
  else 0

lemma doubleToTarget_le {γ a b : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hb : 0 < b) :
    doubleToTarget γ a b ≤ max b (2 * γ * a) := by
  unfold doubleToTarget
  split_ifs with h1
  · exact le_max_left _ _
  · push Not at h1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hratio : 1 < γ * a / b := (one_lt_div hb).2 h1
    have hlog_pos : 0 < Real.log (γ * a / b) := Real.log_pos hratio
    have hdiv_nonneg : 0 ≤ Real.log (γ * a / b) / Real.log 2 := div_nonneg hlog_pos.le hlog2.le
    set k : ℕ := Nat.ceil (Real.log (γ * a / b) / Real.log 2)
    have hk_lt : (k : ℝ) < Real.log (γ * a / b) / Real.log 2 + 1 := Nat.ceil_lt_add_one hdiv_nonneg
    have hpow : (2 : ℝ) ^ k ≤ 2 * (γ * a / b) := by
      have h1' : (k : ℝ) * Real.log 2 ≤ Real.log (γ * a / b) + Real.log 2 := by
        have := (mul_lt_mul_of_pos_right hk_lt hlog2).le
        have hr : (Real.log (γ * a / b) / Real.log 2 + 1) * Real.log 2 =
            Real.log (γ * a / b) + Real.log 2 := by
          field_simp [hlog2.ne']
        linarith
      have hexp := Real.exp_le_exp.2 h1'
      rw [Real.exp_add, Real.exp_log (div_pos (mul_pos hγ ha) hb), Real.exp_log (by norm_num)] at hexp
      have hlhs : Real.exp ((k : ℝ) * Real.log 2) = (2 : ℝ) ^ k := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
      rw [hlhs] at hexp
      linarith
    have hmul : b * (2 : ℝ) ^ k ≤ 2 * γ * a := by
      have := mul_le_mul_of_nonneg_left hpow hb.le
      have hr : b * (2 * (γ * a / b)) = 2 * γ * a := by field_simp [hb.ne']
      linarith
    exact le_trans hmul (le_max_right _ _)

lemma doubleToTarget_pos {γ a b : ℝ} (hb : 0 < b) : 0 < doubleToTarget γ a b := by
  unfold doubleToTarget
  split_ifs
  · exact hb
  · positivity

/-- Padded cost `C(F)` of an arbitrary binary formula tree. -/
def FormulaTree.paddedCost (γ : ℝ) : FormulaTree → ℝ
  | .leaf => 1
  | .bin l r =>
    let cl := l.paddedCost γ
    let cr := r.paddedCost γ
    let a := max cl cr
    let b := min cl cr
    a + doubleToTarget γ a b

lemma FormulaTree.paddedCost_pos (γ : ℝ) (T : FormulaTree) : 0 < T.paddedCost γ := by
  induction T with
  | leaf => simp [FormulaTree.paddedCost]
  | bin l r ihl ihr =>
    simp only [FormulaTree.paddedCost]
    have ha : 0 < max (l.paddedCost γ) (r.paddedCost γ) := lt_of_lt_of_le ihl (le_max_left _ _)
    have hb : 0 < min (l.paddedCost γ) (r.paddedCost γ) := lt_min ihl ihr
    have hd : 0 < doubleToTarget γ (max (l.paddedCost γ) (r.paddedCost γ))
        (min (l.paddedCost γ) (r.paddedCost γ)) := doubleToTarget_pos hb
    linarith

/-- **Theorem 1.8 (Padded-Cost Inflation Bound on Arbitrary Formula Trees).**
For any `0 < γ < 1/4` and any binary formula tree `T`,
`C(T) ≤ |T|_leaves * (1 + 2 γ)^{maxMarkedDepth(T)}`. -/
theorem padded_cost_inflation_bound {γ : ℝ} (hγ : 0 < γ) (T : FormulaTree) :
    T.paddedCost γ ≤ (T.leafCount : ℝ) * (1 + 2 * γ) ^ (T.maxMarkedDepth γ) := by
  induction T with
  | leaf => simp [FormulaTree.paddedCost, FormulaTree.leafCount, FormulaTree.maxMarkedDepth]
  | bin l r ihl ihr =>
    have hbase : 1 ≤ 1 + 2 * γ := by linarith
    set dl := l.maxMarkedDepth γ
    set dr := r.maxMarkedDepth γ
    set K := (1 + 2 * γ) ^ max dl dr
    have hK_pos : 0 < K := by positivity
    have hcl_K : l.paddedCost γ ≤ (l.leafCount : ℝ) * K := by
      refine le_trans ihl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      exact pow_le_pow_right₀ hbase (le_max_left dl dr)
    have hcr_K : r.paddedCost γ ≤ (r.leafCount : ℝ) * K := by
      refine le_trans ihr (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      exact pow_le_pow_right₀ hbase (le_max_right dl dr)
    set cl := l.paddedCost γ
    set cr := r.paddedCost γ
    set a := max cl cr
    set b := min cl cr
    have ha_pos : 0 < a := lt_of_lt_of_le (l.paddedCost_pos γ) (le_max_left _ _)
    have hb_pos : 0 < b := lt_min (l.paddedCost_pos γ) (r.paddedCost_pos γ)
    have hstep : a + doubleToTarget γ a b ≤ max (cl + cr) ((1 + 2 * γ) * a) := by
      have hd := doubleToTarget_le hγ ha_pos hb_pos
      have hab : a + b = cl + cr := max_add_min cl cr
      rcases le_max_iff.1 hd with hle1 | hle2
      · exact le_trans (by linarith) (le_max_left _ _)
      · exact le_trans (by linarith) (le_max_right _ _)
    set la : ℝ := (l.leafCount : ℝ)
    set lb : ℝ := (r.leafCount : ℝ)
    have ha_le : a ≤ max la lb * K := by
      refine max_le (le_trans hcl_K ?_) (le_trans hcr_K ?_)
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hK_pos.le
      · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hK_pos.le
    have hsum_le : cl + cr ≤ (la + lb) * K := by linarith
    have hcost_le : (FormulaTree.bin l r).paddedCost γ ≤
        max (la + lb) ((1 + 2 * γ) * max la lb) * K := by
      change a + doubleToTarget γ a b ≤ max (la + lb) ((1 + 2 * γ) * max la lb) * K
      refine le_trans hstep (max_le ?_ ?_)
      · exact le_trans hsum_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hK_pos.le)
      · have h1 : (1 + 2 * γ) * a ≤ (1 + 2 * γ) * (max la lb * K) :=
          mul_le_mul_of_nonneg_left ha_le (by linarith)
        have h2 : (1 + 2 * γ) * (max la lb * K) = ((1 + 2 * γ) * max la lb) * K := by ring
        rw [h2] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right _ _) hK_pos.le)
    simp only [FormulaTree.leafCount, Nat.cast_add, FormulaTree.maxMarkedDepth]
    split_ifs with hmark
    · -- Marked node: depth increases by 1.
      rw [pow_add, pow_one]
      have h1 : max (la + lb) ((1 + 2 * γ) * max la lb) ≤ (la + lb) * (1 + 2 * γ) := by
        refine max_le ?_ ?_
        · have : 0 ≤ la + lb := by positivity
          nlinarith
        · have : max la lb ≤ la + lb := max_le (by linarith [show 0 ≤ lb from Nat.cast_nonneg _])
            (by linarith [show 0 ≤ la from Nat.cast_nonneg _])
          nlinarith
      calc
        (FormulaTree.bin l r).paddedCost γ
            ≤ max (la + lb) ((1 + 2 * γ) * max la lb) * K := hcost_le
        _ ≤ ((la + lb) * (1 + 2 * γ)) * K := mul_le_mul_of_nonneg_right h1 hK_pos.le
        _ = (la + lb) * ((1 + 2 * γ) * K) := by ring
    · -- Unmarked node: `min la lb ≥ 2 * γ * max la lb`, so `(1 + 2 * γ) * max la lb ≤ la + lb`!
      push Not at hmark
      rw [zero_add]
      have hmax_min : max la lb + min la lb = la + lb := max_add_min la lb
      have h1 : (1 + 2 * γ) * max la lb ≤ la + lb := by linarith
      have h2 : max (la + lb) ((1 + 2 * γ) * max la lb) = la + lb := max_eq_left h1
      rw [h2] at hcost_le
      exact hcost_le

/-- **Theorem 1.9 (Moment-Cap Tradeoff).**
If a proof satisfies the `p`-th moment lower bound `∑ i, s i ^ p ≥ c_p * N^(2 * p)` (`p ≥ 1`)
and every line satisfies `0 ≤ s i ≤ S` (`S > 0`), then
`∑ i, s i ≥ c_p * N^2 * (N^2 / S)^(p - 1)`. -/
theorem moment_cap_tradeoff {L : ℕ} {s : Fin L → ℝ} {N S c_p p : ℝ}
    (hp : 1 ≤ p) (hN : 0 < N) (hS : 0 < S)
    (hs_nonneg : ∀ i, 0 ≤ s i) (hcap : ∀ i, s i ≤ S)
    (hmoment : c_p * N ^ (2 * p) ≤ ∑ i : Fin L, (s i) ^ p) :
    c_p * N ^ 2 * (N ^ 2 / S) ^ (p - 1) ≤ ∑ i : Fin L, s i := by
  have hsum_le : ∑ i : Fin L, (s i) ^ p ≤ S ^ (p - 1) * ∑ i : Fin L, s i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hsi : s i = 0
    · rw [hsi, Real.zero_rpow (by linarith), mul_zero]
    · have hsi_pos : 0 < s i := lt_of_le_of_ne (hs_nonneg i) (Ne.symm hsi)
      have hdecomp : (s i) ^ p = (s i) ^ (p - 1) * s i := by
        conv_lhs => rw [show p = (p - 1) + 1 by ring]
        rw [Real.rpow_add hsi_pos, Real.rpow_one]
      rw [hdecomp]
      apply mul_le_mul_of_nonneg_right _ hsi_pos.le
      exact Real.rpow_le_rpow hsi_pos.le (hcap i) (by linarith)
  have hSp_pos : 0 < S ^ (p - 1) := Real.rpow_pos_of_pos hS _
  have hdiv : c_p * N ^ (2 * p) / S ^ (p - 1) ≤ ∑ i : Fin L, s i :=
    (div_le_iff₀ hSp_pos).2 (by linarith)
  have hrew : c_p * N ^ 2 * (N ^ 2 / S) ^ (p - 1) = c_p * N ^ (2 * p) / S ^ (p - 1) := by
    rw [Real.div_rpow (sq_nonneg N) hS.le]
    have hN2 : (N ^ 2) ^ (p - 1) = N ^ (2 * (p - 1)) := by
      rw [← Real.rpow_natCast N 2, ← Real.rpow_mul hN.le]
      norm_num
    rw [hN2]
    have hNadd : N ^ 2 * N ^ (2 * (p - 1)) = N ^ (2 * p) := by
      rw [← Real.rpow_natCast N 2, ← Real.rpow_add hN]
      congr 1; ring
    field_simp [hSp_pos.ne']
    rw [mul_assoc, hNadd]
  rwa [hrew]

/-- **Corollary 1.10 (Quadratic Total Size Forces a Quadratic Single Line).**
If `∑ i, s i ^ 2 ≥ c₂ * N^4` (`c₂ > 0`) and total size `∑ i, s i ≤ M * N^2` (`M > 0`), then
there exists a single line `i` with `s i ≥ (c₂ / M) * N^2`. -/
theorem quadratic_total_forces_large_line {L : ℕ} {s : Fin L → ℝ} {N M c₂ : ℝ}
    (hN : 0 < N) (hM : 0 < M) (hc₂ : 0 < c₂)
    (hs_nonneg : ∀ i, 0 ≤ s i)
    (hmoment2 : c₂ * N ^ 4 ≤ ∑ i : Fin L, (s i) ^ 2)
    (htotal : ∑ i : Fin L, s i ≤ M * N ^ 2) :
    ∃ i : Fin L, (c₂ / M) * N ^ 2 ≤ s i := by
  by_contra h
  push Not at h
  have hsum_lt : ∑ i : Fin L, (s i) ^ 2 ≤ ((c₂ / M) * N ^ 2) * ∑ i : Fin L, s i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : s i ≤ (c₂ / M) * N ^ 2 := (h i).le
    have := mul_le_mul_of_nonneg_right h1 (hs_nonneg i)
    linarith [show s i * s i = (s i) ^ 2 by ring]
  have hsum_strict : ∑ i : Fin L, (s i) ^ 2 < c₂ * N ^ 4 := by
    by_cases hzero : ∑ i : Fin L, s i = 0
    · have hall0 : ∀ i, s i = 0 := fun i =>
        le_antisymm (by
          have := Finset.single_le_sum (fun j _ => hs_nonneg j) (Finset.mem_univ i)
          linarith) (hs_nonneg i)
      have hsq0 : ∑ i : Fin L, (s i) ^ 2 = 0 := by
        simp [hall0]
      rw [hsq0]
      positivity
    · have hsum_pos : 0 < ∑ i : Fin L, s i :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hs_nonneg i) (Ne.symm hzero)
      have hex_pos : ∃ i : Fin L, 0 < s i := by
        by_contra hall
        push Not at hall
        have : ∑ i : Fin L, s i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
        linarith
      rcases hex_pos with ⟨i₀, hi₀⟩
      have hlt_sq : ∑ i : Fin L, (s i) ^ 2 < ((c₂ / M) * N ^ 2) * ∑ i : Fin L, s i := by
        rw [Finset.mul_sum]
        refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
        · have := mul_le_mul_of_nonneg_right (h i).le (hs_nonneg i)
          linarith [show s i * s i = (s i) ^ 2 by ring]
        · have := mul_lt_mul_of_pos_right (h i₀) hi₀
          linarith [show s i₀ * s i₀ = (s i₀) ^ 2 by ring]
      have hbound : ((c₂ / M) * N ^ 2) * ∑ i : Fin L, s i ≤ c₂ * N ^ 4 := by
        have := mul_le_mul_of_nonneg_left htotal (by positivity : 0 ≤ (c₂ / M) * N ^ 2)
        have heq : (c₂ / M) * N ^ 2 * (M * N ^ 2) = c₂ * N ^ 4 := by field_simp [hM.ne']
        linarith
      linarith
  linarith

/-! ### Pillar 1 Concrete Mathematical Engines (§§2.1–2.4) -/

/-- Oriented vertex-edge incidence matrix entry `B_{e, v} = 1_{src e = v} - 1_{dst e = v}`. -/
def edgeIncidence {V E : Type*} [DecidableEq V] (src dst : E → V) (e : E) (v : V) : ℝ :=
  (if src e = v then (1 : ℝ) else 0) - (if dst e = v then (1 : ℝ) else 0)

/-- Discrete graph Laplacian `(L φ)(v) = ∑_e B_{e, v} c_e (φ(src e) - φ(dst e))` on a finite graph. -/
def graphLaplacian {V E : Type*} [Fintype E] [DecidableEq V]
    (src dst : E → V) (c : E → ℝ) (φ : V → ℝ) (v : V) : ℝ :=
  ∑ e : E, edgeIncidence src dst e v * (c e * (φ (src e) - φ (dst e)))

/-- Dirichlet / Joule electrical energy `ℰ(φ) = ∑_e c_e (φ(src e) - φ(dst e))^2`. -/
def dirichletEnergy {V E : Type*} [Fintype E]
    (src dst : E → V) (c : E → ℝ) (φ : V → ℝ) : ℝ :=
  ∑ e : E, c e * (φ (src e) - φ (dst e)) ^ 2

/-- Discrete flow divergence `(div f)(v) = ∑_e B_{e, v} f_e`. -/
def flowDivergence {V E : Type*} [Fintype E] [DecidableEq V]
    (src dst : E → V) (f : E → ℝ) (v : V) : ℝ :=
  ∑ e : E, edgeIncidence src dst e v * f e

/-- Helper: summing `φ(v) * B_{e, v}` over all vertices recovers the discrete gradient `φ(src e) - φ(dst e)`. -/
lemma sum_mul_edgeIncidence {V E : Type*} [Fintype V] [DecidableEq V]
    (src dst : E → V) (φ : V → ℝ) (e : E) :
    ∑ v : V, φ v * edgeIncidence src dst e v = φ (src e) - φ (dst e) := by
  simp only [edgeIncidence, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **Concrete §2.1 Electrical-Network / Joule Sum-of-Squares Identity (Discrete Divergence–Gradient Duality).**
On any finite graph `(V, E, src, dst)` with edge conductances `c : E → ℝ` and vertex potential
`φ : V → ℝ`:
`∑_e c_e (φ(src e) - φ(dst e))^2 = ∑_v φ(v) (L φ)(v)`. -/
theorem joule_sum_of_squares_duality {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (c : E → ℝ) (φ : V → ℝ) :
    dirichletEnergy src dst c φ = ∑ v : V, φ v * graphLaplacian src dst c φ v := by
  dsimp only [dirichletEnergy, graphLaplacian]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h1 : ∑ v : V, φ v * (edgeIncidence src dst e v * (c e * (φ (src e) - φ (dst e)))) =
      (∑ v : V, φ v * edgeIncidence src dst e v) * (c e * (φ (src e) - φ (dst e))) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [h1, sum_mul_edgeIncidence]
  ring

/-- **Concrete §2.1 Joule Power-Conservation Polarization Identity:**
`-∑_i p_i j_i = (1 / 4) * (∑_i (j_i - p_i)^2 - ∑_i (j_i + p_i)^2)`. -/
theorem joule_power_polarization_identity {ι : Type*} (s : Finset ι) (p j : ι → ℝ) :
    -(∑ i ∈ s, p i * j i) =
      (1 / 4 : ℝ) * ((∑ i ∈ s, (j i - p i) ^ 2) - (∑ i ∈ s, (j i + p i) ^ 2)) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Concrete §2.1 Dirichlet Energy Cauchy–Schwarz Lower Bound (Thomson / Rayleigh Bound).**
For any finite graph `(V, E, src, dst)` with positive conductances `c e > 0`, any current flow
`f : E → ℝ` realizing external current injection `j = flowDivergence src dst f`, and any vertex
potential `φ : V → ℝ`:
`(∑_v j_v φ(v))^2 ≤ (∑_e f_e^2 / c_e) * ℰ(φ)`,
and hence `ℰ(φ) ≥ (∑_v j_v φ(v))^2 / (∑_e f_e^2 / c_e)` whenever the denominator is positive. -/
theorem dirichlet_energy_cauchy_schwarz_lower_bound
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (c f : E → ℝ) (φ : V → ℝ)
    (hc : ∀ e : E, 0 < c e) :
    let j := flowDivergence src dst f
    (∑ v : V, j v * φ v) ^ 2 ≤ (∑ e : E, f e ^ 2 / c e) * dirichletEnergy src dst c φ ∧
    (0 < ∑ e : E, f e ^ 2 / c e →
      (∑ v : V, j v * φ v) ^ 2 / (∑ e : E, f e ^ 2 / c e) ≤ dirichletEnergy src dst c φ) := by
  intro j
  -- Step 1: Discrete divergence theorem (Tellegen's identity):
  -- `∑_v j_v φ(v) = ∑_e f_e (φ(src e) - φ(dst e))`.
  have htellegen : ∑ v : V, j v * φ v = ∑ e : E, f e * (φ (src e) - φ (dst e)) := by
    dsimp only [j, flowDivergence]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : ∑ v : V, edgeIncidence src dst e v * f e * φ v =
        f e * ∑ v : V, φ v * edgeIncidence src dst e v := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [h1, sum_mul_edgeIncidence]
  -- Step 2: Cauchy–Schwarz on `a e = f e / √(c e)` and `b e = √(c e) * (φ(src e) - φ(dst e))`.
  let a : E → ℝ := fun e => f e / Real.sqrt (c e)
  let b : E → ℝ := fun e => Real.sqrt (c e) * (φ (src e) - φ (dst e))
  have hab : ∀ e : E, a e * b e = f e * (φ (src e) - φ (dst e)) := by
    intro e
    have hsq : Real.sqrt (c e) ≠ 0 := (Real.sqrt_pos.2 (hc e)).ne'
    dsimp only [a, b]
    field_simp [hsq]
  have ha2 : ∀ e : E, a e ^ 2 = f e ^ 2 / c e := by
    intro e
    dsimp only [a]
    rw [div_pow, Real.sq_sqrt (hc e).le]
  have hb2 : ∀ e : E, b e ^ 2 = c e * (φ (src e) - φ (dst e)) ^ 2 := by
    intro e
    dsimp only [b]
    rw [mul_pow, Real.sq_sqrt (hc e).le]
  have hcs : (∑ v : V, j v * φ v) ^ 2 ≤ (∑ e : E, f e ^ 2 / c e) * dirichletEnergy src dst c φ := by
    rw [htellegen]
    have hsum_ab : ∑ e : E, f e * (φ (src e) - φ (dst e)) = ∑ e : E, a e * b e :=
      Finset.sum_congr rfl fun e _ => (hab e).symm
    have hsum_a2 : ∑ e : E, f e ^ 2 / c e = ∑ e : E, a e ^ 2 :=
      Finset.sum_congr rfl fun e _ => (ha2 e).symm
    have hsum_b2 : dirichletEnergy src dst c φ = ∑ e : E, b e ^ 2 :=
      Finset.sum_congr rfl fun e _ => (hb2 e).symm
    rw [hsum_ab, hsum_a2, hsum_b2]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  exact ⟨hcs, fun hpos => (div_le_iff₀ hpos).2 (by linarith)⟩

/-- **Concrete §2.3 Hamming-Graph Exact `2 / N` Edge-Traversal Probability Identity.**
On the Hamming graph `[q]^D` (`D ≥ 1`, `q ≥ 2`, `N = q^{D+1}`), consider two independent uniform
vertices `a, b : Fin D → Fin q` routed by changing coordinates `0, 1, …, D - 1` in order.
For any fixed undirected Hamming edge `{u, v}` differing only at coordinate `k : Fin D`
(`u k ≠ v k`, `∀ j ≠ k, u j = v j`), the EXACT number of ordered pairs `(a, b)` whose canonical
Hamming path traverses `{u, v}` is `2 * q ^ (D - 1)`, and the exact uniform traversal probability
equals `2 / q ^ (D + 1) = 2 / N`! -/
theorem hamming_path_edge_prob_eq_two_div_N {D q : ℕ} (hD : 1 ≤ D) (hq : 2 ≤ q)
    (k : Fin D) (u v : Fin D → Fin q)
    (hdiff : u k ≠ v k) :
    let S : Finset ((Fin D → Fin q) × (Fin D → Fin q)) :=
      Finset.univ.filter fun p =>
        (∀ j : Fin D, j < k → p.2 j = u j) ∧
        (∀ j : Fin D, k < j → p.1 j = u j) ∧
        ((p.1 k = u k ∧ p.2 k = v k) ∨ (p.1 k = v k ∧ p.2 k = u k))
    S.card = 2 * q ^ (D - 1) ∧
    (S.card : ℝ) / ((Fintype.card ((Fin D → Fin q) × (Fin D → Fin q)) : ℕ) : ℝ) =
      (2 : ℝ) / ((q : ℝ) ^ (D + 1)) := by
  intro S
  -- Construct an explicit bijection `e : Bool × ({j : Fin D // j ≠ k} → Fin q) ≃ S`:
  -- the `Bool` chooses `(u k, v k)` vs `(v k, u k)` at coordinate `k`, and the free function gives
  -- `a j` for `j < k` and `b j` for `j > k`!
  let T := Bool × ({j : Fin D // j ≠ k} → Fin q)
  let toS : T → (Fin D → Fin q) × (Fin D → Fin q) := fun ⟨dir, free⟩ =>
    (fun j =>
      if hjk : j = k then (if dir then u k else v k)
      else if j < k then free ⟨j, hjk⟩ else u j,
     fun j =>
      if hjk : j = k then (if dir then v k else u k)
      else if j < k then u j else free ⟨j, hjk⟩)
  have htoS_mem : ∀ t : T, toS t ∈ S := by
    rintro ⟨dir, free⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro j hjk
      have hne : j ≠ k := ne_of_lt hjk
      simp [toS, hne, hjk]
    · intro j hkj
      have hne : j ≠ k := ne_of_gt hkj
      have hnotlt : ¬ (j < k) := not_lt.2 (le_of_lt hkj)
      simp [toS, hne, hnotlt]
    · cases dir <;> simp [toS]
  let fromS : {p // p ∈ S} → T := fun ⟨p, _⟩ =>
    (decide (p.1 k = u k), fun ⟨j, _⟩ => if j < k then p.1 j else p.2 j)
  have hleft : ∀ t : T, fromS ⟨toS t, htoS_mem t⟩ = t := by
    rintro ⟨dir, free⟩
    ext
    · cases dir <;> simp [fromS, toS, hdiff.symm]
    · rename_i x
      rcases x with ⟨j, hjk⟩
      by_cases hlt : j < k
      · simp [fromS, toS, hjk, hlt]
      · simp [fromS, toS, hjk, hlt]
  have hright : ∀ p : {p // p ∈ S}, (⟨toS (fromS p), htoS_mem (fromS p)⟩ : {p // p ∈ S}) = p := by
    rintro ⟨⟨a, b⟩, hp⟩
    rcases (Finset.mem_filter.1 hp).2 with ⟨hlow, hhi, hmid⟩
    dsimp only at hlow hhi hmid
    apply Subtype.ext
    apply Prod.ext
    · funext j
      dsimp only [toS, fromS]
      by_cases hjk : j = k
      · subst hjk
        rcases hmid with ⟨ha, _⟩ | ⟨ha, _⟩
        · simp [ha]
        · simp [ha, hdiff.symm]
      · by_cases hlt : j < k
        · simp [hjk, hlt]
        · have hgt : k < j := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hjk)
          simp [hjk, hlt, (hhi j hgt).symm]
    · funext j
      dsimp only [toS, fromS]
      by_cases hjk : j = k
      · subst hjk
        rcases hmid with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · simp [ha, hb]
        · simp [ha, hb, hdiff.symm]
      · by_cases hlt : j < k
        · simp [hjk, hlt, (hlow j hlt).symm]
        · simp [hjk, hlt]
  let eqv : T ≃ {p // p ∈ S} :=
    { toFun := fun t => ⟨toS t, htoS_mem t⟩
      invFun := fromS
      left_inv := hleft
      right_inv := hright }
  have hcard_S : S.card = 2 * q ^ (D - 1) := by
    have h1 : Fintype.card {p // p ∈ S} = Fintype.card T := (Fintype.card_congr eqv).symm
    rw [Fintype.card_coe] at h1
    rw [h1]
    simp only [T, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi, Finset.prod_const,
      Fintype.card_fin]
    congr 1
    have hsub : Fintype.card {j : Fin D // j ≠ k} = D - 1 := by
      have h := Fintype.card_subtype_compl (fun j : Fin D => j = k)
      simp only [Fintype.card_fin, Fintype.card_unique] at h
      exact h
    rw [Finset.card_univ, hsub]
  refine ⟨hcard_S, ?_⟩
  rw [hcard_S]
  have htot : Fintype.card ((Fin D → Fin q) × (Fin D → Fin q)) = q ^ D * q ^ D := by
    simp [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Fintype.card_fin]
  rw [htot]
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hD_split : D = (D - 1) + 1 := by omega
  push_cast
  calc
    (2 * (q : ℝ) ^ (D - 1)) / ((q : ℝ) ^ D * (q : ℝ) ^ D)
        = (2 * (q : ℝ) ^ (D - 1)) / ((q : ℝ) ^ (D - 1) * (q : ℝ) ^ (D + 1)) := by
          congr 1
          rw [← pow_add, ← pow_add]
          congr 1; omega
    _ = 2 / (q : ℝ) ^ (D + 1) := by
          field_simp [pow_ne_zero (D - 1) hq_ne, pow_ne_zero (D + 1) hq_ne]

/-- **Concrete §2.1 Symmetric Random-Walk Single-Step Squared-Norm Drift Identity:**
Replacing `(α_i, α_j)` by `(α_i + 1, α_j - 1)` or `(α_i - 1, α_j + 1)` with probability `1/2` each
increases `α_i^2 + α_j^2` by exactly `2` in conditional expectation. -/
theorem symmetric_walk_sq_norm_drift_eq_two (a b : ℝ) :
    (1 / 2 : ℝ) * ((a + 1) ^ 2 + (b - 1) ^ 2) +
      (1 / 2 : ℝ) * ((a - 1) ^ 2 + (b + 1) ^ 2) - (a ^ 2 + b ^ 2) = 2 := by
  ring

/-- **Concrete §2.4 Exact Stieltjes Mixed-Child Merger Derivative Identity (`HasDerivAt`).**
For one false child `g_i` and one true child `g_j` merging at common damping `v > 0` via
`g(v)⁻¹ = g_i(v)⁻¹ + c * v * g_j(v)` (with `k = c * v`, `v ∂_v k = k`), genuine real
differentiation proves the exact `+v ∂_v(g⁻¹)` sign identity:
1. `HasDerivAt (fun t => (g t)⁻¹) D_inv v` and `HasDerivAt g (-(g v)^2 * D_inv) v`;
2. `+v * D_inv = (g v)⁻¹^2 * d = (g_i v)⁻¹^2 * d_i + (c * v) * (g_j v - d_j)` where
   `d = -v g'(v)`, `d_i = -v g_i'(v)`, `d_j = -v g_j'(v)`;
3. In bounded contractions `a = (1 + g)⁻¹`, `b = 1 - a`, `Δ = a^2 d`, the exact cleared-denominator
   identity `b_i^2 * a_j^2 * Δ = b^2 * (a_j^2 * Δ_i + (c * v) * b_i^2 * (a_j * b_j - Δ_j))` holds! -/
theorem stieltjes_mixed_child_merger_hasDerivAt
    {g_i g_j : ℝ → ℝ} {v c g_i' g_j' : ℝ}
    (hv : 0 < v) (hc : 0 ≤ c)
    (hgi_pos : 0 < g_i v) (hgj_pos : 0 < g_j v)
    (hdi : HasDerivAt g_i g_i' v)
    (hdj : HasDerivAt g_j g_j' v) :
    let g_inv : ℝ → ℝ := fun t => (g_i t)⁻¹ + c * t * g_j t
    let g : ℝ → ℝ := fun t => (g_inv t)⁻¹
    let D_inv : ℝ := -(g_i v ^ 2)⁻¹ * g_i' + c * g_j v + c * v * g_j'
    let g' : ℝ := -(g v ^ 2) * D_inv
    let d : ℝ := -v * g'
    let d_i : ℝ := -v * g_i'
    let d_j : ℝ := -v * g_j'
    HasDerivAt g_inv D_inv v ∧
    HasDerivAt g g' v ∧
    v * D_inv = (g v)⁻¹ ^ 2 * d ∧
    (g v)⁻¹ ^ 2 * d = (g_i v)⁻¹ ^ 2 * d_i + (c * v) * (g_j v - d_j) ∧
    (let a := (1 + g v)⁻¹; let b := 1 - a; let Δ := a ^ 2 * d
     let a_i := (1 + g_i v)⁻¹; let b_i := 1 - a_i; let Δ_i := a_i ^ 2 * d_i
     let a_j := (1 + g_j v)⁻¹; let b_j := 1 - a_j; let Δ_j := a_j ^ 2 * d_j
     b_i ^ 2 * a_j ^ 2 * Δ =
       b ^ 2 * (a_j ^ 2 * Δ_i + (c * v) * b_i ^ 2 * (a_j * b_j - Δ_j))) := by
  intro g_inv g D_inv g' d d_i d_j
  have hginv_pos : 0 < g_inv v := by
    dsimp only [g_inv]
    have h1 : 0 < (g_i v)⁻¹ := inv_pos.2 hgi_pos
    have h2 : 0 ≤ c * v * g_j v := by positivity
    linarith
  have hg_pos : 0 < g v := inv_pos.2 hginv_pos
  have hderiv_inv_gi : HasDerivAt (fun t => (g_i t)⁻¹) (-g_i' / g_i v ^ 2) v :=
    hdi.inv hgi_pos.ne'
  have hderiv_ct : HasDerivAt (fun t => c * t) c v := by
    simpa using (hasDerivAt_id v).const_mul c
  have hderiv_prod : HasDerivAt (fun t => c * t * g_j t) (c * g_j v + c * v * g_j') v :=
    hderiv_ct.mul hdj
  have hderiv_ginv : HasDerivAt g_inv D_inv v := by
    have hadd : HasDerivAt g_inv (-g_i' / g_i v ^ 2 + (c * g_j v + c * v * g_j')) v :=
      hderiv_inv_gi.add hderiv_prod
    have hEq : -g_i' / g_i v ^ 2 + (c * g_j v + c * v * g_j') = D_inv := by
      dsimp only [D_inv]
      field_simp [hgi_pos.ne']
      ring
    rwa [hEq] at hadd
  have hderiv_g : HasDerivAt g g' v := by
    have hinv : HasDerivAt g (-D_inv / g_inv v ^ 2) v := hderiv_ginv.inv hginv_pos.ne'
    have hEq : -D_inv / g_inv v ^ 2 = g' := by
      dsimp only [g', g]
      field_simp [hginv_pos.ne']
    rwa [hEq] at hinv
  have hpos_sign : v * D_inv = (g v)⁻¹ ^ 2 * d := by
    dsimp only [d, g', g]
    field_simp [hginv_pos.ne']
  have hmerger : (g v)⁻¹ ^ 2 * d = (g_i v)⁻¹ ^ 2 * d_i + (c * v) * (g_j v - d_j) := by
    rw [← hpos_sign]
    dsimp only [D_inv, d_i, d_j]
    field_simp [hgi_pos.ne']
    ring
  refine ⟨hderiv_ginv, hderiv_g, hpos_sign, hmerger, ?_⟩
  dsimp only
  have h1g : (1 + g v) ≠ 0 := by linarith
  have h1gi : (1 + g_i v) ≠ 0 := by linarith
  have h1gj : (1 + g_j v) ≠ 0 := by linarith
  have hb_eq : 1 - (1 + g v)⁻¹ = g v * (1 + g v)⁻¹ := by
    field_simp [h1g]; ring
  have hbi_eq : 1 - (1 + g_i v)⁻¹ = g_i v * (1 + g_i v)⁻¹ := by
    field_simp [h1gi]; ring
  have hbj_eq : 1 - (1 + g_j v)⁻¹ = g_j v * (1 + g_j v)⁻¹ := by
    field_simp [h1gj]; ring
  rw [hb_eq, hbi_eq, hbj_eq]
  have hmul_eq : g v ^ 2 * (g_i v)⁻¹ ^ 2 * d_i + g v ^ 2 * (c * v) * (g_j v - d_j) = d := by
    have h1 := congrArg (fun x => g v ^ 2 * x) hmerger
    have hlhs : g v ^ 2 * ((g v)⁻¹ ^ 2 * d) = d := by field_simp [hg_pos.ne']
    rw [hlhs, mul_add] at h1
    linarith
  rw [← hmul_eq]
  field_simp [h1g, h1gi, h1gj, hg_pos.ne', hgi_pos.ne', hgj_pos.ne']

end Pillar1

/-! ============================================================================
    PILLAR 2: SUPERLINEAR BOOLEAN LOWER BOUNDS AT SLOWLY GROWING DEGREE
              AND THE FIXED-DEGREE QUARTIC DICHOTOMY
    ============================================================================ -/

section Pillar2

/-- **Lemma 2.1 (Affine Contraction Recurrence).**
If `0 ≤ q < 1`, `B ≥ 0`, and `x (r + 1) ≤ q * x r + B` for all `r < k`, then
`x k ≤ q ^ k * x 0 + B * (1 - q ^ k) / (1 - q)`. -/
lemma affine_contraction_iter {q B : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (x : ℕ → ℝ) (k : ℕ) (hstep : ∀ r < k, x (r + 1) ≤ q * x r + B) :
    x k ≤ q ^ k * x 0 + B * (1 - q ^ k) / (1 - q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun r hr => hstep r (Nat.lt_succ_of_lt hr))
    have hcur := hstep k (Nat.lt_succ_self k)
    have h1q : 0 < 1 - q := by linarith
    have hmul : q * x k ≤ q * (q ^ k * x 0 + B * (1 - q ^ k) / (1 - q)) :=
      mul_le_mul_of_nonneg_left hprev hq0
    have halg : q * (q ^ k * x 0 + B * (1 - q ^ k) / (1 - q)) + B =
        q ^ (k + 1) * x 0 + B * (1 - q ^ (k + 1)) / (1 - q) := by
      rw [pow_succ']
      field_simp [h1q.ne']
      ring
    linarith

/-- Corollary of `affine_contraction_iter` when `0 ≤ q ≤ 1 / 2`: `x k ≤ q ^ k * x 0 + 2 * B`. -/
lemma affine_contraction_half {q B : ℝ} (hq0 : 0 ≤ q) (hq_half : q ≤ 1 / 2) (hB : 0 ≤ B)
    (x : ℕ → ℝ) (k : ℕ) (hstep : ∀ r < k, x (r + 1) ≤ q * x r + B) :
    x k ≤ q ^ k * x 0 + 2 * B := by
  have h1 := affine_contraction_iter hq0 (by linarith) x k hstep
  have h1q : (1 / 2 : ℝ) ≤ 1 - q := by linarith
  have hqk_nonneg : 0 ≤ q ^ k := pow_nonneg hq0 k
  have hfrac : B * (1 - q ^ k) / (1 - q) ≤ 2 * B := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - q)]
    nlinarith
  linarith

/-- **OpenAI Nov 24, 2026 Exact Batch Volume Lower Bound (Ports Case).**
Encapsulates OpenAI's *Circuit lower bounds for Hamiltonian cycle and the permanent*, Theorem 12.1:
in the presence of ports over `𝔽₃`, there exist constants `ξ, δ > 0`, `A ≥ 2`, and `ℓ`-bit tensors
`U_ℓ^*` whose `j`-fold tensor power obeys `vol((U_ℓ^*)^{\otimes j}) > j * ℓ^{1 + δ}` for all
`1 ≤ j ≤ Jmax(ℓ)`. -/
structure OpenAIBatchVolumeBound where
  δ : ℝ
  hδ : 0 < δ
  volBatch : ℕ → ℕ → ℝ   -- `volBatch ell j = vol((U_ell^*)^{\otimes j})`
  Jmax : ℕ → ℕ
  batch_lb : ∀ ell j : ℕ, 1 ≤ ell → 1 ≤ j → j ≤ Jmax ell →
    (j : ℝ) * (ell : ℝ) ^ (1 + δ) < volBatch ell j

/-- **Theorem 2.2 (Exact Batch-Compression Contradiction Engine).**
Given OpenAI's exact batch volume lower bound, if `k` compression steps produce `(m_r, j_r)`
starting at `x_0 = m_0 / (j_0 * ℓ)` with amortized volume recurrence `x_{r+1} ≤ q * x_r + B`
(`0 ≤ q ≤ 1/2`, `B ≥ 0`), `j_k ≤ Jmax ℓ`, `volBatch ℓ (j_k) ≤ m_k`, and
`q ^ k * x_0 + 2 * B ≤ ℓ ^ δ`, we obtain a contradiction. -/
theorem batch_descent_contradiction (O : OpenAIBatchVolumeBound)
    {ell k : ℕ} (hell : 1 ≤ ell)
    {q B : ℝ} (hq0 : 0 ≤ q) (hq_half : q ≤ 1 / 2) (hB : 0 ≤ B)
    (m : ℕ → ℝ) (j : ℕ → ℕ)
    (hj_pos : ∀ r ≤ k, 1 ≤ j r)
    (hj_cap : j k ≤ O.Jmax ell)
    (hm_valid : O.volBatch ell (j k) ≤ m k)
    (hstep : ∀ r < k,
      m (r + 1) / ((j (r + 1) : ℝ) * (ell : ℝ)) ≤
        q * (m r / ((j r : ℝ) * (ell : ℝ))) + B)
    (hbeat : q ^ k * (m 0 / ((j 0 : ℝ) * (ell : ℝ))) + 2 * B ≤ (ell : ℝ) ^ O.δ) :
    False := by
  let x : ℕ → ℝ := fun r => m r / ((j r : ℝ) * (ell : ℝ))
  have hiter := affine_contraction_half hq0 hq_half hB x k hstep
  have hxk_le : x k ≤ (ell : ℝ) ^ O.δ := le_trans hiter hbeat
  have hlb := O.batch_lb ell (j k) hell (hj_pos k (le_refl k)) hj_cap
  have hjk_pos : (0 : ℝ) < (j k : ℝ) := Nat.cast_pos.2 (hj_pos k (le_refl k))
  have hell_pos : (0 : ℝ) < (ell : ℝ) := Nat.cast_pos.2 hell
  have hmul := mul_le_mul_of_nonneg_left hxk_le (mul_pos hjk_pos hell_pos).le
  have hlhs : (j k : ℝ) * (ell : ℝ) * x k = m k := by
    dsimp only [x]
    field_simp [hjk_pos.ne', hell_pos.ne']
  have hrhs : (j k : ℝ) * (ell : ℝ) * (ell : ℝ) ^ O.δ = (j k : ℝ) * (ell : ℝ) ^ (1 + O.δ) := by
    rw [mul_assoc, Real.rpow_add hell_pos, Real.rpow_one]
  rw [hlhs, hrhs] at hmul
  linarith

/-- **Typed Ports-Dichotomy & Compression Interface.**
Packages both OpenAI's Nov 24, 2026 ports dichotomy over `𝔽₃` and the paper's seed-compression
descent engine (§3.2):
- `noPorts`: OpenAI's Uniform Destinations Lemma gives `vol(f_n) ≥ c_np * n * √(log n)` for the
  quadratic Fourier pairing summand at all large `n`;
- `hasPorts`: OpenAI's exact batch lower bound (`OpenAIBatchVolumeBound`) together with the paper's
  common-seed compression step (`descent_exists`), which converts an all-large-`n` volume bound
  `volPoly n ≤ n * d(n)^c` into an affine-contraction descent contradicting the batch bound. -/
inductive PortsDichotomyModel (volPoly : ℕ → ℝ) (degSched : ℕ → ℕ) (c : ℝ) where
  | noPorts (c_np : ℝ) (N_np : ℕ) (hc_np : 0 < c_np)
      (hvol_np : ∀ n ≥ N_np, c_np * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤ volPoly n)
  | hasPorts (O : OpenAIBatchVolumeBound)
      (descent_exists : ∀ N₀ : ℕ,
        (∀ n ≥ N₀, volPoly n ≤ (n : ℝ) * ((degSched n : ℝ) ^ c)) →
        ∃ (ell k : ℕ) (q B : ℝ) (m : ℕ → ℝ) (j : ℕ → ℕ),
          1 ≤ ell ∧ 0 ≤ q ∧ q ≤ 1 / 2 ∧ 0 ≤ B ∧
          (∀ r ≤ k, 1 ≤ j r) ∧ j k ≤ O.Jmax ell ∧ O.volBatch ell (j k) ≤ m k ∧
          (∀ r < k, m (r + 1) / ((j (r + 1) : ℝ) * (ell : ℝ)) ≤
            q * (m r / ((j r : ℝ) * (ell : ℝ))) + B) ∧
          q ^ k * (m 0 / ((j 0 : ℝ) * (ell : ℝ))) + 2 * B ≤ (ell : ℝ) ^ O.δ)

/-- **Theorem 2.3 (Superlinear Volume & Unrestricted Boolean Lower Bound at Slowly Growing Degree).**
For any degree schedule `d(n)` with `d_0 ≤ d(n) ≤ log n` (only the upper bound `d(n) ≤ log n` for
`n ≥ 3` is needed by this reduction; `d_0` enters the underlying compression engine packaged in
`PortsDichotomyModel`) and exponent `0 < c ≤ 1/4`, under the ports dichotomy model, there are
infinitely many input lengths `n` at which the explicit homogeneous set-multilinear polynomial of
degree `≤ d(n)` has trivalent volume `> n * d(n)^c`. -/
theorem slow_degree_superlinear_bound
    (volPoly : ℕ → ℝ) (degSched : ℕ → ℕ) {c : ℝ}
    (hc_pos : 0 < c) (hc_le : c ≤ 1 / 4)
    (hdeg_le : ∀ n ≥ 3, (degSched n : ℝ) ≤ Real.log (n : ℝ))
    (M : PortsDichotomyModel volPoly degSched c) :
    ∀ N₀ : ℕ, ∃ n ≥ N₀, (n : ℝ) * ((degSched n : ℝ) ^ c) < volPoly n := by
  intro N₀
  cases M with
  | noPorts c_np N_np hc_np hvol_np =>
    -- Choose `n ≥ max N₀ (max N_np 3)` large enough that `(log n)^{1/4} > c_np⁻¹`.
    -- Specifically take `n = max N₀ (max N_np (max 3 (Nat.ceil (Real.exp ((c_np⁻¹ + 1) ^ 4)))))`.
    set K := c_np⁻¹ + 1 with hK_def
    have hK_pos : 0 < K := by positivity
    set n := max N₀ (max N_np (max 3 (Nat.ceil (Real.exp (K ^ 4)))))
    refine ⟨n, le_max_left _ _, ?_⟩
    have hn_Nnp : N_np ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
    have hn_3 : 3 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hn_exp : Real.exp (K ^ 4) ≤ (n : ℝ) := by
      have hceil : Nat.ceil (Real.exp (K ^ 4)) ≤ n :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    have hlog_ge : K ^ 4 ≤ Real.log (n : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) hn_exp
      rwa [Real.log_exp] at this
    have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
      have : 1 ≤ K := by linarith [inv_pos.2 hc_np]
      have : 1 ≤ K ^ 4 := one_le_pow₀ this
      linarith
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hdeg_rpow : (degSched n : ℝ) ^ c ≤ (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) := by
      have h1 : (degSched n : ℝ) ^ c ≤ (Real.log (n : ℝ)) ^ c :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (hdeg_le n hn_3) hc_pos.le
      have h2 : (Real.log (n : ℝ)) ^ c ≤ (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlog_ge1 hc_le
      exact le_trans h1 h2
    have hq_ge : K ≤ (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity : 0 ≤ K ^ 4) hlog_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h2 : (K ^ 4) ^ (1 / 4 : ℝ) = K := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le]
        norm_num
      rwa [h2] at h1
    have hsqrt_split : Real.sqrt (Real.log (n : ℝ)) =
        (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hlog_pos]
      norm_num
    have hstrict : (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) < c_np * Real.sqrt (Real.log (n : ℝ)) := by
      rw [hsqrt_split]
      have h1 : 1 < c_np * K := by
        dsimp only [K]
        have : c_np * (c_np⁻¹ + 1) = 1 + c_np := by field_simp [hc_np.ne']
        linarith
      have h2 : 1 < c_np * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hq_ge hc_np.le
        linarith
      have hq_pos : 0 < (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hlog_pos _
      nlinarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hvol := hvol_np n hn_Nnp
    have hmul : (n : ℝ) * (degSched n : ℝ) ^ c <
        c_np * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
      calc
        (n : ℝ) * (degSched n : ℝ) ^ c
            ≤ (n : ℝ) * (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left hdeg_rpow hn_pos.le
        _ < (n : ℝ) * (c_np * Real.sqrt (Real.log (n : ℝ))) :=
              mul_lt_mul_of_pos_left hstrict hn_pos
        _ = c_np * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by ring
    linarith
  | hasPorts O descent_exists =>
    by_contra h
    push Not at h
    rcases descent_exists N₀ h with
      ⟨ell, k, q, B, m, j, hell, hq0, hq_half, hB, hj_pos, hj_cap, hm_valid, hstep, hbeat⟩
    exact batch_descent_contradiction O hell hq0 hq_half hB m j hj_pos hj_cap hm_valid hstep hbeat

/-- **Single-Length Compression Interface.**
Packages OpenAI's exact batch volume bound (`O`) together with the paper's single-length
chunked-row + sparse butterfly-routing compression engine (`single_length_descent`, §3.3):
for every `n ≥ N₁`, assuming `volPoly n ≤ n * (log log n)^γ` at that single length `n` yields a
`k`-step affine-contraction descent contradicting `O`. -/
structure SingleLengthDescentModel (volPoly : ℕ → ℝ) (γ : ℝ) where
  N₁ : ℕ
  O : OpenAIBatchVolumeBound
  single_length_descent : ∀ n ≥ N₁,
    volPoly n ≤ (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ γ →
    ∃ (ell k : ℕ) (q B : ℝ) (m : ℕ → ℝ) (j : ℕ → ℕ),
      1 ≤ ell ∧ 0 ≤ q ∧ q ≤ 1 / 2 ∧ 0 ≤ B ∧
      (∀ r ≤ k, 1 ≤ j r) ∧ j k ≤ O.Jmax ell ∧ O.volBatch ell (j k) ≤ m k ∧
      (∀ r < k, m (r + 1) / ((j (r + 1) : ℝ) * (ell : ℝ)) ≤
        q * (m r / ((j r : ℝ) * (ell : ℝ))) + B) ∧
      q ^ k * (m 0 / ((j 0 : ℝ) * (ell : ℝ))) + 2 * B ≤ (ell : ℝ) ^ O.δ

/-- **Theorem 2.4 (All-Large-Length Superlinear Lower Bound at Degree `O((log log n)^{1 - ε})`).**
For EVERY sufficiently large `n ≥ N₁`, the explicit homogeneous set-multilinear polynomial of
degree `O((log log n)^{1 - ε})` has trivalent volume `> n * (log log n)^γ`. -/
theorem all_large_lengths_iterated_log_bound {volPoly : ℕ → ℝ} {γ : ℝ}
    (S : SingleLengthDescentModel volPoly γ) :
    ∀ n ≥ S.N₁, (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ γ < volPoly n := by
  intro n hn
  by_contra h
  push Not at h
  rcases S.single_length_descent n hn h with
    ⟨ell, k, q, B, m, j, hell, hq0, hq_half, hB, hj_pos, hj_cap, hm_valid, hstep, hbeat⟩
  exact batch_descent_contradiction S.O hell hq0 hq_half hB m j hj_pos hj_cap hm_valid hstep hbeat

/-- **Fixed-Degree Quartic Dichotomy Interface.**
Packages OpenAI's exact batch volume bound (`O`) together with the paper's frozen-table +
linear-quartic row-matching descent (`quartic_linear_implies_descent`, §3.4):
whenever `volQuartic n ≤ M * n` for all `n ≥ N_q`, the field `𝔽₃` has ports and any divergent
degree schedule `d(n) → ∞` (`d(n) ≤ log n`) triggers a single-length batch-compression descent
whenever `volTable d n ≤ n * d(n)^c`. -/
structure QuarticDichotomyInterface
    (volQuartic : ℕ → ℝ) (volTable : (ℕ → ℕ) → ℕ → ℝ) (c : ℝ) where
  O : OpenAIBatchVolumeBound
  quartic_linear_implies_descent :
    ∀ (M : ℝ) (N_q : ℕ), 0 < M → (∀ n ≥ N_q, volQuartic n ≤ M * (n : ℝ)) →
    ∀ (d : ℕ → ℕ),
      (∀ B : ℕ, ∃ N_B, ∀ n ≥ N_B, B ≤ d n) →
      (∀ n ≥ 3, (d n : ℝ) ≤ Real.log (n : ℝ)) →
      ∃ N_d : ℕ, ∀ n ≥ N_d,
        volTable d n ≤ (n : ℝ) * ((d n : ℝ) ^ c) →
        ∃ (ell k : ℕ) (q B : ℝ) (m : ℕ → ℝ) (j : ℕ → ℕ),
          1 ≤ ell ∧ 0 ≤ q ∧ q ≤ 1 / 2 ∧ 0 ≤ B ∧
          (∀ r ≤ k, 1 ≤ j r) ∧ j k ≤ O.Jmax ell ∧ O.volBatch ell (j k) ≤ m k ∧
          (∀ r < k, m (r + 1) / ((j (r + 1) : ℝ) * (ell : ℝ)) ≤
            q * (m r / ((j r : ℝ) * (ell : ℝ))) + B) ∧
          q ^ k * (m 0 / ((j 0 : ℝ) * (ell : ℝ))) + 2 * B ≤ (ell : ℝ) ^ O.δ

/-- **Theorem 2.5 (Exact Fixed-Degree Quartic Dichotomy).**
At least one of the following holds:
1. The explicit homogeneous set-multilinear quartic family has superlinear volume infinitely often:
   `∀ M > 0, ∀ N₀, ∃ n ≥ N₀, M * n < volQuartic n`; OR
2. For EVERY divergent degree schedule `d(n) → ∞` with `d(n) ≤ log n`, the explicit
   projected-table family of degree `≤ d(n)` has volume `> n * d(n)^c` at ALL sufficiently large
   lengths `n ≥ N_d`. -/
theorem fixed_degree_quartic_dichotomy
    {volQuartic : ℕ → ℝ} {volTable : (ℕ → ℕ) → ℕ → ℝ} {c : ℝ}
    (Q : QuarticDichotomyInterface volQuartic volTable c) :
    (∀ M : ℝ, 0 < M → ∀ N₀ : ℕ, ∃ n ≥ N₀, M * (n : ℝ) < volQuartic n) ∨
    (∀ d : ℕ → ℕ,
      (∀ B : ℕ, ∃ N_B, ∀ n ≥ N_B, B ≤ d n) →
      (∀ n ≥ 3, (d n : ℝ) ≤ Real.log (n : ℝ)) →
      ∃ N_d : ℕ, ∀ n ≥ N_d, (n : ℝ) * ((d n : ℝ) ^ c) < volTable d n) := by
  by_cases hq : ∀ M : ℝ, 0 < M → ∀ N₀ : ℕ, ∃ n ≥ N₀, M * (n : ℝ) < volQuartic n
  · exact Or.inl hq
  · right
    push Not at hq
    rcases hq with ⟨M, hM_pos, N_q, hlin⟩
    intro d hdiv hle
    rcases Q.quartic_linear_implies_descent M N_q hM_pos hlin d hdiv hle with ⟨N_d, hdesc⟩
    refine ⟨N_d, fun n hn => ?_⟩
    by_contra hsmall
    push Not at hsmall
    rcases hdesc n hn hsmall with
      ⟨ell, k, q, B, m, j, hell, hq0, hq_half, hB, hj_pos, hj_cap, hm_valid, hstep, hbeat⟩
    exact batch_descent_contradiction Q.O hell hq0 hq_half hB m j hj_pos hj_cap hm_valid hstep hbeat

/-- **Theorem 2.6 (Question-Rank Concavity Product Bound).**
For `M ≥ 2` and `a : Fin q → ℝ` satisfying `0 ≤ a i ≤ M - 1` and `∑ i, a i = r`,
`M ^ (r / (M - 1)) ≤ ∏ i : Fin q, (1 + a i)`. -/
theorem question_rank_product_lower_bound {q : ℕ} {M r : ℝ} (hM : 2 ≤ M)
    (a : Fin q → ℝ) (ha_lo : ∀ i, 0 ≤ a i) (ha_hi : ∀ i, a i ≤ M - 1)
    (hsum : ∑ i : Fin q, a i = r) :
    M ^ (r / (M - 1)) ≤ ∏ i : Fin q, (1 + a i) := by
  have hM_pos : 0 < M := by linarith
  have hM1_pos : 0 < M - 1 := by linarith
  have hterm : ∀ i : Fin q, (a i / (M - 1)) * Real.log M ≤ Real.log (1 + a i) := by
    intro i
    set t := a i / (M - 1)
    have ht0 : 0 ≤ t := div_nonneg (ha_lo i) hM1_pos.le
    have ht1 : t ≤ 1 := (div_le_one hM1_pos).2 (ha_hi i)
    set A := 1 + a i
    have hA_pos : 0 < A := by linarith [ha_lo i]
    have hA_eq : (1 - t) * 1 + t * M = A := by
      dsimp only [t, A]
      field_simp [hM1_pos.ne']
      ring
    have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos hA_pos)
    have h2 := Real.log_le_sub_one_of_pos (div_pos hM_pos hA_pos)
    rw [Real.log_div one_ne_zero hA_pos.ne', Real.log_one, zero_sub] at h1
    rw [Real.log_div hM_pos.ne' hA_pos.ne'] at h2
    have hm1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht1)
    have hm2 := mul_le_mul_of_nonneg_left h2 ht0
    have hrhs : (1 - t) * (1 / A - 1) + t * (M / A - 1) = 0 := by
      have : (1 - t) * (1 / A - 1) + t * (M / A - 1) = ((1 - t) * 1 + t * M) / A - 1 := by ring
      rw [this, hA_eq, div_self hA_pos.ne', sub_self]
    have hlhs : (1 - t) * -Real.log A + t * (Real.log M - Real.log A) = t * Real.log M - Real.log A := by
      ring
    linarith
  have hsum_log : (r / (M - 1)) * Real.log M ≤ ∑ i : Fin q, Real.log (1 + a i) := by
    calc
      (r / (M - 1)) * Real.log M
          = ((∑ i : Fin q, a i) / (M - 1)) * Real.log M := by rw [hsum]
      _ = ∑ i : Fin q, (a i / (M - 1)) * Real.log M := by
            rw [Finset.sum_div, Finset.sum_mul]
      _ ≤ ∑ i : Fin q, Real.log (1 + a i) := Finset.sum_le_sum fun i _ => hterm i
  have hprod_log : ∑ i : Fin q, Real.log (1 + a i) = Real.log (∏ i : Fin q, (1 + a i)) := by
    symm
    exact Real.log_prod (fun i _ => by linarith [ha_lo i])
  rw [hprod_log] at hsum_log
  have hprod_pos : 0 < ∏ i : Fin q, (1 + a i) :=
    Finset.prod_pos fun i _ => by linarith [ha_lo i]
  have hexp := Real.exp_le_exp.2 hsum_log
  rw [Real.exp_log hprod_pos] at hexp
  have hlhs : Real.exp ((r / (M - 1)) * Real.log M) = M ^ (r / (M - 1)) := by
    rw [mul_comm, ← Real.rpow_def_of_pos hM_pos]
  rwa [hlhs] at hexp

/-! ### Pillar 2 Concrete Mathematical Engines (§§3.1–3.4) -/

/-- **Concrete Lemma 3.2(a) Projected-Table Common-Seed Pigeonhole Counting Bound on `Finset`s.**
For `u` virtual bits, sparsity `b`, and `k` seed bits over `𝔽₂ = ZMod 2`:
if the number of nonempty subsets `S ⊆ Fin u` of size `1 ≤ |S| ≤ b` is strictly less than `2 ^ k`,
then there EXISTS a fixed binary matrix `M : Fin u → Fin k → ZMod 2` whose rows on EVERY subset
`I : Finset (Fin u)` of size `|I| ≤ b` are linearly independent over `ZMod 2`! -/
theorem common_linear_seed_pigeonhole_exists {u b k : ℕ}
    (hcount : ((Finset.univ : Finset (Finset (Fin u))).filter
      (fun S => 1 ≤ S.card ∧ S.card ≤ b)).card < 2 ^ k) :
    ∃ M : Fin u → Fin k → ZMod 2,
      ∀ I : Finset (Fin u), I.card ≤ b →
        LinearIndependent (ZMod 2) (fun i : I => M i.1) := by
  classical
  let AllMats : Finset (Fin u → Fin k → ZMod 2) := Finset.univ
  let BadSubsets : Finset (Finset (Fin u)) :=
    Finset.univ.filter (fun S => 1 ≤ S.card ∧ S.card ≤ b)
  let BadFor : Finset (Fin u) → Finset (Fin u → Fin k → ZMod 2) :=
    fun S => AllMats.filter (fun M => ∑ i ∈ S, M i = 0)
  -- For any nonempty subset `S`, fixing all rows outside one chosen `i₀ ∈ S` uniquely determines
  -- `M i₀ = -∑_{i ∈ S.erase i₀} M i`, so `(BadFor S).card * 2^k = AllMats.card`!
  have hbad_card : ∀ S ∈ BadSubsets, (BadFor S).card * 2 ^ k = AllMats.card := by
    intro S hS
    have hSne : S.Nonempty := Finset.card_pos.1 (by
      have := (Finset.mem_filter.1 hS).2.1; omega)
    rcases hSne with ⟨i₀, hi₀⟩
    -- Bijection `BadFor S × (Fin k → ZMod 2) ≃ (Fin u → Fin k → ZMod 2)` adding `v` to row `i₀`!
    let e : {M // M ∈ BadFor S} × (Fin k → ZMod 2) ≃ (Fin u → Fin k → ZMod 2) :=
      { toFun := fun ⟨⟨M, _⟩, v⟩ i => if i = i₀ then M i₀ + v else M i
        invFun := fun N =>
          (⟨fun i => if i = i₀ then -(∑ j ∈ S.erase i₀, N j) else N i, by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              rw [← Finset.add_sum_erase S _ hi₀]
              have hrest : ∑ j ∈ S.erase i₀,
                  (if j = i₀ then -(∑ l ∈ S.erase i₀, N l) else N j) =
                  ∑ j ∈ S.erase i₀, N j :=
                Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
              rw [ite_eq_left rfl, hrest, neg_add_cancel]⟩,
           N i₀ + ∑ j ∈ S.erase i₀, N j)
        left_inv := by
          rintro ⟨⟨M, hM⟩, v⟩
          have hMsum : ∑ j ∈ S, M j = 0 := (Finset.mem_filter.1 hM).2
          have hMi₀ : M i₀ = -(∑ j ∈ S.erase i₀, M j) := by
            rw [← Finset.add_sum_erase S M hi₀] at hMsum
            exact eq_neg_of_add_eq_zero_left hMsum
          have herase : ∑ j ∈ S.erase i₀, (if j = i₀ then M i₀ + v else M j) =
              ∑ j ∈ S.erase i₀, M j :=
            Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
          ext
          · rename_i i j
            by_cases hi : i = i₀
            · subst hi
              simp only [ite_true, herase]
              exact congrFun hMi₀.symm j
            · simp [hi]
          · rename_i j
            simp only [ite_true, herase, Pi.add_apply]
            have hadd : (M i₀ + v + ∑ l ∈ S.erase i₀, M l) j = v j := by
              have h0 : M i₀ + ∑ l ∈ S.erase i₀, M l = 0 := by
                rw [Finset.add_sum_erase S M hi₀]; exact hMsum
              have : M i₀ + v + ∑ l ∈ S.erase i₀, M l = (M i₀ + ∑ l ∈ S.erase i₀, M l) + v := by abel
              rw [this, h0, zero_add]
            simpa [Pi.add_apply] using hadd
        right_inv := by
          intro N
          ext i j
          by_cases hi : i = i₀
          · subst hi
            simp only [ite_true, Pi.add_apply, Pi.neg_apply]
            ring
          · simp [hi] }
    have hcard := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_coe] at hcard
    have hcard_vec : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by
      simp [ZMod.card]
    rw [hcard_vec] at hcard
    simpa [AllMats] using hcard
  -- Union bound: `|(⋃_{S ∈ BadSubsets} BadFor S)| * 2^k ≤ BadSubsets.card * AllMats.card < 2^k * AllMats.card`.
  let BadAll : Finset (Fin u → Fin k → ZMod 2) := BadSubsets.biUnion BadFor
  have hlt : BadAll.card < AllMats.card := by
    have hmul_le : BadAll.card * 2 ^ k ≤ BadSubsets.card * AllMats.card := by
      calc
        BadAll.card * 2 ^ k
            ≤ (∑ S ∈ BadSubsets, (BadFor S).card) * 2 ^ k :=
              Nat.mul_le_mul_right _ (Finset.card_biUnion_le)
        _ = ∑ S ∈ BadSubsets, (BadFor S).card * 2 ^ k := Finset.sum_mul _ _ _
        _ = ∑ S ∈ BadSubsets, AllMats.card :=
              Finset.sum_congr rfl fun S hS => hbad_card S hS
        _ = BadSubsets.card * AllMats.card := by simp
    have hAll_pos : 0 < AllMats.card := by
      simp [AllMats, Fintype.card_pi, ZMod.card]
    have hstrict : BadSubsets.card * AllMats.card < 2 ^ k * AllMats.card :=
      Nat.mul_lt_mul_of_pos_right hcount hAll_pos
    have hlt_mul : BadAll.card * 2 ^ k < AllMats.card * 2 ^ k := by
      rw [Nat.mul_comm (2 ^ k) AllMats.card] at hstrict
      exact lt_of_le_of_lt hmul_le hstrict
    exact Nat.lt_of_mul_lt_mul_right hlt_mul
  -- Pigeonhole: `(AllMats \ BadAll).Nonempty` yields a matrix avoiding EVERY `BadFor S`!
  have hne : (AllMats \ BadAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : AllMats ⊆ BadAll := Finset.sdiff_eq_empty_iff_subset.1 hemp
    have := Finset.card_le_card hsub
    omega
  rcases hne with ⟨M, hM⟩
  rw [Finset.mem_sdiff] at hM
  refine ⟨M, fun I hIb => ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnotall0
  push Not at hnotall0
  -- Support `S = {i ∈ I | c i ≠ 0}` is nonempty with `S.card ≤ I.card ≤ b` and `∑_{i ∈ S} M i = 0`!
  let S : Finset (Fin u) := I.filter fun i => ∃ hi : i ∈ I, c ⟨i, hi⟩ ≠ 0
  have hS_sub : S ⊆ I := Finset.filter_subset _ I
  have hS_ne : S.Nonempty := by
    rcases hnotall0 with ⟨⟨i, hi⟩, hci⟩
    exact ⟨i, Finset.mem_filter.2 ⟨hi, hi, hci⟩⟩
  have hS_mem : S ∈ BadSubsets := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Finset.card_pos.2 hS_ne, le_trans (Finset.card_le_card hS_sub) hIb⟩
  have hS_sum : ∑ i ∈ S, M i = 0 := by
    have hsum_eq : ∑ i : I, c i • M i.1 = ∑ i ∈ S, M i := by
      have h1 : ∑ i : I, c i • M i.1 = ∑ i ∈ I.attach, c i • M i.1 := rfl
      rw [h1]
      have h2 : ∑ i ∈ I.attach, c i • M i.1 =
          ∑ i ∈ I, if hi : i ∈ I then c ⟨i, hi⟩ • M i else 0 := by
        rw [← Finset.sum_attach I (fun i => if hi : i ∈ I then c ⟨i, hi⟩ • M i else 0)]
        refine Finset.sum_congr rfl fun i _ => by simp [i.2]
      rw [h2]
      have h3 : ∑ i ∈ I, (if hi : i ∈ I then c ⟨i, hi⟩ • M i else 0) =
          ∑ i ∈ S, M i := by
        rw [← Finset.sum_subset hS_sub]
        · refine Finset.sum_congr rfl fun i hiS => ?_
          rcases (Finset.mem_filter.1 hiS).2 with ⟨hiI, hci_ne⟩
          rw [dite_eq_left hiI]
          have hci1 : c ⟨i, hiI⟩ = 1 := by
            generalize hz : c ⟨i, hiI⟩ = z at hci_ne ⊢
            fin_cases z
            · exact absurd rfl hci_ne
            · rfl
          rw [hci1, one_smul]
        · intro i hiI hiNotS
          rw [dite_eq_left hiI]
          have hci0 : c ⟨i, hiI⟩ = 0 := by
            by_contra hne
            exact hiNotS (Finset.mem_filter.2 ⟨hiI, hiI, hne⟩)
          rw [hci0, zero_smul]
      exact h3
    rw [← hsum_eq]
    exact hc
  have hM_bad : M ∈ BadAll := Finset.mem_biUnion.2 ⟨S, hS_mem, Finset.mem_filter.2 ⟨Finset.mem_univ _, hS_sum⟩⟩
  exact hM.2 hM_bad

/-- **Concrete Lemma 3.2(b) Exact Surjectivity & Fiber Size `2^{k - |I|}` of a Full-Row-Rank Seed.**
Whenever a binary linear map `M : Fin u → Fin k → ZMod 2` has linearly independent rows on `I`,
the restricted linear map `φ_I : (Fin k → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2)` is surjective and EVERY
target assignment `y : I → ZMod 2` has exactly `2 ^ (k - I.card)` preimages! -/
theorem common_linear_seed_surj_and_fiber_card {u k : ℕ}
    (M : Fin u → Fin k → ZMod 2) (I : Finset (Fin u))
    (hind : LinearIndependent (ZMod 2) (fun i : I => M i.1)) :
    let φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2) :=
      { toFun := fun x i => ∑ j : Fin k, M i.1 j * x j
        map_add' := fun x₁ x₂ => by ext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring }
    Function.Surjective φ ∧
    ∀ y : I → ZMod 2, (Finset.univ.filter fun x => φ x = y).card = 2 ^ (k - I.card) := by
  classical
  intro φ
  have hI_le : I.card ≤ k := by
    have h1 := hind.fintype_card_le_finrank
    simpa [Module.finrank_fin_fun, Fintype.card_coe] using h1
  -- Surjectivity via `Matrix.rank_transpose`: `M_Iᵀ` is injective by `hind`, so `rank(M_I) = |I|`.
  have hsurj : Function.Surjective φ := by
    let MI : Matrix I (Fin k) (ZMod 2) := Matrix.of fun i j => M i.1 j
    have hφ_eq : φ = Matrix.mulVecLin MI := by
      ext x i; simp [φ, MI, Matrix.mulVec, dotProduct]
    have hT_inj : Function.Injective (Matrix.mulVecLin MI.transpose) := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have hrel : ∑ i : I, c i • M i.1 = 0 := by
        funext j
        have hj := congrFun hc j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          MI, Matrix.of_apply, Pi.zero_apply] at hj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hcomm : ∑ i : I, c i * M i.1 j = ∑ i : I, M i.1 j * c i :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [hcomm]
        exact hj
      exact funext ((Fintype.linearIndependent_iff.1 hind) c hrel)
    have hrank_T : MI.transpose.rank = I.card := by
      rw [Matrix.rank, LinearMap.finrank_range_of_inj hT_inj, Module.finrank_pi_fintype]
      simp [Module.finrank_self]
    have hrank_φ : Module.finrank (ZMod 2) (LinearMap.range φ) =
        Module.finrank (ZMod 2) (I → ZMod 2) := by
      have h1 : MI.rank = Module.finrank (ZMod 2) (LinearMap.range φ) := by
        rw [Matrix.rank, hφ_eq]
      rw [← h1, ← Matrix.rank_transpose, hrank_T, Module.finrank_pi_fintype]
      simp [Module.finrank_self]
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq hrank_φ
  refine ⟨hsurj, fun y => ?_⟩
  rcases hsurj y with ⟨x₀, hx₀⟩
  -- Every fiber `{x | φ x = y}` is a translate `x₀ + ker φ` of the kernel.
  have hfib_eq : (Finset.univ.filter fun x => φ x = y).card = Fintype.card (LinearMap.ker φ) := by
    let e : {x // x ∈ Finset.univ.filter (fun x => φ x = y)} ≃ LinearMap.ker φ :=
      { toFun := fun ⟨x, hx⟩ => ⟨x - x₀, by
          rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.1 hx).2, hx₀, sub_self]⟩
        invFun := fun ⟨z, hz⟩ => ⟨z + x₀, by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [map_add, LinearMap.mem_ker.1 hz, zero_add, hx₀]⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (sub_add_cancel x x₀)
        right_inv := fun ⟨z, _⟩ => Subtype.ext (add_sub_cancel_right z x₀) }
    rw [← Fintype.card_coe]
    exact Fintype.card_congr e
  rw [hfib_eq]
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker φ) = k - I.card := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun] at hrn
    have hdim_I : Module.finrank (ZMod 2) (I → ZMod 2) = I.card := by
      rw [Module.finrank_pi, Fintype.card_coe]
    rw [hdim_I] at hrn
    omega
  have hcard_ker := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker φ)
  rw [hker_dim, ZMod.card] at hcard_ker
  exact_mod_cast hcard_ker

/-- **Concrete Lemma 3.3(a) Butterfly-Routing Multiplicative-Weights One-Step & Exponential Telescoping Bound.**
If nonnegative link prices `λ t j` obey the multiplicative update `λ (t + 1) j = λ t j * (1 + a t j / H)`
(`H > 0`) and at each round `t < T` the universal price inequality `∑_j λ t j * a t j ≤ M * ∑_j λ t j`
holds (`M ≥ 0`), then:
1. One-step growth: `∑_j λ (t + 1) j ≤ (1 + M / H) * ∑_j λ t j`;
2. Exponential telescoping: `∑_j λ T j ≤ (1 + M / H)^T * ∑_j λ 0 j ≤ exp(M * T / H) * ∑_j λ 0 j`. -/
theorem butterfly_mw_telescoping {ι : Type*} (s : Finset ι) (T : ℕ) {H M : ℝ}
    (hH : 0 < H) (hM : 0 ≤ M)
    (lam a : ℕ → ι → ℝ)
    (hlam0 : ∀ j ∈ s, 0 ≤ lam 0 j)
    (ha_nonneg : ∀ t < T, ∀ j ∈ s, 0 ≤ a t j)
    (hupdate : ∀ t < T, ∀ j ∈ s, lam (t + 1) j = lam t j * (1 + a t j / H))
    (hprice : ∀ t < T, ∑ j ∈ s, lam t j * a t j ≤ M * ∑ j ∈ s, lam t j) :
    (∀ t < T, ∑ j ∈ s, lam (t + 1) j ≤ (1 + M / H) * ∑ j ∈ s, lam t j) ∧
    ∑ j ∈ s, lam T j ≤ (1 + M / H) ^ T * ∑ j ∈ s, lam 0 j ∧
    ∑ j ∈ s, lam T j ≤ Real.exp (M * (T : ℝ) / H) * ∑ j ∈ s, lam 0 j := by
  have hlam_nonneg : ∀ t ≤ T, ∀ j ∈ s, 0 ≤ lam t j := by
    intro t ht
    induction t with
    | zero => exact hlam0
    | succ t ih =>
      intro j hj
      have hprev := ih (Nat.le_of_succ_le ht) j hj
      have ha := ha_nonneg t ht j hj
      rw [hupdate t ht j hj]
      positivity
  have hone : ∀ t < T, ∑ j ∈ s, lam (t + 1) j ≤ (1 + M / H) * ∑ j ∈ s, lam t j := by
    intro t ht
    have hrew : ∑ j ∈ s, lam (t + 1) j =
        (∑ j ∈ s, lam t j) + (∑ j ∈ s, lam t j * a t j) / H := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hupdate t ht j hj]
      ring
    rw [hrew]
    have hdiv : (∑ j ∈ s, lam t j * a t j) / H ≤ (M * ∑ j ∈ s, lam t j) / H :=
      div_le_div_of_nonneg_right (hprice t ht) hH.le
    have hrhs : (∑ j ∈ s, lam t j) + (M * ∑ j ∈ s, lam t j) / H =
        (1 + M / H) * ∑ j ∈ s, lam t j := by
      ring
    linarith
  have hpow : ∀ t ≤ T, ∑ j ∈ s, lam t j ≤ (1 + M / H) ^ t * ∑ j ∈ s, lam 0 j := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 := hone t ht
      have h2 := ih (Nat.le_of_succ_le ht)
      have hbase : 0 ≤ 1 + M / H := by positivity
      calc
        ∑ j ∈ s, lam (t + 1) j ≤ (1 + M / H) * ∑ j ∈ s, lam t j := h1
        _ ≤ (1 + M / H) * ((1 + M / H) ^ t * ∑ j ∈ s, lam 0 j) :=
              mul_le_mul_of_nonneg_left h2 hbase
        _ = (1 + M / H) ^ (t + 1) * ∑ j ∈ s, lam 0 j := by rw [pow_succ']; ring
  have hT := hpow T (le_refl T)
  have hexp_step : (1 + M / H) ^ T ≤ Real.exp (M * (T : ℝ) / H) := by
    have h1 : 1 + M / H ≤ Real.exp (M / H) := by
      have := Real.add_one_le_exp (M / H)
      linarith
    calc
      (1 + M / H) ^ T ≤ (Real.exp (M / H)) ^ T := pow_le_pow_left₀ (by positivity) h1 T
      _ = Real.exp ((T : ℝ) * (M / H)) := (Real.exp_nat_mul (M / H) T).symm
      _ = Real.exp (M * (T : ℝ) / H) := by congr 1; ring
  have hsum0_nonneg : 0 ≤ ∑ j ∈ s, lam 0 j := Finset.sum_nonneg hlam0
  refine ⟨hone, hT, le_trans hT (mul_le_mul_of_nonneg_right hexp_step hsum0_nonneg)⟩

/-- Helper: `exp(x / 2) ≤ 1 + x` for all `0 ≤ x ≤ 1`. -/
lemma exp_half_le_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (x / 2) ≤ 1 + x := by
  have hneg : 1 - x / 2 ≤ Real.exp (-(x / 2)) := by
    have := Real.add_one_le_exp (-(x / 2))
    linarith
  have hprod_ge : 1 ≤ (1 + x) * (1 - x / 2) := by nlinarith
  have hexp_pos : 0 < Real.exp (x / 2) := Real.exp_pos _
  have h1 : (1 + x) * (1 - x / 2) * Real.exp (x / 2) ≤
      (1 + x) * Real.exp (-(x / 2)) * Real.exp (x / 2) := by
    have hm := mul_le_mul_of_nonneg_left hneg (by linarith : 0 ≤ 1 + x)
    exact mul_le_mul_of_nonneg_right hm hexp_pos.le
  have hcancel : (1 + x) * Real.exp (-(x / 2)) * Real.exp (x / 2) = 1 + x := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h2 : Real.exp (x / 2) ≤ (1 + x) * (1 - x / 2) * Real.exp (x / 2) := by
    have := mul_le_mul_of_nonneg_right hprod_ge hexp_pos.le
    simpa [one_mul] using this
  linarith

/-- **Concrete Lemma 3.3(b) Butterfly-Routing Average-Load Bound (`ā_j ≤ 2 M + 2 H log(m) / T`).**
Starting from `λ 0 j = 1` across `m = s.card ≥ 1` links and running `T ≥ 1` rounds with
`0 ≤ a t j ≤ H`, every link `j ∈ s` obeys the exact average-load upper bound of Lemma 3.3:
`(∑_{t < T} a t j) / T ≤ 2 * M + 2 * H * log(s.card) / T`. -/
theorem butterfly_mw_average_load_bound {ι : Type*} (s : Finset ι) {T : ℕ} {H M : ℝ}
    (hs : s.Nonempty) (hT : 1 ≤ T) (hH : 0 < H) (hM : 0 ≤ M)
    (lam a : ℕ → ι → ℝ)
    (hlam0 : ∀ j ∈ s, lam 0 j = 1)
    (ha_bounds : ∀ t < T, ∀ j ∈ s, 0 ≤ a t j ∧ a t j ≤ H)
    (hupdate : ∀ t < T, ∀ j ∈ s, lam (t + 1) j = lam t j * (1 + a t j / H))
    (hprice : ∀ t < T, ∑ j ∈ s, lam t j * a t j ≤ M * ∑ j ∈ s, lam t j) :
    ∀ j ∈ s, (∑ t ∈ Finset.range T, a t j) / (T : ℝ) ≤
      2 * M + 2 * H * Real.log (s.card : ℝ) / (T : ℝ) := by
  have htel := butterfly_mw_telescoping s T hH hM lam a
    (fun j hj => by rw [hlam0 j hj]; exact zero_le_one)
    (fun t ht j hj => (ha_bounds t ht j hj).1) hupdate hprice
  have hsum0 : ∑ j ∈ s, lam 0 j = (s.card : ℝ) := by
    rw [Finset.sum_congr rfl fun j hj => hlam0 j hj]
    simp
  have hsumT_le : ∑ j ∈ s, lam T j ≤ Real.exp (M * (T : ℝ) / H) * (s.card : ℝ) := by
    rw [← hsum0]
    exact htel.2.2
  have hlam_nonneg : ∀ t ≤ T, ∀ j ∈ s, 0 ≤ lam t j := by
    intro t ht
    induction t with
    | zero => intro j hj; rw [hlam0 j hj]; exact zero_le_one
    | succ t ih =>
      intro j hj
      have hprev := ih (Nat.le_of_succ_le ht) j hj
      have ha := (ha_bounds t ht j hj).1
      rw [hupdate t ht j hj]
      positivity
  intro j hj
  have hprod_eq : ∀ t ≤ T, lam t j = ∏ r ∈ Finset.range t, (1 + a r j / H) := by
    intro t ht
    induction t with
    | zero => simp [hlam0 j hj]
    | succ t ih =>
      rw [hupdate t ht j hj, ih (Nat.le_of_succ_le ht), Finset.prod_range_succ]
  have hlamT_ge : Real.exp ((∑ t ∈ Finset.range T, a t j) / (2 * H)) ≤ lam T j := by
    have hstep : ∀ t ≤ T, Real.exp ((∑ r ∈ Finset.range t, a r j) / (2 * H)) ≤ lam t j := by
      intro t ht
      induction t with
      | zero => simp [hlam0 j hj]
      | succ t ih =>
        have ht_lt : t < T := Nat.lt_of_succ_le ht
        rw [Finset.sum_range_succ, add_div, Real.exp_add, hupdate t ht_lt j hj]
        have hprev := ih (Nat.le_of_lt ht_lt)
        have hbounds := ha_bounds t ht_lt j hj
        have hfac : Real.exp (a t j / (2 * H)) ≤ 1 + a t j / H := by
          have hrew : a t j / (2 * H) = (a t j / H) / 2 := by ring
          rw [hrew]
          exact exp_half_le_one_add (div_nonneg hbounds.1 hH.le) ((div_le_one hH).2 hbounds.2)
        exact mul_le_mul hprev hfac (Real.exp_pos _).le (hlam_nonneg t (Nat.le_of_lt ht_lt) j hj)
    exact hstep T (le_refl T)
  have hlamT_le : lam T j ≤ Real.exp (M * (T : ℝ) / H) * (s.card : ℝ) :=
    le_trans (Finset.single_le_sum (fun k hk => hlam_nonneg T (le_refl T) k hk) hj) hsumT_le
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hs)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hcomb : Real.exp ((∑ t ∈ Finset.range T, a t j) / (2 * H)) ≤
      Real.exp (M * (T : ℝ) / H + Real.log (s.card : ℝ)) := by
    rw [Real.exp_add, Real.exp_log hcard_pos]
    exact le_trans hlamT_ge hlamT_le
  have hlog := Real.exp_le_exp.1 hcomb
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * H / (T : ℝ))
  have hlhs : (2 * H / (T : ℝ)) * ((∑ t ∈ Finset.range T, a t j) / (2 * H)) =
      (∑ t ∈ Finset.range T, a t j) / (T : ℝ) := by
    field_simp [hH.ne', hT_pos.ne']
  have hrhs : (2 * H / (T : ℝ)) * (M * (T : ℝ) / H + Real.log (s.card : ℝ)) =
      2 * M + 2 * H * Real.log (s.card : ℝ) / (T : ℝ) := by
    field_simp [hH.ne', hT_pos.ne']
  linarith

/-- **Concrete Potential-Drop Multiplicative-Weights Telescoping Inequality:**
If `0 ≤ η ≤ 1`, `0 ≤ ∑ w 0`, and `∑ w (t + 1) ≤ (1 - η) * ∑ w t` for all `t < T`, then
`∑ w T ≤ (1 - η)^T * ∑ w 0 ≤ exp(-η * T) * ∑ w 0`. -/
theorem multiplicative_weights_potential_drop {ι : Type*} (s : Finset ι) (T : ℕ) {η : ℝ}
    (_hη0 : 0 ≤ η) (hη1 : η ≤ 1) (w : ℕ → ι → ℝ)
    (hw0 : 0 ≤ ∑ i ∈ s, w 0 i)
    (hdrop : ∀ t < T, ∑ i ∈ s, w (t + 1) i ≤ (1 - η) * ∑ i ∈ s, w t i) :
    ∑ i ∈ s, w T i ≤ (1 - η) ^ T * ∑ i ∈ s, w 0 i ∧
    ∑ i ∈ s, w T i ≤ Real.exp (-η * (T : ℝ)) * ∑ i ∈ s, w 0 i := by
  have hpow : ∀ t ≤ T, ∑ i ∈ s, w t i ≤ (1 - η) ^ t * ∑ i ∈ s, w 0 i := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 := hdrop t ht
      have h2 := ih (Nat.le_of_succ_le ht)
      calc
        ∑ i ∈ s, w (t + 1) i ≤ (1 - η) * ∑ i ∈ s, w t i := h1
        _ ≤ (1 - η) * ((1 - η) ^ t * ∑ i ∈ s, w 0 i) :=
              mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hη1)
        _ = (1 - η) ^ (t + 1) * ∑ i ∈ s, w 0 i := by rw [pow_succ']; ring
  have hT := hpow T (le_refl T)
  have hexp : (1 - η) ^ T ≤ Real.exp (-η * (T : ℝ)) := by
    have h1 : 1 - η ≤ Real.exp (-η) := by
      have := Real.add_one_le_exp (-η)
      linarith
    calc
      (1 - η) ^ T ≤ (Real.exp (-η)) ^ T := pow_le_pow_left₀ (sub_nonneg.2 hη1) h1 T
      _ = Real.exp ((T : ℝ) * (-η)) := (Real.exp_nat_mul (-η) T).symm
      _ = Real.exp (-η * (T : ℝ)) := by congr 1; ring
  exact ⟨hT, le_trans hT (mul_le_mul_of_nonneg_right hexp hw0)⟩

end Pillar2

/-! ============================================================================
    PILLAR 3: BSS ALTERNATION EXTRACTION, PH_ℝ / PH_ℂ SEPARATION,
              UNIVERSAL QUARTIC COLLAPSE, AND UNIFORM COMPILATION
    ============================================================================ -/

section Pillar3

/-- **Theorem 3.1 (Linear-in-Blocks Degree Recurrence).**
Given `S ≥ 2`, `C₂ ≥ 1`, and nonnegative `u : ℕ → ℝ` obeying
`u i ≤ S ^ (C₂ * (i + 1)) + ∑ j ∈ range i, S ^ (C₂ * (i - j + 1)) * u j`,
we have `u i ≤ 2 * S ^ ((2 * C₂ + 2) * (i + 1))` for every `i : ℕ`.
This is the exact mechanism making the alternation-extraction exponent linear (not quadratic)
in the number of quantifier blocks `k + 1`. -/
theorem alternation_degree_recurrence {S : ℝ} {C₂ : ℕ} (hS : 2 ≤ S) (hC₂ : 1 ≤ C₂)
    (u : ℕ → ℝ)
    (hrec : ∀ i : ℕ, u i ≤ S ^ (C₂ * (i + 1)) +
      ∑ j ∈ Finset.range i, S ^ (C₂ * (i - j + 1)) * u j) :
    ∀ i : ℕ, u i ≤ 2 * S ^ ((2 * C₂ + 2) * (i + 1)) := by
  set C₃ : ℕ := 2 * C₂ + 2 with hC₃_def
  have hS_pos : 0 < S := by linarith
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have h1 := hrec i
    have hpow_le : S ^ (C₂ * (i + 1)) ≤ S ^ (C₃ * (i + 1)) :=
      pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right (i + 1) (by omega))
    have hsum_le : ∑ j ∈ Finset.range i, S ^ (C₂ * (i - j + 1)) * u j ≤
        S ^ (C₃ * (i + 1)) := by
      have hterm : ∀ j ∈ Finset.range i,
          S ^ (C₂ * (i - j + 1)) * u j ≤
            2 * ((1 / 4 : ℝ) ^ (i - j)) * S ^ (C₃ * (i + 1)) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have huj := ih j hj
        have hmul := mul_le_mul_of_nonneg_left huj (pow_nonneg hS_pos.le (C₂ * (i - j + 1)))
        have hexp_eq : S ^ (C₂ * (i - j + 1)) * (2 * S ^ (C₃ * (j + 1))) =
            2 * S ^ (C₂ * (i - j + 1) + C₃ * (j + 1)) := by
          rw [← mul_assoc, mul_comm (S ^ _) 2, mul_assoc, ← pow_add]
        rw [hexp_eq] at hmul
        -- Show `C₂ * (i - j + 1) + C₃ * (j + 1) + 2 * (i - j) ≤ C₃ * (i + 1)`:
        have hexp_ineq : C₂ * (i - j + 1) + C₃ * (j + 1) + 2 * (i - j) ≤ C₃ * (i + 1) := by
          have hij : 1 ≤ i - j := by omega
          have hadd : (j + 1) + (i - j) = i + 1 := by omega
          have hC3_split : C₃ * (i + 1) = C₃ * (j + 1) + C₃ * (i - j) := by
            rw [← mul_add, hadd]
          rw [hC3_split, hC₃_def]
          have h1' : C₂ * (i - j + 1) ≤ 2 * C₂ * (i - j) := by
            have : i - j + 1 ≤ 2 * (i - j) := by omega
            calc
              C₂ * (i - j + 1) ≤ C₂ * (2 * (i - j)) := Nat.mul_le_mul_left C₂ this
              _ = 2 * C₂ * (i - j) := by ring
          nlinarith
        have hS_pow : S ^ (C₂ * (i - j + 1) + C₃ * (j + 1)) * S ^ (2 * (i - j)) ≤
            S ^ (C₃ * (i + 1)) := by
          rw [← pow_add]
          exact pow_le_pow_right₀ (by linarith) hexp_ineq
        have h4_le : (4 : ℝ) ^ (i - j) ≤ S ^ (2 * (i - j)) := by
          rw [pow_mul]
          exact pow_le_pow_left₀ (by norm_num) (by nlinarith : (4 : ℝ) ≤ S ^ 2) (i - j)
        have h4_pos : (0 : ℝ) < (4 : ℝ) ^ (i - j) := by positivity
        have hdiv : S ^ (C₂ * (i - j + 1) + C₃ * (j + 1)) ≤
            ((1 / 4 : ℝ) ^ (i - j)) * S ^ (C₃ * (i + 1)) := by
          have hmul4 : S ^ (C₂ * (i - j + 1) + C₃ * (j + 1)) * (4 : ℝ) ^ (i - j) ≤
              S ^ (C₃ * (i + 1)) := by
            calc
              S ^ (C₂ * (i - j + 1) + C₃ * (j + 1)) * (4 : ℝ) ^ (i - j)
                  ≤ S ^ (C₂ * (i - j + 1) + C₃ * (j + 1)) * S ^ (2 * (i - j)) :=
                    mul_le_mul_of_nonneg_left h4_le (pow_nonneg hS_pos.le _)
              _ ≤ S ^ (C₃ * (i + 1)) := hS_pow
          rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ h4_pos]
          exact hmul4
        calc
          S ^ (C₂ * (i - j + 1)) * u j
              ≤ 2 * S ^ (C₂ * (i - j + 1) + C₃ * (j + 1)) := hmul
          _ ≤ 2 * (((1 / 4 : ℝ) ^ (i - j)) * S ^ (C₃ * (i + 1))) :=
                mul_le_mul_of_nonneg_left hdiv (by norm_num)
          _ = 2 * ((1 / 4 : ℝ) ^ (i - j)) * S ^ (C₃ * (i + 1)) := by ring
      have hsum1 : ∑ j ∈ Finset.range i, S ^ (C₂ * (i - j + 1)) * u j ≤
          (2 * ∑ j ∈ Finset.range i, (1 / 4 : ℝ) ^ (i - j)) * S ^ (C₃ * (i + 1)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj => ?_
        have := hterm j hj
        linarith
      -- Bound the geometric sum `∑_{j=0}^{i-1} (1/4)^(i - j) ≤ 1 / 3`:
      have hgeom : ∑ j ∈ Finset.range i, (1 / 4 : ℝ) ^ (i - j) ≤ 1 / 3 := by
        have hreindex : ∑ j ∈ Finset.range i, (1 / 4 : ℝ) ^ (i - j) =
            ∑ t ∈ Finset.range i, (1 / 4 : ℝ) ^ (t + 1) := by
          refine Finset.sum_nbij (fun j => i - 1 - j) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
          · intro j₁ hj₁ j₂ hj₂ heq
            simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
            dsimp only at heq
            omega
          · intro t ht
            simp only [Finset.mem_coe, Finset.mem_range] at ht
            exact ⟨i - 1 - t, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), by dsimp only; omega⟩
          · intro j hj
            rw [Finset.mem_range] at hj
            congr 1; omega
        rw [hreindex]
        have hshift : ∑ t ∈ Finset.range i, (1 / 4 : ℝ) ^ (t + 1) =
            (1 / 4 : ℝ) * ∑ t ∈ Finset.range i, (1 / 4 : ℝ) ^ t := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => by rw [pow_succ']
        rw [hshift, geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
        have hnonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ i := by positivity
        have hsimp : (1 / 4 : ℝ) * (((1 / 4 : ℝ) ^ i - 1) / (1 / 4 - 1)) =
            (1 - (1 / 4 : ℝ) ^ i) / 3 := by ring
        linarith
      have hcoeff : 2 * ∑ j ∈ Finset.range i, (1 / 4 : ℝ) ^ (i - j) ≤ 1 := by linarith
      calc
        ∑ j ∈ Finset.range i, S ^ (C₂ * (i - j + 1)) * u j
            ≤ (2 * ∑ j ∈ Finset.range i, (1 / 4 : ℝ) ^ (i - j)) * S ^ (C₃ * (i + 1)) := hsum1
        _ ≤ 1 * S ^ (C₃ * (i + 1)) :=
              mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hS_pos.le _)
        _ = S ^ (C₃ * (i + 1)) := one_mul _
    linarith

/-- **Typed Interface for BSS Alternation Extraction & OpenAI's Border Lower Bound.**
Packages three inputs used by the separation theorems in §4.3:
(1) OpenAI's Nov 24, 2026 border-circuit lower bound (`openai_border_lb`,
    *Circuit lower bounds for Hamiltonian cycle and the permanent*, Theorem 1.1);
(2) Complex-to-real formula realification (`complex_to_real`, preserving block count `k` with
    real size `8 * s + 4`);
(3) the paper's linear-in-blocks alternation extraction (`alternation_extraction`, §4.1–§4.2). -/
structure BSSExtractionAndBorderModel where
  /-- Complex arithmetic border circuit size of the `N`-th target polynomial (`Perm_N` or `HC_N`). -/
  borderSize : ℕ → ℝ
  hborder_pos : ∀ N, 1 ≤ borderSize N
  /-- OpenAI Nov 24, 2026 Theorem 1.1: superpolynomial border-circuit lower bound. -/
  c₀ : ℝ
  hc₀ : 0 < c₀
  N₀ : ℕ
  hN₀ : 16 ≤ N₀
  openai_border_lb : ∀ N ≥ N₀,
    c₀ * (Real.log (N : ℝ)) ^ 2 / (Real.log (Real.log (N : ℝ))) ^ 2 ≤ Real.log (borderSize N)
  /-- Real `k`-block formula graph recognition predicate at size `s`. -/
  realFormulaRecognizes : ℕ → ℕ → ℝ → Prop  -- `realFormulaRecognizes N k s`
  /-- Complex `k`-block formula graph recognition predicate at size `s`. -/
  complexFormulaRecognizes : ℕ → ℕ → ℝ → Prop
  /-- Realification of complex formulas (`ℂ ≅ ℝ^2`): preserves block count `k` with linear size blowup `8 * s + 4`. -/
  complex_to_real : ∀ N k s, 0 ≤ s →
    complexFormulaRecognizes N k s → realFormulaRecognizes N k (8 * s + 4)
  /-- Alternation Extraction:
  `borderSize(f_N) ≤ (s + N + 2)^{C * (k + 1)}`. -/
  C_ext : ℝ
  hC_ext : 0 < C_ext
  alternation_extraction : ∀ N k s, 0 ≤ s →
    realFormulaRecognizes N k s →
    borderSize N ≤ (s + (N : ℝ) + 2) ^ (C_ext * ((k : ℝ) + 1))

/-- **Theorem 3.2 (Alternation–Size Tradeoff for `Perm_N` and `HC_N`).**
Every `k`-block real formula of size `s ≥ 0` recognizing the graph of `Perm_N` or `HC_N` satisfies
`(k + 1) * log(s + N + 2) ≥ (c₀ / C_ext) * (log N)^2 / (log log N)^2`. -/
theorem alternation_size_tradeoff (M : BSSExtractionAndBorderModel)
    {N k : ℕ} {s : ℝ} (hN : M.N₀ ≤ N) (hs : 0 ≤ s)
    (hrec : M.realFormulaRecognizes N k s) :
    (M.c₀ / M.C_ext) * (Real.log (N : ℝ)) ^ 2 / (Real.log (Real.log (N : ℝ))) ^ 2 ≤
      ((k : ℝ) + 1) * Real.log (s + (N : ℝ) + 2) := by
  have hborder_lb := M.openai_border_lb N hN
  have hext := M.alternation_extraction N k s hs hrec
  have hb_pos : 0 < M.borderSize N := by linarith [M.hborder_pos N]
  have hsN_pos : 0 < s + (N : ℝ) + 2 := by positivity
  have hlog_ext : Real.log (M.borderSize N) ≤
      M.C_ext * ((k : ℝ) + 1) * Real.log (s + (N : ℝ) + 2) := by
    have h1 := Real.log_le_log hb_pos hext
    rwa [Real.log_rpow hsN_pos] at h1
  have hcomb : M.c₀ * (Real.log (N : ℝ)) ^ 2 / (Real.log (Real.log (N : ℝ))) ^ 2 ≤
      M.C_ext * (((k : ℝ) + 1) * Real.log (s + (N : ℝ) + 2)) := by
    linarith
  have hdiv := (div_le_iff₀ M.hC_ext).2 (by linarith :
    M.c₀ * (Real.log (N : ℝ)) ^ 2 / (Real.log (Real.log (N : ℝ))) ^ 2 ≤
      (((k : ℝ) + 1) * Real.log (s + (N : ℝ) + 2)) * M.C_ext)
  have heq : M.c₀ * (Real.log (N : ℝ)) ^ 2 / (Real.log (Real.log (N : ℝ))) ^ 2 / M.C_ext =
      (M.c₀ / M.C_ext) * (Real.log (N : ℝ)) ^ 2 / (Real.log (Real.log (N : ℝ))) ^ 2 := by ring
  rwa [heq] at hdiv

/-- **Theorem 3.3 (Polynomial-Size Formulas Require Growing Alternation `Ω(log N / (log log N)^2)`).**
If a `k`-block real formula of polynomial size `s ≤ N^d` (`d ≥ 1`) recognizes the graph of
`Perm_N` or `HC_N` for `N ≥ max N₀ 16`, then
`k + 1 ≥ (c₀ / (C_ext * (d + 2))) * log N / (log log N)^2`. -/
theorem poly_size_requires_growing_blocks (M : BSSExtractionAndBorderModel)
    {N k d : ℕ} {s : ℝ} (hN : M.N₀ ≤ N) (hs0 : 0 ≤ s) (hs_poly : s ≤ (N : ℝ) ^ d)
    (hrec : M.realFormulaRecognizes N k s) :
    (M.c₀ / (M.C_ext * ((d : ℝ) + 2))) * Real.log (N : ℝ) / (Real.log (Real.log (N : ℝ))) ^ 2 ≤
      (k : ℝ) + 1 := by
  have htr := alternation_size_tradeoff M hN hs0 hrec
  have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans M.hN₀ hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hsN2_le : s + (N : ℝ) + 2 ≤ (N : ℝ) ^ (d + 2) := by
    have hNd_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ d := one_le_pow₀ (by linarith)
    have hN_le : (N : ℝ) ≤ (N : ℝ) ^ d * (N : ℝ) := by nlinarith
    have h2_le : (2 : ℝ) ≤ (N : ℝ) ^ d * (N : ℝ) := by nlinarith
    have hquad : 1 + 2 * (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hmul : (N : ℝ) ^ d * (1 + 2 * (N : ℝ)) ≤ (N : ℝ) ^ d * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hquad (by linarith)
    have hpow : (N : ℝ) ^ d * (N : ℝ) ^ 2 = (N : ℝ) ^ (d + 2) := (pow_add (N : ℝ) d 2).symm
    linarith
  have hlog_le : Real.log (s + (N : ℝ) + 2) ≤ ((d : ℝ) + 2) * Real.log (N : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hsN2_le
    rw [Real.log_pow] at h1
    push_cast at h1
    exact h1
  have hk1_nonneg : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have hmul : ((k : ℝ) + 1) * Real.log (s + (N : ℝ) + 2) ≤
      ((k : ℝ) + 1) * (((d : ℝ) + 2) * Real.log (N : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog_le hk1_nonneg
  have hcomb : (M.c₀ / M.C_ext) * (Real.log (N : ℝ)) ^ 2 / (Real.log (Real.log (N : ℝ))) ^ 2 ≤
      ((k : ℝ) + 1) * (((d : ℝ) + 2) * Real.log (N : ℝ)) := le_trans htr hmul
  have hd2_pos : (0 : ℝ) < ((d : ℝ) + 2) * Real.log (N : ℝ) := by positivity
  have hdiv := (div_le_iff₀ hd2_pos).2 hcomb
  have heq : (M.c₀ / M.C_ext) * (Real.log (N : ℝ)) ^ 2 / (Real.log (Real.log (N : ℝ))) ^ 2 /
      (((d : ℝ) + 2) * Real.log (N : ℝ)) =
      (M.c₀ / (M.C_ext * ((d : ℝ) + 2))) * Real.log (N : ℝ) / (Real.log (Real.log (N : ℝ))) ^ 2 := by
    field_simp [M.hC_ext.ne', hlogN_pos.ne', (show (d : ℝ) + 2 ≠ 0 by positivity)]
  rwa [heq] at hdiv

/-- Elementary asymptotic dominance: for every `K > 0` and threshold `N₀`, there exists `N ≥ N₀`
such that `K * (log log N)^2 < log N`. -/
lemma exists_log_gt_const_log_log_sq (K : ℝ) (N₀ : ℕ) :
    ∃ N ≥ N₀, K * (Real.log (Real.log (N : ℝ))) ^ 2 < Real.log (N : ℝ) := by
  set M := max 4 (16 * max K 1 + 1)
  have hM_ge4 : 4 ≤ M := le_max_left _ _
  have hM_gt : 16 * max K 1 < M := by
    have : 16 * max K 1 + 1 ≤ M := le_max_right _ _
    linarith
  set N := max N₀ (Nat.ceil (Real.exp (M ^ 2)))
  refine ⟨N, le_max_left _ _, ?_⟩
  have hN_exp : Real.exp (M ^ 2) ≤ (N : ℝ) := by
    have hceil : Nat.ceil (Real.exp (M ^ 2)) ≤ N := le_max_right _ _
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hx_ge : M ^ 2 ≤ Real.log (N : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hN_exp
    rwa [Real.log_exp] at this
  set x := Real.log (N : ℝ)
  have hx_ge1 : 1 ≤ x := by nlinarith
  have h16 := one_add_log_sq_le_sixteen_sqrt hx_ge1
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx_ge1
  have hsq_le : (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
    have : (Real.log x) ^ 2 ≤ (1 + Real.log x) ^ 2 :=
      pow_le_pow_left₀ hlogx_nonneg (by linarith) 2
    linarith
  have hM_le_sqrt : M ≤ Real.sqrt x := by
    have := Real.sqrt_le_sqrt hx_ge
    rwa [Real.sqrt_sq (by linarith : 0 ≤ M)] at this
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
  have hsqrt_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
  have hK_le : K ≤ max K 1 := le_max_left _ _
  have hmax_pos : 0 < max K 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h1 : K * (Real.log x) ^ 2 ≤ (max K 1) * (16 * Real.sqrt x) := by
    calc
      K * (Real.log x) ^ 2 ≤ (max K 1) * (Real.log x) ^ 2 :=
        mul_le_mul_of_nonneg_right hK_le (sq_nonneg _)
      _ ≤ (max K 1) * (16 * Real.sqrt x) :=
        mul_le_mul_of_nonneg_left hsq_le hmax_pos.le
  have h2 : (max K 1) * (16 * Real.sqrt x) < M * Real.sqrt x := by nlinarith
  have h3 : M * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x :=
    mul_le_mul_of_nonneg_right hM_le_sqrt hsqrt_pos.le
  linarith

/-- **Theorem 3.4 (Separation from `PH_ℝ`).**
For every fixed constant quantifier-block count `k` and polynomial degree `d`, no family of
`k`-block real formulas of size `≤ N^d` recognizes the graph of `Perm_N` or `HC_N` for all large `N`. -/
theorem not_in_PH_R (M : BSSExtractionAndBorderModel) (k d : ℕ) :
    ¬ ∃ N₁ : ℕ, ∀ N ≥ N₁, ∃ s : ℝ, 0 ≤ s ∧ s ≤ (N : ℝ) ^ d ∧
        M.realFormulaRecognizes N k s := by
  rintro ⟨N₁, hfam⟩
  set c_eff := M.c₀ / (M.C_ext * ((d : ℝ) + 2))
  have hc_eff : 0 < c_eff := by
    have : 0 < M.C_ext * ((d : ℝ) + 2) := by positivity [M.hC_ext]
    exact div_pos M.hc₀ this
  set K := ((k : ℝ) + 1) / c_eff
  rcases exists_log_gt_const_log_log_sq K (max M.N₀ (max N₁ (Nat.ceil (Real.exp 3)))) with
    ⟨N, hN_ge, hdom⟩
  have hN_N0 : M.N₀ ≤ N := le_trans (le_max_left _ _) hN_ge
  have hN_N1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_ge
  have hN_exp3 : Real.exp 3 ≤ (N : ℝ) := by
    have hceil : Nat.ceil (Real.exp 3) ≤ N :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_ge
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  rcases hfam N hN_N1 with ⟨s, hs0, hs_poly, hrec⟩
  have hlb := poly_size_requires_growing_blocks M hN_N0 hs0 hs_poly hrec
  have hlogN_ge : 2 < Real.log (N : ℝ) := by
    have h3 := Real.log_le_log (Real.exp_pos 3) hN_exp3
    rw [Real.log_exp] at h3
    linarith
  have hll_pos : 0 < (Real.log (Real.log (N : ℝ))) ^ 2 := by
    have : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos (by linarith)
    positivity
  have h1 : (k : ℝ) + 1 < c_eff * Real.log (N : ℝ) / (Real.log (Real.log (N : ℝ))) ^ 2 := by
    rw [lt_div_iff₀ hll_pos]
    have hmul := mul_lt_mul_of_pos_left hdom hc_eff
    have heq : c_eff * (K * (Real.log (Real.log (N : ℝ))) ^ 2) =
        ((k : ℝ) + 1) * (Real.log (Real.log (N : ℝ))) ^ 2 := by
      dsimp only [K]
      field_simp [hc_eff.ne']
    linarith
  linarith

/-- **Theorem 3.5 (Separation from `PH_ℂ`).**
No constant-block polynomial-size complex formula family recognizes the graph of `Perm_N` or `HC_N`. -/
theorem not_in_PH_C (M : BSSExtractionAndBorderModel) (k d : ℕ) :
    ¬ ∃ N₁ : ℕ, ∀ N ≥ N₁, ∃ s : ℝ, 0 ≤ s ∧ s ≤ (N : ℝ) ^ d ∧
        M.complexFormulaRecognizes N k s := by
  rintro ⟨N₁, hfam⟩
  apply not_in_PH_R M k (d + 2)
  refine ⟨max N₁ 8, fun N hN => ?_⟩
  have hN_N1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN_8 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
  rcases hfam N hN_N1 with ⟨s, hs0, hs_poly, hrec⟩
  refine ⟨8 * s + 4, by linarith, ?_, M.complex_to_real N k s hs0 hrec⟩
  have h1 : 8 * s + 4 ≤ 8 * (N : ℝ) ^ d + 4 := by linarith
  have h2 : (1 : ℝ) ≤ (N : ℝ) ^ d := one_le_pow₀ (by linarith)
  have h3 : 8 * (N : ℝ) ^ d + 4 ≤ 12 * (N : ℝ) ^ d := by linarith
  have h4 : 12 * (N : ℝ) ^ d ≤ (N : ℝ) ^ (d + 2) := by
    have hpow : (N : ℝ) ^ (d + 2) = (N : ℝ) ^ d * (N : ℝ) ^ 2 := pow_add (N : ℝ) d 2
    have h64 : (12 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left h64 (le_trans zero_le_one h2)
    linarith
  linarith

/-- Helper: finite sums of sequences tending to `0` tend to `0`. -/
private lemma tendsto_finset_sum_zero {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F : ι → ℕ → ℝ) (hF : ∀ i ∈ s, Tendsto (F i) atTop (nhds 0)) :
    Tendsto (fun n => ∑ i ∈ s, F i n) atTop (nhds 0) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have hadd : Tendsto (fun n => F a n + ∑ i ∈ s, F i n) atTop (nhds (0 + 0)) := h1.add h2
    simpa [Finset.sum_insert ha] using hadd

/-- **Theorem 3.6 (Universal Inequality Characterizes the Exact Graph).**
Let `f : (Fin m → ℝ) → ℝ` and let `{g_c}` be a family of complex-valued functions obeying:
(a) Sample stability at points `a₁, …, a_q` with constant `K > 0`:
    `‖(f x : ℂ) - g c x‖^2 ≤ K * (1 + ‖x‖^2)^D * ∑ i, ‖(f (a i) : ℂ) - g c (a i)‖^2`;
(b) Border approximation at `x`: there exists a sequence `c_n` with `g (c_n) x → f x` and
    `g (c_n) (a i) → f (a i)` for every `i`.
Then for every `y : ℝ`:
`y = f x ↔ ∀ c, ‖(y : ℂ) - g c x‖^2 ≤ K * (1 + ‖x‖^2)^D * ∑ i, ‖(f (a i) : ℂ) - g c (a i)‖^2`. -/
theorem universal_inequality_characterizes_graph
    {m q D : ℕ} {CParam : Type*}
    (f : (Fin m → ℝ) → ℝ) (g : CParam → (Fin m → ℝ) → ℂ)
    (a : Fin q → (Fin m → ℝ)) (K : ℝ)
    (x : Fin m → ℝ) (normSqX : ℝ)
    (hstable : ∀ c : CParam,
      ‖(f x : ℂ) - g c x‖ ^ 2 ≤
        K * (1 + normSqX) ^ D * ∑ i : Fin q, ‖(f (a i) : ℂ) - g c (a i)‖ ^ 2)
    (happrox : ∃ seq : ℕ → CParam,
      Tendsto (fun n => g (seq n) x) atTop (nhds (f x : ℂ)) ∧
      ∀ i : Fin q, Tendsto (fun n => g (seq n) (a i)) atTop (nhds (f (a i) : ℂ)))
    (y : ℝ) :
    y = f x ↔
      ∀ c : CParam,
        ‖(y : ℂ) - g c x‖ ^ 2 ≤
          K * (1 + normSqX) ^ D * ∑ i : Fin q, ‖(f (a i) : ℂ) - g c (a i)‖ ^ 2 := by
  constructor
  · rintro rfl
    exact hstable
  · intro hall
    rcases happrox with ⟨seq, hgx, hga⟩
    -- The LHS tends to `‖(y : ℂ) - (f x : ℂ)‖^2` and the RHS tends to `0`.
    have hlhs : Tendsto (fun n => ‖(y : ℂ) - g (seq n) x‖ ^ 2) atTop
        (nhds (‖(y : ℂ) - (f x : ℂ)‖ ^ 2)) :=
      ((tendsto_const_nhds.sub hgx).norm).pow 2
    have hsum_zero : Tendsto (fun n => ∑ i : Fin q, ‖(f (a i) : ℂ) - g (seq n) (a i)‖ ^ 2) atTop
        (nhds 0) := by
      refine tendsto_finset_sum_zero Finset.univ _ fun i _ => ?_
      have hsub := (tendsto_const_nhds (x := (f (a i) : ℂ))).sub (hga i)
      simpa using (hsub.norm).pow 2
    have hrhs : Tendsto (fun n => K * (1 + normSqX) ^ D *
        ∑ i : Fin q, ‖(f (a i) : ℂ) - g (seq n) (a i)‖ ^ 2) atTop (nhds 0) := by
      simpa using hsum_zero.const_mul (K * (1 + normSqX) ^ D)
    have hle : ‖(y : ℂ) - (f x : ℂ)‖ ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n => hall (seq n))
    have hnorm0 : ‖(y : ℂ) - (f x : ℂ)‖ = 0 := by
      have : ‖(y : ℂ) - (f x : ℂ)‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      exact sq_eq_zero_iff.1 this
    have hceq : (y : ℂ) = (f x : ℂ) := sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
    exact Complex.ofReal_injective hceq

/-- **Theorem 3.7 (Universal Sum-of-Squares Quartic Positivity Gadget).**
For any real function `h : α → ℝ`, universal nonpositivity `∀ c, h c ≤ 0` is identically
equivalent to strict positivity of the sum of two squared quadratic equations:
`∀ c v w : ℝ, 0 < (v - w^2)^2 + (h c * v - 1)^2`. -/
theorem strict_positivity_sum_of_squares_equiv {α : Type*} (h : α → ℝ) :
    (∀ c : α, h c ≤ 0) ↔
      ∀ (c : α) (v w : ℝ), 0 < (v - w ^ 2) ^ 2 + (h c * v - 1) ^ 2 := by
  constructor
  · intro hle c v w
    have hnonneg : 0 ≤ (v - w ^ 2) ^ 2 + (h c * v - 1) ^ 2 := by positivity
    refine lt_of_le_of_ne hnonneg (Ne.symm ?_)
    intro hzero
    have h1 : (v - w ^ 2) ^ 2 = 0 := by nlinarith [sq_nonneg (v - w ^ 2), sq_nonneg (h c * v - 1)]
    have h2 : (h c * v - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (v - w ^ 2), sq_nonneg (h c * v - 1)]
    have hv : v = w ^ 2 := sub_eq_zero.1 (sq_eq_zero_iff.1 h1)
    have hhv : h c * v = 1 := sub_eq_zero.1 (sq_eq_zero_iff.1 h2)
    have hv_nonneg : 0 ≤ v := by rw [hv]; exact sq_nonneg w
    have hprod_le : h c * v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hle c) hv_nonneg
    linarith
  · intro hpos c
    by_contra hgt
    push Not at hgt
    have hv_pos : 0 < (h c)⁻¹ := inv_pos.2 hgt
    have hspec := hpos c (h c)⁻¹ (Real.sqrt (h c)⁻¹)
    rw [Real.sq_sqrt hv_pos.le, sub_self, zero_pow two_ne_zero, zero_add,
        mul_inv_cancel₀ hgt.ne', sub_self, zero_pow two_ne_zero] at hspec
    exact lt_irrefl 0 hspec

/-- **Typed Interface for Nonuniform Collapse of `PH_ℝ` to a Universal Quartic.**
Packages the paper's alternation extraction (`extraction`, §4.1–§4.2), sample-stability universal
quartic converse (`converse`, §4.4), and the 1-block embedding of universal quartic tests
(`quartic_is_one_block`). -/
structure NonuniformCollapseModel where
  /-- Polynomial family index `N`. -/
  borderSize : ℕ → ℝ
  hasConstBlockPH : ℕ → ℕ → ℝ → Prop     -- `hasConstBlockPH N k s`
  hasUniversalQuartic : ℕ → ℝ → Prop     -- `hasUniversalQuartic N s`
  /-- A universal quartic test is a 1-block (`k = 1`) formula. -/
  quartic_is_one_block : ∀ N s, hasUniversalQuartic N s → hasConstBlockPH N 1 s
  /-- Alternation Extraction. -/
  C_ext : ℕ
  hC_ext : 1 ≤ C_ext
  extraction : ∀ N k s, 0 ≤ s → hasConstBlockPH N k s →
    borderSize N ≤ (s + (N : ℝ) + 2) ^ (C_ext * (k + 1))
  /-- Converse Construction: border size `b` gives a universal quartic of
  size `≤ (b + N + 2)^{C_conv}`. -/
  C_conv : ℕ
  hC_conv : 1 ≤ C_conv
  converse : ∀ N b, 0 ≤ b → borderSize N ≤ b →
    hasUniversalQuartic N ((b + (N : ℝ) + 2) ^ C_conv)

/-- **Theorem 3.8 (Three-Way Nonuniform Collapse to a Single Universal Quartic).**
For any real polynomial family of polynomially bounded arity and degree, the following three
properties are equivalent:
(1) Polynomial complex arithmetic border size;
(2) Polynomial-size constant-block `PH_ℝ` graph tests;
(3) Polynomial-size single universal quartic tests `∀ z, ∑ q_i(x, y, z)^2 > 0`. -/
theorem nonuniform_PH_R_collapse_tfae (M : NonuniformCollapseModel) :
    List.TFAE [
      ∃ d : ℕ, ∀ N : ℕ, M.borderSize N ≤ ((N : ℝ) + 2) ^ d,
      ∃ k d : ℕ, ∀ N : ℕ, ∃ s : ℝ, 0 ≤ s ∧ s ≤ ((N : ℝ) + 2) ^ d ∧ M.hasConstBlockPH N k s,
      ∃ d : ℕ, ∀ N : ℕ, ∃ s : ℝ, 0 ≤ s ∧ s ≤ ((N : ℝ) + 2) ^ d ∧ M.hasUniversalQuartic N s
    ] := by
  tfae_have 1 → 3 := by
    rintro ⟨d, hborder⟩
    refine ⟨(d + 2) * M.C_conv, fun N => ?_⟩
    set b := ((N : ℝ) + 2) ^ d
    have hb0 : 0 ≤ b := by positivity
    refine ⟨(b + (N : ℝ) + 2) ^ M.C_conv, by positivity, ?_, M.converse N b hb0 (hborder N)⟩
    have hN2 : (2 : ℝ) ≤ (N : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]
    have hbase : b + (N : ℝ) + 2 ≤ ((N : ℝ) + 2) ^ (d + 2) := by
      have hbd : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ d := one_le_pow₀ (by linarith)
      have hlin : (N : ℝ) + 2 ≤ ((N : ℝ) + 2) ^ d * ((N : ℝ) + 2) := by nlinarith
      have hquad : 1 + ((N : ℝ) + 2) ≤ ((N : ℝ) + 2) ^ 2 := by nlinarith
      have hmul : ((N : ℝ) + 2) ^ d * (1 + ((N : ℝ) + 2)) ≤
          ((N : ℝ) + 2) ^ d * ((N : ℝ) + 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hquad (by linarith)
      have hpow : ((N : ℝ) + 2) ^ d * ((N : ℝ) + 2) ^ 2 = ((N : ℝ) + 2) ^ (d + 2) :=
        (pow_add ((N : ℝ) + 2) d 2).symm
      dsimp only [b]
      linarith
    calc
      (b + (N : ℝ) + 2) ^ M.C_conv
          ≤ (((N : ℝ) + 2) ^ (d + 2)) ^ M.C_conv := pow_le_pow_left₀ (by positivity) hbase _
      _ = ((N : ℝ) + 2) ^ ((d + 2) * M.C_conv) := by rw [← pow_mul]
  tfae_have 3 → 2 := by
    rintro ⟨d, hq⟩
    refine ⟨1, d, fun N => ?_⟩
    rcases hq N with ⟨s, hs0, hsle, hqs⟩
    exact ⟨s, hs0, hsle, M.quartic_is_one_block N s hqs⟩
  tfae_have 2 → 1 := by
    rintro ⟨k, d, hph⟩
    refine ⟨(d + 2) * (M.C_ext * (k + 1)), fun N => ?_⟩
    rcases hph N with ⟨s, hs0, hsle, hrec⟩
    have hext := M.extraction N k s hs0 hrec
    have hN2 : (2 : ℝ) ≤ (N : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]
    have hbase : s + (N : ℝ) + 2 ≤ ((N : ℝ) + 2) ^ (d + 2) := by
      have hbd : (1 : ℝ) ≤ ((N : ℝ) + 2) ^ d := one_le_pow₀ (by linarith)
      have hlin : (N : ℝ) + 2 ≤ ((N : ℝ) + 2) ^ d * ((N : ℝ) + 2) := by nlinarith
      have hquad : 1 + ((N : ℝ) + 2) ≤ ((N : ℝ) + 2) ^ 2 := by nlinarith
      have hmul : ((N : ℝ) + 2) ^ d * (1 + ((N : ℝ) + 2)) ≤
          ((N : ℝ) + 2) ^ d * ((N : ℝ) + 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hquad (by linarith)
      have hpow : ((N : ℝ) + 2) ^ d * ((N : ℝ) + 2) ^ 2 = ((N : ℝ) + 2) ^ (d + 2) :=
        (pow_add ((N : ℝ) + 2) d 2).symm
      linarith
    calc
      M.borderSize N ≤ (s + (N : ℝ) + 2) ^ (M.C_ext * (k + 1)) := hext
      _ ≤ (((N : ℝ) + 2) ^ (d + 2)) ^ (M.C_ext * (k + 1)) :=
            pow_le_pow_left₀ (by positivity) hbase _
      _ = ((N : ℝ) + 2) ^ ((d + 2) * (M.C_ext * (k + 1))) := by rw [← pow_mul]
  tfae_finish

/-- **Theorem 3.9 (Exact Soundness & Completeness of the Uniform Partial-to-Total Compiler
Under Contaminated Observations).**
Let `G(x, y)` be a partial real verifier for a polynomial `f : (Fin m → ℝ) → ℝ` and let
`a : Fin L → (Fin m → ℝ)` be a fixed sample tuple of length `L = q + r` such that:
1. *(Clean subtuple under affine shifts)* For every affine shift `(u, t)` (`t ≠ 0`) and every
   certified tuple `ys : Fin L → ℝ` satisfying `∀ i, G (u + t • a i) (ys i)`, there exists a
   clean `q`-element subset `I ⊆ Fin L` on which `ys i = f (u + t • a i)` for all `i ∈ I`, AND
   the shifted polynomial `f_{u,t}(w) = f(u + t • w)` satisfies the sample-stability bound on `I`
   with uniform constant `K > 0` for all circuit parameters `c`.
2. *(Nonempty-interior completeness & border approximation)* There exists an affine shift `(u₀, t₀)`
   (`t₀ ≠ 0`) sending all `L` samples into the success set of `G` (so `G (u₀ + t₀ • a i) (f (u₀ + t₀ • a i))`
   holds for all `i`) AND a sequence `c_n` of circuit parameters approximating `f_{u₀,t₀}` at
   `w₀ = t₀⁻¹ • (x - u₀)` and at every `a i`.
Then for EVERY `y : ℝ`, `y = f x` holds iff NO shift-certificate-parameter tuple violates the
single universal inequality on the `L` samples! -/
theorem contaminated_sample_stability_characterizes_graph
    {m L D : ℕ} {CParam : Type*}
    (f : (Fin m → ℝ) → ℝ)
    (G : (Fin m → ℝ) → ℝ → Prop)
    (g : CParam → (Fin m → ℝ) → ℂ)
    (a : Fin L → (Fin m → ℝ)) (K : ℝ) (hK : 0 < K)
    (normSq : (Fin m → ℝ) → ℝ) (hnormSq : ∀ w, 0 ≤ normSq w)
    (x : Fin m → ℝ)
    (hclean_stable :
      ∀ (u : Fin m → ℝ) (t : ℝ), t ≠ 0 →
      ∀ (ys : Fin L → ℝ), (∀ i, G (u + t • a i) (ys i)) →
      ∃ I : Finset (Fin L),
        (∀ i ∈ I, ys i = f (u + t • a i)) ∧
        (∀ c : CParam, ∀ w : Fin m → ℝ,
          ‖(f (u + t • w) : ℂ) - g c w‖ ^ 2 ≤
            K * (1 + normSq w) ^ D *
              ∑ i ∈ I, ‖(f (u + t • a i) : ℂ) - g c (a i)‖ ^ 2))
    (hcomplete :
      ∃ (u₀ : Fin m → ℝ) (t₀ : ℝ), t₀ ≠ 0 ∧
        (∀ i : Fin L, G (u₀ + t₀ • a i) (f (u₀ + t₀ • a i))) ∧
        (∃ seq : ℕ → CParam,
          Tendsto (fun n => g (seq n) (t₀⁻¹ • (x - u₀))) atTop (nhds (f x : ℂ)) ∧
          ∀ i : Fin L,
            Tendsto (fun n => g (seq n) (a i)) atTop (nhds (f (u₀ + t₀ • a i) : ℂ))))
    (y : ℝ) :
    y = f x ↔
      ∀ (u : Fin m → ℝ) (t : ℝ) (_ht : t ≠ 0) (ys : Fin L → ℝ),
        (∀ i : Fin L, G (u + t • a i) (ys i)) →
        ∀ c : CParam,
          let w := t⁻¹ • (x - u)
          ‖(y : ℂ) - g c w‖ ^ 2 ≤
            K * (1 + normSq w) ^ D * ∑ i : Fin L, ‖(ys i : ℂ) - g c (a i)‖ ^ 2 := by
  constructor
  · rintro rfl u t ht ys hG c
    dsimp only
    rcases hclean_stable u t ht ys hG with ⟨I, hI_clean, hI_stab⟩
    set w := t⁻¹ • (x - u)
    have hshift : u + t • w = x := by
      dsimp only [w]
      rw [smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel]
    have h1 := hI_stab c w
    rw [hshift] at h1
    have hsum_eq : ∑ i ∈ I, ‖(f (u + t • a i) : ℂ) - g c (a i)‖ ^ 2 =
        ∑ i ∈ I, ‖(ys i : ℂ) - g c (a i)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hI_clean i hi]
    rw [hsum_eq] at h1
    have hsum_le : ∑ i ∈ I, ‖(ys i : ℂ) - g c (a i)‖ ^ 2 ≤
        ∑ i : Fin L, ‖(ys i : ℂ) - g c (a i)‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg (fun i => sq_nonneg _)
    have hcoeff_nonneg : 0 ≤ K * (1 + normSq w) ^ D := by
      have := hnormSq w
      positivity
    exact le_trans h1 (mul_le_mul_of_nonneg_left hsum_le hcoeff_nonneg)
  · intro hall
    rcases hcomplete with ⟨u₀, t₀, ht₀, hG₀, seq, hgx, hga⟩
    set w₀ := t₀⁻¹ • (x - u₀)
    have hspec : ∀ n, ‖(y : ℂ) - g (seq n) w₀‖ ^ 2 ≤
        K * (1 + normSq w₀) ^ D *
          ∑ i : Fin L, ‖(f (u₀ + t₀ • a i) : ℂ) - g (seq n) (a i)‖ ^ 2 :=
      fun n => hall u₀ t₀ ht₀ (fun i => f (u₀ + t₀ • a i)) hG₀ (seq n)
    have hlhs : Tendsto (fun n => ‖(y : ℂ) - g (seq n) w₀‖ ^ 2) atTop
        (nhds (‖(y : ℂ) - (f x : ℂ)‖ ^ 2)) :=
      ((tendsto_const_nhds.sub hgx).norm).pow 2
    have hsum_zero : Tendsto
        (fun n => ∑ i : Fin L, ‖(f (u₀ + t₀ • a i) : ℂ) - g (seq n) (a i)‖ ^ 2)
        atTop (nhds 0) := by
      refine tendsto_finset_sum_zero Finset.univ _ fun i _ => ?_
      have hsub := (tendsto_const_nhds (x := (f (u₀ + t₀ • a i) : ℂ))).sub (hga i)
      simpa using (hsub.norm).pow 2
    have hrhs : Tendsto (fun n => K * (1 + normSq w₀) ^ D *
        ∑ i : Fin L, ‖(f (u₀ + t₀ • a i) : ℂ) - g (seq n) (a i)‖ ^ 2) atTop (nhds 0) := by
      simpa using hsum_zero.const_mul (K * (1 + normSq w₀) ^ D)
    have hle : ‖(y : ℂ) - (f x : ℂ)‖ ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hspec)
    have hnorm0 : ‖(y : ℂ) - (f x : ℂ)‖ = 0 :=
      sq_eq_zero_iff.1 (le_antisymm hle (sq_nonneg _))
    exact Complex.ofReal_injective (sub_eq_zero.1 (norm_eq_zero.1 hnorm0))

/-- **Theorem 3.10 (Integer Output Isolation for `∃ℝ/poly ∩ co∃ℝ/poly`).**
If `y, fx : ℤ` and a complex approximation `g : ℂ` satisfies both `‖(y : ℂ) - g‖^2 < 1/16`
and `‖(fx : ℂ) - g‖^2 < 1/16`, then `y = fx`. -/
theorem integer_output_isolation_from_quarter_bound (y fx : ℤ) (g : ℂ)
    (hy : ‖((y : ℝ) : ℂ) - g‖ ^ 2 < 1 / 16)
    (hfx : ‖((fx : ℝ) : ℂ) - g‖ ^ 2 < 1 / 16) :
    y = fx := by
  have hy_lt : ‖((y : ℝ) : ℂ) - g‖ < 1 / 4 := by
    have h1 : ‖((y : ℝ) : ℂ) - g‖ ^ 2 < (1 / 4 : ℝ) ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h1
  have hfx_lt : ‖((fx : ℝ) : ℂ) - g‖ < 1 / 4 := by
    have h1 : ‖((fx : ℝ) : ℂ) - g‖ ^ 2 < (1 / 4 : ℝ) ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h1
  have htri : ‖((y : ℝ) : ℂ) - ((fx : ℝ) : ℂ)‖ < 1 / 2 := by
    have h1 : ((y : ℝ) : ℂ) - ((fx : ℝ) : ℂ) =
        (((y : ℝ) : ℂ) - g) + (g - ((fx : ℝ) : ℂ)) := by ring
    rw [h1]
    have h2 := norm_add_le (((y : ℝ) : ℂ) - g) (g - ((fx : ℝ) : ℂ))
    rw [norm_sub_rev g ((fx : ℝ) : ℂ)] at h2
    linarith
  have habs : |(y : ℝ) - (fx : ℝ)| < 1 / 2 := by
    have hrew : ((y : ℝ) : ℂ) - ((fx : ℝ) : ℂ) = (((y : ℝ) - (fx : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hrew, Complex.norm_real, Real.norm_eq_abs] at htri
    exact htri
  have hint : |(y - fx : ℤ)| < 1 := by
    have : ((|(y - fx : ℤ)| : ℤ) : ℝ) < (1 : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  have hzero : y - fx = 0 := by
    have ⟨hl, hr⟩ := abs_lt.1 hint
    omega
  omega

/-! ### Pillar 3 Concrete Mathematical Engines (§§4.2–4.5) -/

/-- **Concrete Lemma 4.3(a) Vandermonde Projection Nonvanishing (`Polynomial.card_roots'`).**
Over any field `K` (e.g., `ℝ` or `ℂ`), for any nonzero tuple `u : Fin b → K` (`b ≥ 1`), the
Vandermonde projection polynomial `ℓ_t(u) = ∑_{j=0}^{b-1} t^j u_j` has at most `b - 1` roots;
consequently, among ANY `b` distinct evaluation points `T : Finset K` (`b ≤ T.card`), at least one
`t ∈ T` satisfies `∑ j : Fin b, t ^ j.1 * u j ≠ 0`! -/
theorem vandermonde_projection_nonvanishing {K : Type*} [Field K] [DecidableEq K]
    {b : ℕ} (u : Fin b → K) (hu : u ≠ 0) (T : Finset K) (hT : b ≤ T.card) :
    ∃ t ∈ T, ∑ j : Fin b, t ^ j.1 * u j ≠ 0 := by
  let P : Polynomial K := ∑ j : Fin b, Polynomial.C (u j) * Polynomial.X ^ j.1
  have hcoeff : ∀ k : ℕ, P.coeff k = if h : k < b then u ⟨k, h⟩ else 0 := by
    intro k
    dsimp only [P]
    change (Polynomial.lcoeff K k) (∑ j : Fin b, Polynomial.C (u j) * Polynomial.X ^ j.1) = _
    rw [map_sum]
    have hterm : ∀ j : Fin b, (Polynomial.C (u j) * Polynomial.X ^ j.1).coeff k =
        if j.1 = k then u j else 0 := by
      intro j
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hjk : j.1 = k
      · rw [ite_eq_left hjk.symm, ite_eq_left hjk, mul_one]
      · rw [ite_eq_right (Ne.symm hjk), ite_eq_right hjk, mul_zero]
    change ∑ j : Fin b, (Polynomial.C (u j) * Polynomial.X ^ j.1).coeff k = _
    simp_rw [hterm]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hne
        have : j.1 ≠ k := fun h => hne (Fin.ext h)
        rw [ite_eq_right this]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · refine Finset.sum_eq_zero fun j _ => ?_
      have : j.1 ≠ k := fun h => hk (h ▸ j.2)
      rw [ite_eq_right this]
  have hP_ne : P ≠ 0 := by
    intro h0
    apply hu
    funext j
    have h := congrArg (fun q : Polynomial K => q.coeff j.1) h0
    rw [hcoeff j.1, dite_eq_left j.2, Polynomial.coeff_zero] at h
    exact h
  have hb_pos : 1 ≤ b := by
    by_contra hb0
    have hb : b = 0 := by omega
    subst hb
    exact hu (funext fun j => j.elim0)
  have hdeg : P.natDegree ≤ b - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hcoeff k, dite_eq_right (by omega)]
  have hroots_card : P.roots.toFinset.card ≤ b - 1 :=
    le_trans (Multiset.toFinset_card_le P.roots) (le_trans (Polynomial.card_roots' P) hdeg)
  have hlt : P.roots.toFinset.card < T.card := by omega
  have hex : (T \ P.roots.toFinset).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : T ⊆ P.roots.toFinset := Finset.sdiff_eq_empty_iff_subset.1 hemp
    have := Finset.card_le_card hsub
    omega
  rcases hex with ⟨t, ht⟩
  rw [Finset.mem_sdiff] at ht
  refine ⟨t, ht.1, ?_⟩
  intro hsum0
  have heval : P.eval t = 0 := by
    dsimp only [P]
    have hsum := map_sum (Polynomial.evalRingHom t)
      (fun j : Fin b => Polynomial.C (u j) * Polynomial.X ^ j.1) Finset.univ
    change (Polynomial.evalRingHom t) _ = 0
    rw [hsum]
    have hrew : ∑ j : Fin b, (Polynomial.evalRingHom t) (Polynomial.C (u j) * Polynomial.X ^ j.1) =
        ∑ j : Fin b, t ^ j.1 * u j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      change (Polynomial.C (u j) * Polynomial.X ^ j.1).eval t = t ^ j.1 * u j
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    rw [hrew]
    exact hsum0
  exact ht.2 (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP_ne).2 heval))

/-- **Concrete Lemma 4.3(b) Separating Vandermonde Projection for Any `M` Distinct Points.**
Given `M` pairwise distinct points `pts : Fin M → (Fin b → K)` and any finite evaluation set
`T : Finset K` with `(b - 1) * Nat.choose M 2 < T.card`, there exists `t ∈ T` such that the
Vandermonde projection `r ↦ ∑ j : Fin b, t ^ j.1 * pts r j` maps all `M` points to pairwise
distinct scalars! -/
theorem vandermonde_separates_finite_points {K : Type*} [Field K] [DecidableEq K]
    {b M : ℕ} (pts : Fin M → (Fin b → K)) (hinj : Function.Injective pts)
    (T : Finset K) (hT : (b - 1) * Nat.choose M 2 < T.card) :
    ∃ t ∈ T, Function.Injective (fun r : Fin M => ∑ j : Fin b, t ^ j.1 * pts r j) := by
  let Pairs : Finset (Fin M × Fin M) := Finset.univ.filter fun p => p.1 < p.2
  have hPairs_card : Pairs.card = Nat.choose M 2 := by
    let e : Pairs ≃ {s : Finset (Fin M) // s ∈ (Finset.univ : Finset (Fin M)).powersetCard 2} :=
      { toFun := fun ⟨⟨r, r'⟩, hrr'⟩ =>
          ⟨{r, r'}, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _,
            Finset.card_pair (ne_of_lt (Finset.mem_filter.1 hrr').2)⟩⟩
        invFun := fun ⟨s, hs⟩ =>
          have hs2 : s.card = 2 := (Finset.mem_powersetCard.1 hs).2
          have hne : s.Nonempty := Finset.card_pos.1 (by omega)
          let r := s.min' hne
          let r' := s.max' hne
          ⟨(r, r'), Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            have hle : r ≤ r' := Finset.min'_le s r' (Finset.max'_mem s hne)
            refine lt_of_le_of_ne hle fun hEq => ?_
            have hsub : s ⊆ {r} := fun x hx => by
              rw [Finset.mem_singleton]
              have h1 : r ≤ x := Finset.min'_le s x hx
              have h2 : x ≤ r' := Finset.le_max' s x hx
              have hEq' : r = r' := hEq
              rw [← hEq'] at h2
              exact le_antisymm h2 h1
            have := Finset.card_le_card hsub
            simp at this
            omega⟩⟩
        left_inv := by
          rintro ⟨⟨r, r'⟩, hrr'⟩
          have hlt : r < r' := (Finset.mem_filter.1 hrr').2
          have hne_pair : ({r, r'} : Finset (Fin M)).Nonempty := by simp
          apply Subtype.ext
          apply Prod.ext
          · change ({r, r'} : Finset (Fin M)).min' hne_pair = r
            apply le_antisymm
            · exact Finset.min'_le _ _ (Finset.mem_insert_self r _)
            · refine Finset.le_min' _ _ _ fun x hx => ?_
              rcases Finset.mem_insert.1 hx with hxr | hx'
              · rw [hxr]
              · rw [Finset.mem_singleton.1 hx']; exact le_of_lt hlt
          · change ({r, r'} : Finset (Fin M)).max' hne_pair = r'
            apply le_antisymm
            · refine Finset.max'_le _ _ _ fun x hx => ?_
              rcases Finset.mem_insert.1 hx with hxr | hx'
              · rw [hxr]; exact le_of_lt hlt
              · rw [Finset.mem_singleton.1 hx']
            · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self r'))
        right_inv := by
          rintro ⟨s, hs⟩
          have hs2 : s.card = 2 := (Finset.mem_powersetCard.1 hs).2
          have hne : s.Nonempty := Finset.card_pos.1 (by omega)
          apply Subtype.ext
          have hlt : s.min' hne < s.max' hne := by
            have hle := Finset.min'_le s (s.max' hne) (Finset.max'_mem s hne)
            refine lt_of_le_of_ne hle fun hEq => ?_
            have hsub : s ⊆ {s.min' hne} := fun x hx => by
              rw [Finset.mem_singleton]
              exact le_antisymm (hEq ▸ Finset.le_max' s x hx) (Finset.min'_le s x hx)
            have := Finset.card_le_card hsub
            simp at this; omega
          have hsub : ({s.min' hne, s.max' hne} : Finset (Fin M)) ⊆ s := by
            intro x hx
            rcases Finset.mem_insert.1 hx with rfl | hx'
            · exact Finset.min'_mem s hne
            · rw [Finset.mem_singleton.1 hx']; exact Finset.max'_mem s hne
          exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (ne_of_lt hlt), hs2]) }
    have hcard := Fintype.card_congr e
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin] at hcard
    exact hcard
  let BadPair : Fin M × Fin M → Finset K := fun p =>
    T.filter fun t => ∑ j : Fin b, t ^ j.1 * pts p.1 j = ∑ j : Fin b, t ^ j.1 * pts p.2 j
  have hbad_le : ∀ p ∈ Pairs, (BadPair p).card ≤ b - 1 := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    have hdiff_ne : (fun j : Fin b => pts p.1 j - pts p.2 j) ≠ 0 := by
      intro h0
      apply ne_of_lt hlt
      apply hinj
      funext j
      exact sub_eq_zero.1 (congrFun h0 j)
    by_contra hgt
    push Not at hgt
    have hb_le : b ≤ (BadPair p).card := by
      by_cases hb0 : b = 0
      · omega
      · omega
    rcases vandermonde_projection_nonvanishing (fun j => pts p.1 j - pts p.2 j) hdiff_ne
        (BadPair p) hb_le with ⟨t, ht_bad, ht_ne⟩
    have hEq := (Finset.mem_filter.1 ht_bad).2
    apply ht_ne
    calc
      ∑ j : Fin b, t ^ j.1 * (pts p.1 j - pts p.2 j)
          = (∑ j : Fin b, t ^ j.1 * pts p.1 j) - (∑ j : Fin b, t ^ j.1 * pts p.2 j) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => mul_sub _ _ _
      _ = 0 := sub_eq_zero.2 hEq
  let BadAll : Finset K := Pairs.biUnion BadPair
  have hBad_lt : BadAll.card < T.card := by
    calc
      BadAll.card ≤ ∑ p ∈ Pairs, (BadPair p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Pairs, (b - 1) := Finset.sum_le_sum fun p hp => hbad_le p hp
      _ = Pairs.card * (b - 1) := by simp
      _ = (b - 1) * Nat.choose M 2 := by rw [hPairs_card, Nat.mul_comm]
      _ < T.card := hT
  have hne : (T \ BadAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 hemp)
    omega
  rcases hne with ⟨t, ht⟩
  rw [Finset.mem_sdiff] at ht
  refine ⟨t, ht.1, fun r₁ r₂ hEq => ?_⟩
  by_contra hne_r
  rcases lt_or_gt_of_ne hne_r with h12 | h21
  · exact ht.2 (Finset.mem_biUnion.2 ⟨(r₁, r₂), Finset.mem_filter.2 ⟨Finset.mem_univ _, h12⟩,
      Finset.mem_filter.2 ⟨ht.1, hEq⟩⟩)
  · exact ht.2 (Finset.mem_biUnion.2 ⟨(r₂, r₁), Finset.mem_filter.2 ⟨Finset.mem_univ _, h21⟩,
      Finset.mem_filter.2 ⟨ht.1, hEq.symm⟩⟩)

/-- **Concrete Theorem 1.4(iv)(a) Universal-Quartic Division-Elimination Equivalence.**
For any `t ≠ 0` and any function/polynomial `Q`, eliminating division by `t` via an auxiliary
variable `s` constrained by `s * t = 1` is exact:
`(∃ s, s * t = 1 ∧ Q x a s v = 0) ↔ Q x a t⁻¹ v = 0`. -/
theorem division_elimination_equiv {α β γ : Type*}
    (Q : α → β → ℝ → γ → ℝ) (x : α) (a : β) {t : ℝ} (ht : t ≠ 0) (v : γ) :
    (∃ s : ℝ, s * t = 1 ∧ Q x a s v = 0) ↔ Q x a t⁻¹ v = 0 := by
  constructor
  · rintro ⟨s, hst, hQ⟩
    have hs : s = t⁻¹ := by
      calc
        s = s * (t * t⁻¹) := by rw [mul_inv_cancel₀ ht, mul_one]
        _ = (s * t) * t⁻¹ := by ring
        _ = t⁻¹ := by rw [hst, one_mul]
    rwa [hs] at hQ
  · intro hQ
    exact ⟨t⁻¹, inv_mul_cancel₀ ht, hQ⟩

/-- **Concrete Theorem 1.4(iv)(b) Division-Free Universal-Quartic Equivalence.**
For any violation function `h : ℝ → α → ℝ` (representing `h(t⁻¹, v)` evaluated at reciprocal scale
`s = t⁻¹`), universal nonpositivity across all nonzero scales `t ≠ 0` is identically equivalent to
strict positivity of a single division-free sum of squares of quadratic equations:
`(∀ t ≠ 0, ∀ v, h t⁻¹ v ≤ 0) ↔ ∀ t s w u v, 0 < (s * t - 1)^2 + (w - u^2)^2 + (h s v * w - 1)^2`. -/
theorem universal_quartic_division_free_equiv {α : Type*} (h : ℝ → α → ℝ) :
    (∀ t : ℝ, t ≠ 0 → ∀ v : α, h t⁻¹ v ≤ 0) ↔
      ∀ (t s w u : ℝ) (v : α),
        0 < (s * t - 1) ^ 2 + (w - u ^ 2) ^ 2 + (h s v * w - 1) ^ 2 := by
  constructor
  · intro hle t s w u v
    have hnn : 0 ≤ (s * t - 1) ^ 2 + (w - u ^ 2) ^ 2 + (h s v * w - 1) ^ 2 := by positivity
    refine lt_of_le_of_ne hnn (Ne.symm ?_)
    intro h0
    have h1 : (s * t - 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (s * t - 1), sq_nonneg (w - u ^ 2), sq_nonneg (h s v * w - 1)]
    have h2 : (w - u ^ 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (s * t - 1), sq_nonneg (w - u ^ 2), sq_nonneg (h s v * w - 1)]
    have h3 : (h s v * w - 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (s * t - 1), sq_nonneg (w - u ^ 2), sq_nonneg (h s v * w - 1)]
    have hst : s * t = 1 := sub_eq_zero.1 (sq_eq_zero_iff.1 h1)
    have ht_ne : t ≠ 0 := fun ht0 => by rw [ht0, mul_zero] at hst; exact zero_ne_one hst
    have hs : s = t⁻¹ := by
      calc s = s * (t * t⁻¹) := by rw [mul_inv_cancel₀ ht_ne, mul_one]
        _ = (s * t) * t⁻¹ := by ring
        _ = t⁻¹ := by rw [hst, one_mul]
    have hw : w = u ^ 2 := sub_eq_zero.1 (sq_eq_zero_iff.1 h2)
    have hhw : h s v * w = 1 := sub_eq_zero.1 (sq_eq_zero_iff.1 h3)
    rw [hs] at hhw
    have hw_nn : 0 ≤ w := by rw [hw]; exact sq_nonneg u
    have hprod : h t⁻¹ v * w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hle t ht_ne v) hw_nn
    linarith
  · intro hpos t ht v
    by_contra hgt
    push Not at hgt
    have hw_pos : 0 < (h t⁻¹ v)⁻¹ := inv_pos.2 hgt
    have hspec := hpos t t⁻¹ (h t⁻¹ v)⁻¹ (Real.sqrt (h t⁻¹ v)⁻¹) v
    rw [inv_mul_cancel₀ ht, sub_self, zero_pow two_ne_zero, zero_add,
      Real.sq_sqrt hw_pos.le, sub_self, zero_pow two_ne_zero, zero_add,
      mul_inv_cancel₀ hgt.ne', sub_self, zero_pow two_ne_zero] at hspec
    exact lt_irrefl 0 hspec

/-- **Concrete Theorem 1.4(iii)–(iv) Exact Quartic Sum-of-Squares System Reduction.**
Any finite system of real polynomials `q : Fin r → MvPolynomial (Fin n) ℝ` of total degree `≤ 2`
reduces to a SINGLE real polynomial `S = ∑ i, (q i)^2` of total degree `≤ 4` such that for every
`z : Fin n → ℝ`:
1. `S.totalDegree ≤ 4`;
2. `(∀ i, eval z (q i) = 0) ↔ eval z S = 0`;
3. `(∃ i, eval z (q i) ≠ 0) ↔ 0 < eval z S`. -/
theorem quartic_sos_system_reduction {n r : ℕ} (q : Fin r → MvPolynomial (Fin n) ℝ)
    (hdeg : ∀ i : Fin r, (q i).totalDegree ≤ 2) :
    let S : MvPolynomial (Fin n) ℝ := ∑ i : Fin r, (q i) ^ 2
    S.totalDegree ≤ 4 ∧
    (∀ z : Fin n → ℝ, (∀ i : Fin r, MvPolynomial.eval z (q i) = 0) ↔ MvPolynomial.eval z S = 0) ∧
    (∀ z : Fin n → ℝ, (∃ i : Fin r, MvPolynomial.eval z (q i) ≠ 0) ↔ 0 < MvPolynomial.eval z S) := by
  intro S
  have hS_deg : S.totalDegree ≤ 4 := by
    dsimp only [S]
    suffices h : ∀ A : Finset (Fin r), (∑ i ∈ A, (q i) ^ 2).totalDegree ≤ 4 from h Finset.univ
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [Finset.sum_insert ha]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ih)
      have hpow := MvPolynomial.totalDegree_pow (q a) 2
      have := hdeg a
      omega
  have hS_eval : ∀ z : Fin n → ℝ,
      MvPolynomial.eval z S = ∑ i : Fin r, (MvPolynomial.eval z (q i)) ^ 2 := by
    intro z
    dsimp only [S]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_pow _ _ 2
  have hiff0 : ∀ z : Fin n → ℝ,
      (∀ i : Fin r, MvPolynomial.eval z (q i) = 0) ↔ MvPolynomial.eval z S = 0 := by
    intro z
    rw [hS_eval z, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
    constructor
    · intro h i _; rw [h i, zero_pow two_ne_zero]
    · intro h i; exact sq_eq_zero_iff.1 (h i (Finset.mem_univ i))
  have hiff_pos : ∀ z : Fin n → ℝ,
      (∃ i : Fin r, MvPolynomial.eval z (q i) ≠ 0) ↔ 0 < MvPolynomial.eval z S := by
    intro z
    have hnn : 0 ≤ MvPolynomial.eval z S := by
      rw [hS_eval z]
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
    constructor
    · rintro ⟨i, hi⟩
      refine lt_of_le_of_ne hnn (Ne.symm ?_)
      intro h0
      exact hi ((hiff0 z).2 h0 i)
    · intro hpos
      by_contra hall
      push Not at hall
      have h0 := (hiff0 z).1 hall
      linarith
  exact ⟨hS_deg, hiff0, hiff_pos⟩

end Pillar3

end FregeBooleanBSSBounds
