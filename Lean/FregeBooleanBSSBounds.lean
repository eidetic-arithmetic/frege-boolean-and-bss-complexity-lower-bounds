import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# De Morgan Frege Lower Bounds, Slowly Growing Degree Boolean Bounds, and BSS Hierarchy Separation & Collapse

This module provides a Lean 4.36.0 + Mathlib v4.36.0 formalization of the downstream quantitative,
analytic, and logical reductions across three pillars of complexity lower bounds, conditional on
explicit typed interfaces packaging both OpenAI's Nov 24, 2026 theorems and the paper's own
geometric, routing, compression, and extraction engines:

1. **Pillar 1 — De Morgan Frege Large-Line Distribution, Length–Size Tradeoffs, & Stieltjes Transport:**
   - Exact analytic inversion of the expander large-line interface
     `S * (b + 1) * t * (1 + log(n / t))^2 ≥ c * n^2` (`frege_log_interface_inversion`);
   - Length–size tradeoff `⌈log(n + L)⌉ ≥ c' * n^2 / (S * (1 + log(S / n))^2)`
     (`frege_length_size_tradeoff`) and exponential proof length under linear formula cap
     `S ≤ C₀ * n` (`frege_linear_cap_exponential_length`);
   - Uncapped total written size lower bound `Ω(n^2 * log(log n) / (log n)^3)`
     (`frege_uncapped_total_size`) via a self-contained layer-cake rank summation lemma
     (`sum_ge_of_rank_lower_bounds`) and harmonic lower bound (`harmonic_sum_ge_log`);
   - Tight Hamming-graph length–size tradeoff `Ω(N^2 / S)` (`hamming_exact_tradeoff`) and uncapped
     total size `Ω(N^2 * log(log N) / log N)` (`hamming_uncapped_total_size`);
   - Exact Stieltjes derivative scale-change inequalities (`stieltjes_scale_change_bound`), inductive
     padded-cost inflation bound on arbitrary formula trees (`padded_cost_inflation_bound`), and
     moment-cap tradeoffs from `∑ s(F)^p ≥ c_p * N^{2p}` (`moment_cap_tradeoff`,
     `quadratic_total_forces_large_line`).

2. **Pillar 2 — Superlinear Unrestricted Boolean Lower Bounds at Arbitrarily Slow Degree Growth & Fixed-Degree Dichotomy:**
   - Exact affine contraction iteration (`affine_contraction_iter`) and exact batch-volume
     contradiction engine (`batch_descent_contradiction`) from OpenAI's Nov 24, 2026 volume theorem;
   - Explicit superlinear lower bound `Ω(n * d(n)^c)` for any divergent degree schedule
     `d(n) ≤ log n` (`slow_degree_superlinear_bound`);
   - All-large-length superlinear lower bound `Ω(n * (log log n)^γ)` at degree
     `O((log log n)^{1 - ε})` (`all_large_lengths_iterated_log_bound`);
   - Exact **Fixed-Degree Quartic Dichotomy** (`fixed_degree_quartic_dichotomy`);
   - Concavity-based product lower bound for the question-rank degree bottleneck
     (`question_rank_product_lower_bound`).

3. **Pillar 3 — BSS Alternation Extraction, `PH_ℝ`/`PH_ℂ` Separation, Universal Quartic Collapse, & Uniform Compilation:**
   - Linear-in-blocks degree-recurrence bound (`alternation_degree_recurrence`);
   - Alternation–size tradeoff `(k + 1) * log(s + N + 2) ≥ c * (log N)^2 / (log log N)^2`
     (`alternation_size_tradeoff`), growing block requirement `k(N) = Ω(log N / (log log N)^2)`
     (`poly_size_requires_growing_blocks`), and separation from `PH_ℝ` and `PH_ℂ`
     (`not_in_PH_R`, `not_in_PH_C`);
   - Concrete real-algebraic universal inequality characterization
     (`universal_inequality_characterizes_graph`), sum-of-squares quartic positivity gadget
     (`strict_positivity_sum_of_squares_equiv`), and three-way nonuniform collapse equivalence
     (`nonuniform_PH_R_collapse_tfae`);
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

end Pillar3

end FregeBooleanBSSBounds
