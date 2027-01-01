/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.CausalFactorial
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The actual scalar causal resolvent

The alternating series of actual left-recursive causal kernel integrals is
absolutely convergent and uniformly convergent on each bounded time-difference
horizon. Its measurable causal sum satisfies the left resolvent equation,
with genuine integrability proved from the density and kernel bounds.

The equation follows from the finite cancellation identity and a direct
finite-measure uniform integral-error estimate. This module asserts no
continuity, derivatives, geometric residual producer, or heat equation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace MeasureTheory

/-- Actual alternating sum of the accepted integral-kernel iterates. -/
def leftKernelResolvent {X : Type*} [MeasurableSpace X] (ν : Measure X) (E : X → X → ℝ)
    (p q : X) : ℝ := ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * leftKernelIterate ν E n p q

private theorem majorant_summable (A V T : ℝ) :
    Summable (fun n : ℕ => A * (A * V * T) ^ n / (n.factorial : ℝ)) := by
  simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (A * V * T)).mul_left A

private theorem tendsto_integral_uniform {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] {F : ℕ → X → ℝ} {f : X → ℝ}
    (hF : ∀ n, Integrable (F n) ν) (hf : Integrable f ν)
    (hu : TendstoUniformly F f atTop) :
    Tendsto (fun n => ∫ x, F n x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hden : 0 < ν.real univ + 1 := by positivity
  have hδ : 0 < ε / (ν.real univ + 1) := div_pos hε hden
  filter_upwards [(Metric.tendstoUniformly_iff.1 hu) _ hδ] with n hn
  rw [dist_eq_norm, ← integral_sub (hF n) hf]
  calc
    ‖∫ x, F n x - f x ∂ν‖ ≤ (ε / (ν.real univ + 1)) * ν.real univ := by
      apply norm_integral_le_of_norm_le_const
      exact Eventually.of_forall fun x => by
        simpa [dist_eq_norm, norm_sub_rev] using (hn x).le
    _ < (ε / (ν.real univ + 1)) * (ν.real univ + 1) :=
      mul_lt_mul_of_pos_left (lt_add_one _) hδ
    _ = ε := div_mul_cancel₀ _ hden.ne'

private theorem integrable_partial_product {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (E : X → X → ℝ)
    (hEm : Measurable (Function.uncurry E)) (A : ℝ) (hA : 0 ≤ A)
    (hEb : ∀ p q, ‖E p q‖ ≤ A) (N : ℕ) (p q : X) :
    Integrable (fun z => E p z * (∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) *
      leftKernelIterate ν E n z q)) ν := by
  have hint (n : ℕ) : Integrable (fun z => E p z * leftKernelIterate ν E n z q) ν := by
    obtain ⟨hm, hb⟩ := leftKernelIterate_measurable_norm_le ν E hEm A hA hEb n
    have hmeas : Measurable (fun z => E p z * leftKernelIterate ν E n z q) :=
      (hEm.comp (measurable_const.prodMk measurable_id)).mul
        (hm.comp (measurable_id.prodMk measurable_const))
    apply (integrable_const (A * (A * (A * ν.real univ) ^ n))).mono'
      hmeas.aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      rw [norm_mul]
      exact mul_le_mul (hEb p z) (hb z q) (norm_nonneg _) hA
  simp_rw [Finset.mul_sum, mul_left_comm (E p _)]
  exact integrable_finsetSum _ (fun n _ => (hint n).const_mul _)

variable {M : Type*} [MeasurableSpace M] (μ : Measure M) [SFinite μ]
    (a b V : ℝ) (hV : 0 ≤ V) (ρ : ℝ × M → ℝ≥0) (hρ : Measurable ρ)
    (hmass : ∀ r ∈ Icc a b, (∫⁻ z, (ρ (r, z) : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal V)
    (E : (ℝ × M) → (ℝ × M) → ℝ) (hEm : Measurable (Function.uncurry E))
    (A : ℝ) (hA : 0 ≤ A) (hEb : ∀ p q, ‖E p q‖ ≤ A)
    (hEc : ∀ p q, p.1 ≤ q.1 → E p q = 0)

include hV hρ hmass hEm hA hEb hEc in
private theorem horizon_bound (T : ℝ) (hT : 0 ≤ T) (n : ℕ) (p q : ℝ × M)
    (hpq : p.1 - q.1 ≤ T) :
    ‖(-1 : ℝ) ^ (n + 1) * leftKernelIterate (spacetimeMeasure μ a b ρ) E n p q‖ ≤
      A * (A * V * T) ^ n / (n.factorial : ℝ) := by
  rw [norm_mul]
  simp only [norm_pow, norm_neg, norm_one, one_pow, one_mul]
  by_cases hqp : q.1 < p.1
  · calc
      ‖leftKernelIterate (spacetimeMeasure μ a b ρ) E n p q‖ ≤
          A ^ (n + 1) * V ^ n * (p.1 - q.1) ^ n / (n.factorial : ℝ) :=
        leftKernelIterate_norm_le_factorial μ a b V hV ρ hρ hmass E hEm A hA hEb hEc n p q hqp
      _ ≤ A ^ (n + 1) * V ^ n * T ^ n / (n.factorial : ℝ) := by gcongr
      _ = A * (A * V * T) ^ n / (n.factorial : ℝ) := by
        simp only [mul_pow, pow_succ]
        ring
  · rw [leftKernelIterate_causal (spacetimeMeasure μ a b ρ) Prod.fst E hEc n p q
      (le_of_not_gt hqp), norm_zero]
    positivity

include hV hρ hmass hEm hA hEb hEc in
/-- Absolute convergence of the actual causal integral iterates at every pair of endpoints. -/
theorem leftKernelIterate_summable_norm (p q : ℝ × M) :
    Summable (fun n : ℕ => ‖leftKernelIterate (spacetimeMeasure μ a b ρ) E n p q‖) := by
  let T := max 0 (p.1 - q.1)
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ (majorant_summable A V T)
  intro n
  simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using
    horizon_bound μ a b V hV ρ hρ hmass E hEm A hA hEb hEc T
      (le_max_left _ _) n p q (le_max_right _ _)

include hV hρ hmass hEm hA hEb hEc in
private theorem signed_iterate_summable (p q : ℝ × M) :
    Summable (fun n : ℕ => (-1 : ℝ) ^ (n + 1) *
      leftKernelIterate (spacetimeMeasure μ a b ρ) E n p q) := by
  apply Summable.of_norm
  simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using
    leftKernelIterate_summable_norm μ a b V hV ρ hρ hmass E hEm A hA hEb hEc p q

include hV hρ hmass hEm hA hEb hEc in
/-- The actual alternating partial sums converge uniformly on every bounded
time-difference horizon. -/
theorem leftKernelResolvent_tendstoUniformlyOn (T : ℝ) (hT : 0 ≤ T) :
    TendstoUniformlyOn (fun N => fun pq : (ℝ × M) × (ℝ × M) =>
      ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) *
        leftKernelIterate (spacetimeMeasure μ a b ρ) E n pq.1 pq.2)
      (fun pq => leftKernelResolvent (spacetimeMeasure μ a b ρ) E pq.1 pq.2) atTop
      {pq | pq.1.1 - pq.2.1 ≤ T} := by
  exact tendstoUniformlyOn_tsum_nat (majorant_summable A V T)
    (fun n pq hpq => horizon_bound μ a b V hV ρ hρ hmass E hEm A hA hEb hEc T hT n
      pq.1 pq.2 hpq)

/-- Joint measurability of the actual alternating series for a bounded measurable kernel
on a finite measure space. Convergence and the resolvent equation are separate conclusions. -/
theorem leftKernelResolvent_measurable {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (E : X → X → ℝ)
    (hEm : Measurable (Function.uncurry E)) (A : ℝ) (hA : 0 ≤ A)
    (hEb : ∀ p q, ‖E p q‖ ≤ A) :
    Measurable (Function.uncurry (leftKernelResolvent ν E)) := by
  apply Measurable.tsum
  intro n
  exact measurable_const.mul (leftKernelIterate_measurable_norm_le ν E hEm A hA hEb n).1

/-- The actual alternating series retains causal support for any measure and time map. -/
theorem leftKernelResolvent_causal {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (τ : X → ℝ) (E : X → X → ℝ)
    (hEc : ∀ p q, τ p ≤ τ q → E p q = 0) (p q : X) (hpq : τ p ≤ τ q) :
    leftKernelResolvent ν E p q = 0 := by
  simp only [leftKernelResolvent, leftKernelIterate_causal ν τ E hEc _ p q hpq, mul_zero, tsum_zero]

include hV hρ hmass hEm hA hEb hEc in
private theorem resolvent_bound (T : ℝ) (hT : 0 ≤ T) (p q : ℝ × M)
    (hpq : p.1 - q.1 ≤ T) :
    ‖leftKernelResolvent (spacetimeMeasure μ a b ρ) E p q‖ ≤
      ∑' n : ℕ, A * (A * V * T) ^ n / (n.factorial : ℝ) := by
  exact tsum_of_norm_bounded (majorant_summable A V T).hasSum
    (fun n => horizon_bound μ a b V hV ρ hρ hmass E hEm A hA hEb hEc T hT n p q hpq)

include hV hρ hmass hEm hA hEb hEc in
private theorem product_uniform (p q : ℝ × M) :
    TendstoUniformly (fun N z => E p z * (∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) *
      leftKernelIterate (spacetimeMeasure μ a b ρ) E n z q))
      (fun z => E p z * leftKernelResolvent (spacetimeMeasure μ a b ρ) E z q) atTop := by
  let T := max 0 (p.1 - q.1)
  have hT : 0 ≤ T := le_max_left _ _
  have hpq : p.1 - q.1 ≤ T := le_max_right _ _
  have hu := leftKernelResolvent_tendstoUniformlyOn μ a b V hV ρ hρ hmass E hEm A hA hEb hEc T hT
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  have hden : 0 < A + 1 := by positivity
  have hδ : 0 < ε / (A + 1) := div_pos hε hden
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hu) _ hδ] with N hN
  intro z
  by_cases hz : z.1 - q.1 ≤ T
  · rw [Real.dist_eq, ← mul_sub, abs_mul]
    have herr := hN (z,q) hz
    rw [Real.dist_eq] at herr
    calc
      |E p z| * |leftKernelResolvent (spacetimeMeasure μ a b ρ) E z q -
          ∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) *
            leftKernelIterate (spacetimeMeasure μ a b ρ) E n z q| ≤
          A * (ε / (A + 1)) := mul_le_mul (hEb p z) herr.le (abs_nonneg _) hA
      _ < (A + 1) * (ε / (A + 1)) := mul_lt_mul_of_pos_right (lt_add_one _) hδ
      _ = ε := mul_div_cancel₀ _ hden.ne'
  · have hpz : p.1 ≤ z.1 := by linarith
    simpa [hEc p z hpz] using hε

include hV hρ hmass hEm hA hEb hEc in
/-- The left convolution with the actual infinite resolvent is genuinely Bochner integrable. -/
theorem integrable_mul_leftKernelResolvent (p q : ℝ × M) :
    Integrable (fun z => E p z * leftKernelResolvent (spacetimeMeasure μ a b ρ) E z q)
      (spacetimeMeasure μ a b ρ) := by
  let ν := spacetimeMeasure μ a b ρ
  let : IsFiniteMeasure ν := spacetimeMeasure_isFiniteMeasure μ a b V ρ hρ hmass
  let T := max 0 (p.1 - q.1)
  let B := ∑' n : ℕ, A * (A * V * T)^n / (n.factorial : ℝ)
  have hT : 0 ≤ T := le_max_left _ _
  have hB : 0 ≤ B := tsum_nonneg fun n => by positivity
  have hm := leftKernelResolvent_measurable ν E hEm A hA hEb
  apply (integrable_const (A * B)).mono'
    ((hEm.comp (measurable_const.prodMk measurable_id)).mul
      (hm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  change ‖E p z * leftKernelResolvent (spacetimeMeasure μ a b ρ) E z q‖ ≤ A * B
  by_cases hz : z.1 - q.1 ≤ T
  · rw [norm_mul]
    exact mul_le_mul (hEb p z)
      (resolvent_bound μ a b V hV ρ hρ hmass E hEm A hA hEb hEc T hT z q hz)
      (norm_nonneg _) hA
  · have hpz : p.1 ≤ z.1 := by have := le_max_right 0 (p.1 - q.1); dsimp [T] at hz; linarith
    simpa [hEc p z hpz] using mul_nonneg hA hB

include hV hρ hmass hEm hA hEb hEc in
/-- The actual scalar causal resolvent identity, obtained from finite cancellation
and a finite-measure uniform integral-error bound. -/
theorem leftKernelResolvent_identity (p q : ℝ × M) :
    E p q + leftKernelResolvent (spacetimeMeasure μ a b ρ) E p q +
      (∫ z, E p z * leftKernelResolvent (spacetimeMeasure μ a b ρ) E z q
        ∂spacetimeMeasure μ a b ρ) = 0 := by
  let ν := spacetimeMeasure μ a b ρ
  let : IsFiniteMeasure ν := spacetimeMeasure_isFiniteMeasure μ a b V ρ hρ hmass
  let T := max 0 (p.1 - q.1)
  have hT : 0 ≤ T := le_max_left _ _
  have hpq : p.1 - q.1 ≤ T := le_max_right _ _
  have hS := (signed_iterate_summable μ a b V hV ρ hρ hmass E hEm A hA hEb hEc p q).hasSum
    |>.tendsto_sum_nat
  have hI := tendsto_integral_uniform ν
    (fun N => integrable_partial_product ν E hEm A hA hEb N p q)
    (integrable_mul_leftKernelResolvent μ a b V hV ρ hρ hmass E hEm A hA hEb hEc p q)
    (product_uniform μ a b V hV ρ hρ hmass E hEm A hA hEb hEc p q)
  have hrem : Tendsto (fun N => (-1 : ℝ) ^ N * leftKernelIterate ν E N p q)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm _ (majorant_summable A V T).tendsto_atTop_zero
    intro N
    simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using
      horizon_bound μ a b V hV ρ hρ hmass E hEm A hA hEb hEc T hT N p q hpq
  have hzero : Tendsto (fun N => E p q +
      (∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) * leftKernelIterate ν E n p q) +
      (∫ z, E p z * (∑ n ∈ Finset.range N, (-1 : ℝ) ^ (n + 1) *
        leftKernelIterate ν E n z q) ∂ν)) atTop (𝓝 0) := by
    convert hrem using 1
    funext N
    exact leftKernelIterate_finite_resolvent ν E hEm A hA hEb N p q
  exact tendsto_nhds_unique ((tendsto_const_nhds.add hS).add hI) hzero

end MeasureTheory
