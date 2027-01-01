/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Integral.SqrtProduct
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Bounded actual kernel integrals preserve strong square-integral limits -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace RicciFlow.Analysis.IntegralKernel
variable {X Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
/-- A uniformly bounded measurable kernel sends an integrable datum to a
bounded actual integral. No mass or positivity assumption is required. -/
theorem norm_integral_kernel_le (K : X → Y → ℝ) {C : ℝ}
    (hK : ∀ x, AEStronglyMeasurable (K x) μ) (hC : ∀ x y, ‖K x y‖ ≤ C)
    {f : Y → ℝ} (hf : Integrable f μ) (x : X) :
    ‖∫ y, K x y * f y ∂μ‖ ≤ C * ∫ y, ‖f y‖ ∂μ := by
  have hi := hf.bdd_mul (hK x) (Eventually.of_forall (hC x))
  calc
    _ ≤ ∫ y, ‖K x y * f y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, C * ‖f y‖ ∂μ := by
      apply integral_mono hi.norm (hf.norm.const_mul C)
      intro y
      change ‖K x y * f y‖ ≤ C * ‖f y‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x y) (norm_nonneg _)
    _ = _ := integral_const_mul _ _

/-- Strong square-integral convergence gives uniform convergence of actual
integrals against one bounded kernel, for a finite source measure. -/
theorem tendstoUniformly_integral_kernel_of_square_limit
    (K : X → Y → ℝ) {C : ℝ}
    (hK : ∀ x, AEStronglyMeasurable (K x) μ) (hC : ∀ x y, ‖K x y‖ ≤ C)
    {v : ℕ → Y → ℝ} {u : Y → ℝ} (hu : MemLp u 2 μ) (hv : ∀ j, MemLp (v j) 2 μ)
    (hl : Tendsto (fun j => ∫ y, (v j y - u y) ^ 2 ∂μ) atTop (𝓝 0)) :
    TendstoUniformly (fun j x => ∫ y, K x y * v j y ∂μ)
      (fun x => ∫ y, K x y * u y ∂μ) atTop := by
  have hC' (x : X) (y : Y) : ‖K x y‖ ≤ max C 0 := (hC x y).trans (le_max_left _ _)
  have hui := hu.integrable (by norm_num)
  have hvi (j : ℕ) := (hv j).integrable (by norm_num)
  have he (j : ℕ) := (hv j).sub hu
  have hes (j : ℕ) := (memLp_two_iff_integrable_sq (he j).aestronglyMeasurable).1 (he j)
  have hcs (j : ℕ) := Integration.Integral.integrable_and_abs_integral_le_of_sq_le_mul
    (a := fun _ : Y => (1 : ℝ)) (b := fun y => (v j y - u y) ^ 2)
    (c := fun y => ‖v j y - u y‖) (integrable_const 1) (hes j)
    (Eventually.of_forall fun _ => zero_le_one)
    (Eventually.of_forall fun y => sq_nonneg _)
    (he j).aestronglyMeasurable.norm
    (Eventually.of_forall fun y => by simp only [Real.norm_eq_abs, sq_abs, one_mul, le_refl])
  have hb (j : ℕ) (x : X) :
      dist (∫ y, K x y * u y ∂μ) (∫ y, K x y * v j y ∂μ) ≤
      max C 0 * (Real.sqrt (μ.real univ) * Real.sqrt (∫ y, (v j y - u y) ^ 2 ∂μ)) := by
    rw [dist_comm, dist_eq_norm, ← integral_sub
      ((hvi j).bdd_mul (hK x) (Eventually.of_forall (hC' x)))
      (hui.bdd_mul (hK x) (Eventually.of_forall (hC' x)))]
    have hid : (fun y => K x y * v j y - K x y * u y) =
        (fun y => K x y * (v j y - u y)) := by funext y; ring
    rw [hid]
    apply (norm_integral_kernel_le K hK hC' ((hvi j).sub hui) x).trans
    apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
    have hh := (hcs j).2
    have hn : 0 ≤ ∫ y, ‖v j y - u y‖ ∂μ := integral_nonneg fun y => norm_nonneg _
    simpa only [integral_const, smul_eq_mul, mul_one, abs_of_nonneg hn,
      Pi.sub_apply] using hh
  have hz : Tendsto (fun j => max C 0 *
      (Real.sqrt (μ.real univ) * Real.sqrt (∫ y, (v j y - u y) ^ 2 ∂μ))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using
      (hl.sqrt.const_mul (Real.sqrt (μ.real univ))).const_mul (max C 0)
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  filter_upwards [(tendsto_order.1 hz).2 ε hε] with j hj x
  exact (hb j x).trans_lt hj

end RicciFlow.Analysis.IntegralKernel
