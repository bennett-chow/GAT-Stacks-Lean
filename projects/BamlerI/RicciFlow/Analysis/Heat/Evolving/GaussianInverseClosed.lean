/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GaussianInverse

/-!
# Gaussian scaled-quantile comparison on the closed scale interval

The explicit scaled standard quantile extends continuously by zero at Gaussian
scale zero. Its gradient bound therefore includes that face. This does not
assert an inverse identity for a zero-variance Gaussian or redefine the pinned
paper's inverse, which is defined only at positive scale.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory ProbabilityTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature

namespace RicciFlow.Analysis.Heat.Evolving

/-- The explicit scaled quantile has zero continuous limit as the positive
Gaussian scale decreases to zero. No zero-scale inverse law is asserted. -/
theorem tendsto_gaussian_scaled_quantile_zero (p : ℝ) :
    Tendsto (fun σ : ℝ => Real.sqrt (2 * σ) * gaussianQuantile 0 1 p)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous (fun σ : ℝ => Real.sqrt (2 * σ) * gaussianQuantile 0 1 p) := by
    fun_prop
  simpa only [mul_zero, Real.sqrt_zero, zero_mul] using
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- Theorem 4.1's explicit scaled-quantile estimate on every closed time face.
At zero Gaussian scale the composed function is constant zero. At positive
scale this is the accepted inverse-Gaussian comparison without any change. -/
theorem gaussian_scaled_quantile_gradient_le_one_closed
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t T : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (htb : t ≤ b) (hT : 0 ≤ T)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s t ×ˢ univ))
    (hi : ∀ r ∈ Icc s t, ∀ y, u r y ∈ Ioo (0 : ℝ) 1)
    (hforward : ∀ r ∈ Ioo s t, ∀ y : M, HasDerivAt (fun q => u q y)
      (laplacian (LeviCivita (g r)) (g r) (u r) y) r)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (hinit : 0 < T → ∀ x,
      Real.sqrt ((g s).inner x
        (gradientFun (g s) (fun y => Real.sqrt (2*T) * gaussianQuantile 0 1 (u s y)) x)
        (gradientFun (g s)
          (fun y => Real.sqrt (2*T) * gaussianQuantile 0 1 (u s y)) x)) ≤ 1)
    {r : ℝ} (hr : r ∈ Icc s t) (x : M) :
    Real.sqrt ((g r).inner x
      (gradientFun (g r) (fun y => Real.sqrt (2*(T+r-s)) * gaussianQuantile 0 1 (u r y)) x)
      (gradientFun (g r)
        (fun y => Real.sqrt (2*(T+r-s)) * gaussianQuantile 0 1 (u r y)) x)) ≤ 1 := by
  have hnonneg : 0 ≤ T + r - s := by linarith [hr.1]
  by_cases hpos : 0 < T + r - s
  · exact gaussian_inverse_gradient_le_one hg has htb hT u hu hi hforward hSR hinit hr hpos x
  · have hz : T + r - s = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
    simp only [hz, mul_zero, Real.sqrt_zero, zero_mul, gradientFun_const, map_zero]
    norm_num

end RicciFlow.Analysis.Heat.Evolving
