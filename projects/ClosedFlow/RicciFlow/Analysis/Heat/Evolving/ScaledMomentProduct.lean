/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.WeightedFluctuation

/-! # Product interpolation after reciprocal normalization of observables -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Normalize the two observables reciprocally while leaving their product,
metric and kernel unchanged. This exposes the scale of all moment terms. -/
theorem moment_product_time_integrable_and_le_scaled
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (q w : ℝ → M → ℝ)
    (hq : ContinuousOn (Function.uncurry q) (Icc s d ×ˢ univ))
    (hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ)) (hr : 0 < r) :
    let ν := fun t => conjugateKernelMeasure g K T p t
    let F := fun t => ∫ x, |q t x| * |w t x| ∂ν t
    IntegrableOn F (Icc s d) ∧
      (∫ t in s..d, F t) ≤ Real.sqrt (r * ∫ t in s..d, ∫ x, |q t x| ∂ν t) *
        Real.sqrt ((r ^ 2 * (∫ t in s..d, ∫ x, q t x ^ 2 ∂ν t) +
          (∫ t in s..d, ∫ x, w t x ^ 4 ∂ν t) / r ^ 4) / 2) := by
  let ν := fun t => conjugateKernelMeasure g K T p t
  let q' := fun t x => r * q t x
  let w' := fun t x => w t x / r
  have hqc : ContinuousOn (Function.uncurry q') (Icc s d ×ˢ univ) := by
    intro z hz
    exact (hq z hz).const_mul r
  have hwc : ContinuousOn (Function.uncurry w') (Icc s d ×ˢ univ) := by
    intro z hz
    exact (hw z hz).div_const r
  obtain ⟨hi, hb⟩ := moment_product_time_integrable_and_le hK hg has hsd hdT hTb p q' w' hqc hwc
  have heq (t : ℝ) : (∫ x, |q' t x| * |w' t x| ∂ν t) =
      ∫ x, |q t x| * |w t x| ∂ν t := by
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [q', w']
    rw [abs_mul, abs_div, abs_of_pos hr]
    field_simp
  refine ⟨hi.congr (Eventually.of_forall heq), ?_⟩
  change (∫ t in s..d, ∫ x, |q' t x| * |w' t x| ∂ν t) ≤ _ at hb
  simp_rw [heq] at hb
  simpa only [q', w', abs_mul, abs_of_pos hr, mul_pow, div_pow,
    integral_const_mul, integral_div, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div] using hb

end RicciFlow.Analysis.Heat.Evolving
