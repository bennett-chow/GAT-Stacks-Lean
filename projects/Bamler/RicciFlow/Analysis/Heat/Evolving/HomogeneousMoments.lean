/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ScaledPolynomialMoments

/-! # Parabolically homogeneous polynomial moment estimates

The relation `n + 2 = 2 * k` makes the weighted higher moment dimensionless
when the observable has the dimension of length. The kernel is unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every lower moment has its expected radius power under a dimensionless
weighted higher-moment budget. No rescaled metric or kernel is introduced. -/
theorem integral_abs_pow_le_of_homogeneous_weighted_moment
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s d T L A r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdT : d < T) (hTb : T ≤ b)
    (p : M) (u : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc s d ×ˢ univ))
    (m n k : ℕ) (hmn : m ≤ n) (hnk : n + 2 = 2 * k)
    (hL : T - s ≤ L * r ^ 2) (hr : 0 < r)
    (hA : (∫ t in s..d, ∫ x, (T - t)⁻¹ ^ k * |u t x| ^ n
      ∂conjugateKernelMeasure g K T p t) ≤ A) :
    (∫ t in s..d, ∫ x, |u t x| ^ m ∂conjugateKernelMeasure g K T p t) ≤
      r ^ (m + 2) * (L + L ^ k * A) := by
  have hb := integral_abs_pow_le_of_scaled_weighted_higher_moment hK hg has hsd hdT hTb
    p u hu m n k hmn hL hr hA
  have hlen : d - s ≤ L * r ^ 2 := (sub_le_sub_right hdT.le s).trans hL
  have hscale : (L * r ^ 2) ^ k * ((r ^ n)⁻¹ * A) = r ^ 2 * L ^ k * A := by
    rw [mul_pow, ← pow_mul, ← hnk, pow_add]
    field_simp
  apply hb.trans
  calc
    _ ≤ r ^ m * (L * r ^ 2 + (L * r ^ 2) ^ k * ((r ^ n)⁻¹ * A)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hlen _) (pow_nonneg hr.le m)
    _ = _ := by rw [hscale, pow_add]; ring

end RicciFlow.Analysis.Heat.Evolving
