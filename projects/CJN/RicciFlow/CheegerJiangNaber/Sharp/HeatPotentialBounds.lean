/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.HeatPotential
import RicciFlow.CheegerJiangNaber.Heat.GaussianLower

/-! Actual gradient control for the heat potential used before the Poisson
correction, with parabolic radius dependence retained explicitly. -/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M}

/-- The actual squared gradient of 4sf has exactly the expected scale factor. -/
theorem PositiveHeatKernel.normGradSq_heatPotential (K : PositiveHeatKernel g)
    (n : ℕ) {s : ℝ} (hs : 0 < s) (x y : M) :
    normGradSqFun g (heatPotential n K.density s x) y =
      16 * s ^ 2 * normGradSqFun g (heatLogDensity n K.density s x) y := by
  have hf := K.heatLogDensity_smooth n hs x
  have hg : gradFun g (heatPotential n K.density s x) y =
      (4 * s) • gradFun g (heatLogDensity n K.density s x) y := by
    unfold heatPotential
    simpa only [zero_mul, add_zero, zero_smul] using
      gradFun_affine_two g (4 * s) 0 0 (hf.mdifferentiable (by simp) y)
        (hf.mdifferentiable (by simp) y)
  unfold normGradSqFun
  rw [hg]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- The Gaussian gradient estimate gives a radius-dependent but time-uniform
bound for the rescaled squared gradient divided by s. -/
theorem PositiveHeatKernel.normGradSq_heatPotential_le (K : PositiveHeatKernel g)
    (n : ℕ) {s C R : ℝ} (hs : 0 < s) {x y : M}
    (hy : y ∈ riemannianBallOf g x (R * Real.sqrt s))
    (hb : GaussianLogBoundsAt g n K.density C s x y) :
    normGradSqFun g (heatPotential n K.density s x) y ≤ 16 * s * (C + R ^ 2 / 2) := by
  have hd : (riemannianEDistOf g x y).toReal < R * Real.sqrt s :=
    ENNReal.toReal_lt_of_lt_ofReal hy
  have hd2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hd.le 2
  rw [mul_pow, Real.sq_sqrt hs.le] at hd2
  have hquot : (riemannianEDistOf g x y).toReal ^ 2 / (2 * s) ≤ R ^ 2 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * s)).mpr
    nlinarith only [hd2]
  have he := mul_le_mul_of_nonneg_left
    (hb.gradient.trans (add_le_add_right hquot C)) (by positivity : 0 ≤ 16 * s)
  rw [K.normGradSq_heatPotential n hs x y]
  nlinarith only [he]

end CheegerJiangNaber
