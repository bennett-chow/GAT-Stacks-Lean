/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Heat.LogBounds

/-! A uniform heat-density lower bound on a ball of radius R sqrt(t). -/

noncomputable section
open Manifold
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry

/-- The spatially uniform Gaussian lower coefficient on the parabolic ball. -/
def gaussianLowerCoefficient (n : ℕ) (C R : ℝ) : ℝ :=
  (4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-C - R ^ 2 / 2)

/-- The coefficient is strictly positive for every finite parameter. -/
theorem gaussianLowerCoefficient_pos (n : ℕ) (C R : ℝ) :
    0 < gaussianLowerCoefficient n C R := by
  unfold gaussianLowerCoefficient
  positivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M}

/-- The upper logarithmic Gaussian estimate gives a lower density bound
uniform over the actual radius-R sqrt(t) ball. -/
theorem PositiveHeatKernel.density_lower_on_parabolicBall (K : PositiveHeatKernel g)
    (n : ℕ) {C R t : ℝ} (ht : 0 < t) {x y : M}
    (hy : y ∈ riemannianBallOf g x (R * Real.sqrt t))
    (hb : GaussianLogBoundsAt g n K.density C t x y) :
    gaussianLowerCoefficient n C R * t ^ (-(n : ℝ) / 2) ≤ K.density t x y := by
  have hd : (riemannianEDistOf g x y).toReal < R * Real.sqrt t :=
    ENNReal.toReal_lt_of_lt_ofReal hy
  have hd2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hd.le 2
  rw [mul_pow, Real.sq_sqrt ht.le] at hd2
  have hquot : (riemannianEDistOf g x y).toReal ^ 2 / (2 * t) ≤ R ^ 2 / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * t)).mpr
    nlinarith only [hd2]
  have hf : heatLogDensity n K.density t x y ≤ C + R ^ 2 / 2 :=
    hb.upper.trans (add_le_add_right hquot C)
  rw [K.density_eq_gaussian_normalization n ht x y,
    Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) ht.le]
  unfold gaussianLowerCoefficient
  calc
    _ = ((4 * Real.pi) ^ (-(n : ℝ) / 2) * t ^ (-(n : ℝ) / 2)) *
        Real.exp (-C - R ^ 2 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) (by positivity)

end CheegerJiangNaber
