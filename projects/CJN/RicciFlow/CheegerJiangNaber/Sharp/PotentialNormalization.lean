/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.ScalarDefect

/-! Adding one quarter of the mean scalar defect centers that defect exactly,
while leaving the full corrected Hessian-Ricci energy unchanged. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ProbabilityTheory

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Integral.Measure
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Shift a potential by one quarter of its chosen scalar-defect mean. -/
def normalizedPotential (h : M → ℝ) (c : ℝ) (y : M) : ℝ := h y + c / 4

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Constant normalization preserves smoothness. -/
theorem normalizedPotential_smooth {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (c : ℝ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (normalizedPotential h c) :=
  hh.add contMDiff_const

omit [I.Boundaryless] [T2Space M] in
/-- The actual gradient is unchanged by normalization. -/
theorem grad_normalizedPotential (g : SmoothRiemannianMetric I M)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (c : ℝ) (y : M) :
    gradFun g (normalizedPotential h c) y = gradFun g h y := by
  unfold normalizedPotential
  simpa only [one_mul, zero_mul, add_zero, one_smul, zero_smul] using
    gradFun_affine_two g 1 0 (c / 4) (hh.mdifferentiable (by simp) y)
      (hh.mdifferentiable (by simp) y)

/-- The actual tensor Hessian is unchanged by normalization. -/
theorem hess_normalizedPotential (g : SmoothRiemannianMetric I M)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (c : ℝ) (y : M) :
    hessTensorAt g (normalizedPotential h c) y = hessTensorAt g h y := by
  unfold normalizedPotential
  simpa only [one_mul, zero_mul, add_zero, one_smul, zero_smul] using
    hessTensorAt_affine_two g 1 0 (c / 4) hh hh y

omit [I.Boundaryless] [T2Space M] in
/-- The scalar defect is shifted by exactly the chosen mean, with its sign
and factor fixed by the source's normalization. -/
theorem squaredDistanceDefect_normalizedPotential (g : SmoothRiemannianMetric I M)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (c : ℝ) (y : M) :
    squaredDistanceDefect g (normalizedPotential h c) y = squaredDistanceDefect g h y - c := by
  unfold squaredDistanceDefect normGradSqFun
  rw [grad_normalizedPotential g hh c y]
  unfold normalizedPotential
  ring

/-- Every term of the full sharp Poisson energy is preserved exactly. -/
theorem sharpPoissonEnergy_normalizedPotential (g : SmoothRiemannianMetric I M)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (n : ℕ) (δ c : ℝ) (y : M) :
    sharpPoissonEnergy g n δ (normalizedPotential h c) y = sharpPoissonEnergy g n δ h y := by
  unfold sharpPoissonEnergy
  rw [grad_normalizedPotential g hh c y, hess_normalizedPotential g hh c y]

end CheegerJiangNaber
