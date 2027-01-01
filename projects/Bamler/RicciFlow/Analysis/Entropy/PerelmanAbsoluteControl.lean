/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.SlicePerelmanWeighted

/-! # Absolute Perelman density control by first-order terms and the Laplacian -/
set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Exact actual-density decomposition in terms of the Fisher density. -/
theorem slicePerelmanV_eq_fisher_sub_laplacian
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hp : ∀ x, 0 < u x) {τ : ℝ} (hτ : 0 < τ) (x : M) :
    slicePerelmanV g u τ x =
      τ * (g.inner x (gradientFun g u x) (gradientFun g u x) / u x +
        metricScalarAt g x * u x) +
      perelmanPotential (Module.finrank ℝ E) τ u x * u x -
      (Module.finrank ℝ E : ℝ) * u x - 2 * τ * laplacian (LeviCivita g) g u x := by
  rw [slicePerelmanV_eq_energy_sub_laplacian g hu hp hτ x]
  rw [potential_grad_sq g (Module.finrank ℝ E) hu hp hτ x]
  field_simp [(hp x).ne']
  ring

/-- Absolute control uses the same actual Fisher, entropy and Laplacian terms;
no estimate for the logarithmic Hessian is assumed. -/
theorem abs_slicePerelmanV_le
    (g : SmoothRiemannianMetric I M) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hp : ∀ x, 0 < u x) {τ : ℝ} (hτ : 0 < τ) (x : M) :
    |slicePerelmanV g u τ x| ≤
      τ * (g.inner x (gradientFun g u x) (gradientFun g u x) / u x) +
      τ * |metricScalarAt g x| * u x +
      |perelmanPotential (Module.finrank ℝ E) τ u x * u x| +
      (Module.finrank ℝ E : ℝ) * u x + 2 * τ * |laplacian (LeviCivita g) g u x| := by
  have hE : 0 ≤ g.inner x (gradientFun g u x) (gradientFun g u x) / u x :=
    div_nonneg (metric_inner_self_nonneg g x _) (hp x).le
  have hN : 0 ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  rw [slicePerelmanV_eq_fisher_sub_laplacian g hu hp hτ x]
  have he : τ * (g.inner x (gradientFun g u x) (gradientFun g u x) / u x +
      metricScalarAt g x * u x) =
      τ * (g.inner x (gradientFun g u x) (gradientFun g u x) / u x) +
        τ * metricScalarAt g x * u x := by ring
  rw [he]
  calc
    _ ≤ |τ * (g.inner x (gradientFun g u x) (gradientFun g u x) / u x)| +
        |τ * metricScalarAt g x * u x| +
        |perelmanPotential (Module.finrank ℝ E) τ u x * u x| +
        |(Module.finrank ℝ E : ℝ) * u x| +
        |2 * τ * laplacian (LeviCivita g) g u x| := by
      apply (abs_sub _ _).trans
      refine add_le_add ?_ le_rfl
      apply (abs_sub _ _).trans
      refine add_le_add ?_ le_rfl
      apply (abs_add_le _ _).trans
      exact add_le_add (abs_add_le _ _) le_rfl
    _ = _ := by
      rw [abs_of_nonneg (mul_nonneg hτ.le hE),
        abs_of_nonneg (mul_nonneg hN (hp x).le)]
      simp only [abs_mul, abs_of_pos hτ, abs_of_pos (hp x)]
      norm_num

end RicciFlow.Analysis.Entropy
