/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.ContractedBianchi

/-! # Scalar normalization of an isotropic Ricci tensor

The scalar is the actual metric trace of Ricci. The identity holds in every
finite dimension, including dimension zero; normalization corollaries retain
the dimension assumption explicitly.
-/

noncomputable section
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- At an isotropic Ricci point, actual scalar curvature is dimension times the
Ricci coefficient. No division or positive dimension is required. -/
theorem metricScalarAt_eq_finrank_mul_of_ricci_eq_smul
    (g : SmoothRiemannianMetric I M) (x : M) {c : ℝ}
    (hRic : ∀ v w : TangentSpace I x, ricciTensor g x v w = c * g.inner x v w) :
    metricScalarAt g x = (Module.finrank ℝ E : ℝ) * c := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  rw [metricScalar_eq_scal, scalarCurv_eq_orthonormal_trace g x b hb]
  calc
    _ = ∑ _i : Fin (Module.finrank ℝ E), c := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hRic]
      have hi : g.inner x (b i) (b i) = 1 := (hb i i).trans (ite_eq_left rfl)
      rw [hi, mul_one]
    _ = _ := by simp [nsmul_eq_mul]


/-- In dimension three, scalar normalization fixes the isotropic coefficient;
it is not additional free reference-model data. -/
theorem ricci_coefficient_eq_third_of_scalar_one
    (g : SmoothRiemannianMetric I M) (x : M) {c : ℝ}
    (hdim : Module.finrank ℝ E = 3) (hscalar : metricScalarAt g x = 1)
    (hRic : ∀ v w : TangentSpace I x, ricciTensor g x v w = c * g.inner x v w) :
    c = 1 / 3 := by
  have h := metricScalarAt_eq_finrank_mul_of_ricci_eq_smul g x hRic
  rw [hdim, hscalar] at h
  norm_num at h ⊢
  linarith

end DifferentialGeometry.Geometry.Curvature
