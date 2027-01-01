import IndexTheory.Analysis.TwoFormResolventEigenspaceEquiv
import IndexTheory.Analysis.TwoFormHeatSmoothing

/-! # Smooth representatives of the actual two-form Hilbert eigenbasis -/
noncomputable section
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [I.Boundaryless] [T2Space M]

/-- The unique smooth two-form representing a vector of the actual completed
resolvent Hilbert basis. It retains the original tensor L² normalization. -/
def hodgeTwoFormEigenform
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    DifferentialForm I M 2 :=
  ((hodgeTwoFormResolventEigenspaceEquiv g o
    (ne_of_gt (twoFormCurvatureShiftedResolvent_eigenvalue_pos g i.1.property))).symm
      ⟨twoFormCurvatureShiftedResolventEigenbasis g i,
        mem_eigenspace_iff.mpr (twoFormCurvatureShiftedResolventEigenbasis_apply g i)⟩ :
          DifferentialForm I M 2)

/-- Smooth realization preserves the original completed basis vector. -/
@[simp] theorem hodgeTwoFormEigenform_toL2
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    smoothFormToAlternatingL2 g 2 (hodgeTwoFormEigenform g o i) =
      twoFormCurvatureShiftedResolventEigenbasis g i :=
  hodgeTwoFormResolventEigenspaceEquiv_symm_toL2 g o _ _

/-- These representatives solve the actual differential Hodge eigen-equation. -/
theorem metricHodgeLaplacianTwoForm_eigenform
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    metricHodgeLaplacianTwoForm g o (hodgeTwoFormEigenform g o i) =
      ((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) •
        hodgeTwoFormEigenform g o i :=
  mem_eigenspace_iff.mp
    ((hodgeTwoFormResolventEigenspaceEquiv g o
      (ne_of_gt (twoFormCurvatureShiftedResolvent_eigenvalue_pos g i.1.property))).symm
        ⟨twoFormCurvatureShiftedResolventEigenbasis g i,
          mem_eigenspace_iff.mpr (twoFormCurvatureShiftedResolventEigenbasis_apply g i)⟩).property

/-- The tensor/exterior normalization factor in degree two is explicit:
twice the exterior L² pairing is the Kronecker pairing of the original basis. -/
theorem metricFormL2Inner_hodgeTwoFormEigenform
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (i j : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    2 * metricFormL2Inner g (hodgeTwoFormEigenform g o i) (hodgeTwoFormEigenform g o j) =
      if i = j then 1 else 0 := by
  classical
  have h := smoothFormToAlternatingL2_inner g (hodgeTwoFormEigenform g o i)
    (hodgeTwoFormEigenform g o j)
  rw [hodgeTwoFormEigenform_toL2, hodgeTwoFormEigenform_toL2] at h
  calc
    _ = ⟪twoFormCurvatureShiftedResolventEigenbasis g i,
        twoFormCurvatureShiftedResolventEigenbasis g j⟫_ℝ := by simpa using h.symm
    _ = _ := orthonormal_iff_ite.mp (twoFormCurvatureShiftedResolventEigenbasis g).orthonormal i j

/-- The smooth heat evolution of an actual basis vector is its smooth
representative multiplied by the corresponding heat weight. -/
theorem smoothTwoFormHeatSemigroup_eigenbasis
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 < t)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    smoothTwoFormHeatSemigroup g o t ht (twoFormCurvatureShiftedResolventEigenbasis g i) =
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) •
        hodgeTwoFormEigenform g o i := by
  apply smoothFormToAlternatingL2_injective g 2
  rw [smoothTwoFormHeatSemigroup_toL2, map_smul, hodgeTwoFormEigenform_toL2]
  exact twoFormHeatSemigroup_apply_basis g o ht.le i

end IndexTheory.Analysis
