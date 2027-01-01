import IndexTheory.Analysis.TwoFormCurvatureCompactResolvent
import IndexTheory.Analysis.CompactSelfAdjointEigenbasis

/-! # Spectral decomposition of the shifted two-form curvature resolvent

The compact positive injective resolvent has a Hilbert eigenbasis on the actual
alternating L² space. This gives completed weak eigenvectors and finite
multiplicities; smoothness and identification with the Hodge Laplacian require
separate regularity and Weitzenböck results.
-/
noncomputable section
open Bundle Manifold Module.End
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M)

/-- The actual shifted curvature resolvent has strictly positive eigenvalues. -/
theorem twoFormCurvatureShiftedResolvent_eigenvalue_pos {μ : ℝ}
    (hμ : HasEigenvalue (twoFormCurvatureShiftedResolvent g).toLinearMap μ) : 0 < μ := by
  have hnonneg : 0 ≤ μ := eigenvalue_nonneg_of_nonneg hμ
    (fun f => twoFormCurvatureShiftedResolvent_inner_nonneg g f)
  have hne : μ ≠ 0 := by
    intro hz
    subst μ
    apply hμ
    change eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap 0 = ⊥
    rw [eigenspace_zero]
    exact LinearMap.ker_eq_bot.mpr (twoFormCurvatureShiftedResolvent_injective g)
  exact lt_of_le_of_ne hnonneg hne.symm

/-- Every eigenspace of the actual shifted resolvent has finite dimension. -/
theorem twoFormCurvatureShiftedResolvent_eigenspace_finiteDimensional (μ : ℝ) :
    FiniteDimensional ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ) := by
  by_cases hμ : μ = 0
  · subst μ
    rw [eigenspace_zero, LinearMap.ker_eq_bot.mpr
      (twoFormCurvatureShiftedResolvent_injective g)]
    infer_instance
  · exact ContinuousLinearMap.finite_dimensional_eigenspace (twoFormCurvatureShiftedResolvent_isCompactOperator g) μ hμ

/-- The actual alternating L² space has a Hilbert basis of shifted-resolvent eigenvectors. -/
def twoFormCurvatureShiftedResolventEigenbasis :
    HilbertBasis
      (Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
        Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)))
      ℝ (tensorL2AlternatingProjection g 2).range :=
  injectiveCompactSelfAdjointEigenbasis (twoFormCurvatureShiftedResolvent g)
    (twoFormCurvatureShiftedResolvent_isCompactOperator g)
    (twoFormCurvatureShiftedResolvent_isSelfAdjoint g)
    (twoFormCurvatureShiftedResolvent_injective g)

/-- The basis is tied to the actual resolvent and the eigenvalue recorded in its index. -/
theorem twoFormCurvatureShiftedResolventEigenbasis_apply
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    twoFormCurvatureShiftedResolvent g (twoFormCurvatureShiftedResolventEigenbasis g i) =
      (i.1 : ℝ) • twoFormCurvatureShiftedResolventEigenbasis g i :=
  injectiveCompactSelfAdjointEigenbasis_apply _ _ _ _ i

end IndexTheory.Analysis
