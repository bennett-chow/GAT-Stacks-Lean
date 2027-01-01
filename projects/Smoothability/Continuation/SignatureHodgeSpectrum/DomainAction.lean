import Continuation.SignatureHodgeRealization.Realization
import Continuation.SignatureHodgeSpectrum.Spectrum

/-! # Spectral action on the actual Hodge operator domain -/
noncomputable section
open Bundle Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace

namespace IndexTheory.Analysis

private theorem inverse_coefficient {μ c x y : ℝ} (hμ : μ ≠ 0)
    (h : μ * (x + c * y) = y) : x = (μ⁻¹ - c) * y := by
  have hi : x + c * y = μ⁻¹ * y := by
    calc
      x + c * y = (μ⁻¹ * μ) * (x + c * y) := by rw [inv_mul_cancel₀ hμ, one_mul]
      _ = μ⁻¹ * y := (mul_assoc _ _ _).trans (congrArg (fun z : ℝ => μ⁻¹ * z) h)
  calc
    x = (x + c * y) - c * y := by ring
    _ = μ⁻¹ * y - c * y := congrArg (fun z : ℝ => z - c * y) hi
    _ = (μ⁻¹ - c) * y := by ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M]

/-- On its full operator domain, the Hodge Laplacian multiplies each coefficient
by the eigenvalue determined by the actual shifted resolvent. -/
theorem hodgeLaplacianTwoFormL2_repr_apply
    (g : SmoothRiemannianMetric I M) (u : (hodgeLaplacianTwoFormL2 g).domain)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    (twoFormCurvatureShiftedResolventEigenbasis g).repr
        (hodgeLaplacianTwoFormL2 g u) i =
      ((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) *
        (twoFormCurvatureShiftedResolventEigenbasis g).repr
          (u : (tensorL2AlternatingProjection g 2).range) i := by
  have h := congrArg (fun v => (twoFormCurvatureShiftedResolventEigenbasis g).repr v i)
    (twoFormCurvatureShiftedResolvent_hodgeLaplacianTwoFormL2 g u)
  have hr := (twoFormCurvatureShiftedResolvent_repr_apply g
    (hodgeLaplacianTwoFormL2 g u +
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
        (u : (tensorL2AlternatingProjection g 2).range)) i).symm.trans h
  have hc : (twoFormCurvatureShiftedResolventEigenbasis g).repr
      (hodgeLaplacianTwoFormL2 g u +
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
          (u : (tensorL2AlternatingProjection g 2).range)) i =
      (twoFormCurvatureShiftedResolventEigenbasis g).repr (hodgeLaplacianTwoFormL2 g u) i +
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) *
          (twoFormCurvatureShiftedResolventEigenbasis g).repr
            (u : (tensorL2AlternatingProjection g 2).range) i := by
    simp only [map_add, map_smul, lp.coeFn_add, Pi.add_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  exact inverse_coefficient (ne_of_gt
    (twoFormCurvatureShiftedResolvent_eigenvalue_pos g i.1.property))
      ((congrArg (fun z : ℝ => (i.1 : ℝ) * z) hc).symm.trans hr)

/-- Every member of the actual resolvent eigenbasis lies in the Hodge operator domain. -/
theorem twoFormCurvatureShiftedResolventEigenbasis_mem_hodgeLaplacianTwoFormL2_domain
    (g : SmoothRiemannianMetric I M)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    twoFormCurvatureShiftedResolventEigenbasis g i ∈
      (hodgeLaplacianTwoFormL2 g).domain := by
  rw [hodgeLaplacianTwoFormL2_domain]
  refine ⟨(i.1 : ℝ)⁻¹ • twoFormCurvatureShiftedResolventEigenbasis g i, ?_⟩
  change twoFormCurvatureShiftedResolvent g
    ((i.1 : ℝ)⁻¹ • twoFormCurvatureShiftedResolventEigenbasis g i) = _
  calc
    _ = (i.1 : ℝ)⁻¹ • twoFormCurvatureShiftedResolvent g
        (twoFormCurvatureShiftedResolventEigenbasis g i) := map_smul _ _ _
    _ = (i.1 : ℝ)⁻¹ • ((i.1 : ℝ) • twoFormCurvatureShiftedResolventEigenbasis g i) :=
      congrArg (fun v => (i.1 : ℝ)⁻¹ • v)
        (twoFormCurvatureShiftedResolventEigenbasis_apply g i)
    _ = _ := inv_smul_smul₀ (ne_of_gt
      (twoFormCurvatureShiftedResolvent_eigenvalue_pos g i.1.property)) _

end IndexTheory.Analysis
