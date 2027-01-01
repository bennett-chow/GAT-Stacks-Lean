import IndexTheory.Analysis.TwoFormCurvatureSpectrum
import IndexTheory.Analysis.HodgeSobolevEnergy
import DifferentialGeometry.Analysis.Parabolic.AbstractSemigroup.Spectral.SemigroupContinuity

/-! # The spectral heat semigroup on alternating L² two-forms

The actual compact shifted curvature resolvent supplies the Hilbert eigenbasis.
Completed Hodge energy makes the inverse eigenvalues minus the canonical shift
nonnegative. The bundled semigroup includes contraction and strong continuity;
the public coefficient laws fix its action on the actual alternating L² space.
-/
noncomputable section
open Bundle Manifold Module.End
open scoped Manifold ContDiff
open DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

/-- The contraction semigroup determined by the actual two-form resolvent. -/
def twoFormHeatSemigroup : BoundedC0Semigroup (tensorL2AlternatingProjection g 2).range :=
  let b := twoFormCurvatureShiftedResolventEigenbasis g
  let rate := fun i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)) =>
    (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)
  let hrate : ∀ i, 0 ≤ rate i := fun i =>
    twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg g o i.1.property
  { toFun := abstractSpectralSemigroup b hrate
    apply_zero := abstractSpectralSemigroup_apply_zero b hrate
    apply_add := fun _ _ ht hs => abstractSpectralSemigroup_apply_add b hrate ht hs
    opNorm_le_one := fun t _ => abstractSpectralSemigroup_opNorm_le_one b hrate t
    continuousOn_apply := abstractSpectralSemigroup_continuousOn b hrate }

/-- Every actual spectral coefficient evolves by its nonnegative heat rate. -/
theorem twoFormHeatSemigroup_repr_apply {t : ℝ} (ht : 0 ≤ t)
    (f : (tensorL2AlternatingProjection g 2).range)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    (twoFormCurvatureShiftedResolventEigenbasis g).repr (twoFormHeatSemigroup g o t f) i =
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
        (twoFormCurvatureShiftedResolventEigenbasis g).repr f i := by
  exact abstractSpectralSemigroup_repr_apply (twoFormCurvatureShiftedResolventEigenbasis g)
    (lam := fun j => (j.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))
    (fun j => twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg
      g o j.1.property) ht f i

/-- The semigroup acts exponentially on the actual resolvent eigenbasis. -/
theorem twoFormHeatSemigroup_apply_basis {t : ℝ} (ht : 0 ≤ t)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    twoFormHeatSemigroup g o t (twoFormCurvatureShiftedResolventEigenbasis g i) =
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) •
        twoFormCurvatureShiftedResolventEigenbasis g i := by
  exact abstractSpectralSemigroup_apply_basis (twoFormCurvatureShiftedResolventEigenbasis g)
    (lam := fun j => (j.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))
    (fun j => twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg
      g o j.1.property) ht i

end IndexTheory.Analysis
