import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic.FractionalPower
import DifferentialGeometry.Analysis.Spectral.Intrinsic.CompactResolvent

/-! # The rough resolvent on every spectral Sobolev level

The existing fractional-power isometry from order σ to order σ+2 realizes the
actual variational rough resolvent on L². No new spectral operator is introduced.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

private theorem tensorSobolevWeight_neg_one
    {g : SmoothRiemannianMetric I M} {r s : ℕ} (i : TensorEigenIdx g r s) :
    tensorSobolevWeight i (-1) = i.1.val := by
  rw [tensorSobolevWeight, Real.rpow_neg_one]
  dsimp [TensorEigenIdx.lambda, tensorLaplacianEigenvalueOf]
  have hi : 1 + (1 - i.1.val) / i.1.val = i.1.val⁻¹ := by
    field_simp [i.1.val_ne_zero]
    ring
  rw [hi, inv_inv]

private theorem rough_resolvent_coeff
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (hc : IsCompactOperator (tensorResolventL2 g r s))
    (f : TensorL2 r s g) (i : TensorEigenIdx g r s) :
    tensorL2Coeff hc (tensorResolventL2 g r s f) i =
      i.1.val * tensorL2Coeff hc f i := by
  rw [tensorL2Coeff_eq_inner, ← tensorResolventL2_symm,
    tensorResolventHilbertEigenbasisSigma_ofCompact_isEigenvector,
    real_inner_smul_left, ← tensorL2Coeff_eq_inner]

variable [NeZero (Module.finrank ℝ E)]

/-- The existing two-order fractional-power isometry realizes the actual rough
resolvent on L² at every nonnegative spectral Sobolev order. -/
theorem tensorHsEquivOfFractionalPower_addTwo_toL2_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) {σ : ℝ} (hσ : 0 ≤ σ)
    (f : TensorHs g r s σ) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator g r s) (by linarith : 0 ≤ σ + 2)
        (tensorHsEquivOfFractionalPower σ (σ + 2) f) =
      tensorResolventL2 g r s
        (tensorHsToL2 (tensorResolventL2_isCompactOperator g r s) hσ f) := by
  apply (tensorResolventHilbertEigenbasisSigma
    (tensorResolventL2_isCompactOperator g r s)).repr.injective
  ext i
  change tensorL2Coeff _ (tensorHsToL2 _ _ _) i =
    tensorL2Coeff _ (tensorResolventL2 g r s _) i
  rw [tensorHsToL2_tensorL2Coeff, tensorHsEquivOfFractionalPower_coeff,
    rough_resolvent_coeff, tensorHsToL2_tensorL2Coeff]
  rw [show (σ - (σ + 2)) / 2 = -1 by ring, tensorSobolevWeight_neg_one]

/-- The fractional-power gain and actual L² resolvent form the canonical
commuting square between Sobolev levels. -/
theorem tensorHsEquivOfFractionalPower_addTwo_toL2
    (g : SmoothRiemannianMetric I M) (r s : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    (tensorHsToL2 (tensorResolventL2_isCompactOperator g r s)
        (by linarith : 0 ≤ σ + 2)).comp
        (tensorHsEquivOfFractionalPower (g := g) (r := r) (s := s)
          σ (σ + 2)).toContinuousLinearEquiv.toContinuousLinearMap =
      (tensorResolventL2 g r s).comp
        (tensorHsToL2 (tensorResolventL2_isCompactOperator g r s) hσ) := by
  ext f
  exact tensorHsEquivOfFractionalPower_addTwo_toL2_apply g r s hσ f

end IndexTheory.Analysis
