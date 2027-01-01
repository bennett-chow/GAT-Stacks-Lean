import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic.GraphNorm
import DifferentialGeometry.Analysis.Spectral.Intrinsic.CompactResolvent

/-! # Spectral H² realization of the rough tensor resolvent

The actual variational rough resolvent gains two orders in its spectral Sobolev
scale. The construction is tied to its L² realization and is an isometry for the
spectral H² norm. No chart regularity or smooth representative is asserted.
-/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

namespace IndexTheory.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

private theorem roughResolvent_coeff
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (hc : IsCompactOperator (tensorResolventL2 g r s))
    (f : TensorL2 r s g) (i : TensorEigenIdx g r s) :
    tensorL2Coeff hc (tensorResolventL2 g r s f) i =
      i.fst.val * tensorL2Coeff hc f i := by
  rw [tensorL2Coeff_eq_inner, ← tensorResolventL2_symm,
    tensorResolventHilbertEigenbasisSigma_ofCompact_isEigenvector,
    real_inner_smul_left, ← tensorL2Coeff_eq_inner]

private theorem roughResolvent_one_add_lambda_coeff
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (hc : IsCompactOperator (tensorResolventL2 g r s))
    (f : TensorL2 r s g) (i : TensorEigenIdx g r s) :
    tensorL2Coeff hc f i =
      (1 + TensorEigenIdx.lambda i) * tensorL2Coeff hc (tensorResolventL2 g r s f) i := by
  have hi : (1 + TensorEigenIdx.lambda i) * i.fst.val = 1 := by
    dsimp [TensorEigenIdx.lambda, tensorLaplacianEigenvalueOf]
    field_simp [i.fst.val_ne_zero]
    ring
  rw [roughResolvent_coeff, ← mul_assoc, hi, one_mul]

private def roughResolventH2Fun
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (hc : IsCompactOperator (tensorResolventL2 g r s))
    (f : TensorL2 r s g) : TensorHs g r s 2 where
  coeff i := tensorL2Coeff hc (tensorResolventL2 g r s f) i
  weighted_summable := by
    let u := (tensorHsZeroEquivL2 hc).symm (tensorResolventL2 g r s f)
    let z := (tensorHsZeroEquivL2 hc).symm f
    have hz : ∀ i : TensorEigenIdx g r s,
        z.coeff i = (1 + TensorEigenIdx.lambda i) * u.coeff i := by
      intro i
      simpa only [u, z, tensorHsZeroEquivL2_symm_coeff] using
        roughResolvent_one_add_lambda_coeff hc f i
    have hw := (SobolevScale.tensorHsAddTwoOfOneAddLambdaMul 0 u z hz).weighted_summable
    simpa only [zero_add, SobolevScale.tensorHsAddTwoOfOneAddLambdaMul_coeff,
      u, tensorHsZeroEquivL2_symm_coeff] using hw

private theorem roughResolventH2Fun_coeff
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (hc : IsCompactOperator (tensorResolventL2 g r s))
    (f : TensorL2 r s g) (i : TensorEigenIdx g r s) :
    (roughResolventH2Fun hc f).coeff i =
      tensorL2Coeff hc (tensorResolventL2 g r s f) i := rfl

private theorem roughResolventH2Fun_norm
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (hc : IsCompactOperator (tensorResolventL2 g r s)) (f : TensorL2 r s g) :
    ‖roughResolventH2Fun hc f‖ = ‖f‖ := by
  have hsq : ‖roughResolventH2Fun hc f‖ ^ 2 = ‖(tensorHsZeroEquivL2 hc).symm f‖ ^ 2 := by
    rw [TensorHs.norm_sq_eq_tsum, TensorHs.norm_sq_eq_tsum]
    apply tsum_congr
    intro i
    rw [roughResolventH2Fun_coeff, tensorHsZeroEquivL2_symm_coeff,
      tensorSobolevWeight_zero, one_mul, roughResolvent_one_add_lambda_coeff hc f i,
      tensorSobolevWeight, Real.rpow_two]
    ring
  rw [(tensorHsZeroEquivL2 hc).symm.norm_map] at hsq
  nlinarith [norm_nonneg (roughResolventH2Fun hc f), norm_nonneg f]

variable [NeZero (Module.finrank ℝ E)]
variable (g : SmoothRiemannianMetric I M) (r s : ℕ)

/-- The actual rough tensor resolvent, with values in spectral H². -/
def tensorResolventToH2 : TensorL2 r s g →L[ℝ] TensorHs g r s 2 :=
  let hc := DifferentialGeometry.Analysis.Spectral.tensorResolventL2_isCompactOperator g r s
  LinearMap.mkContinuous
    { toFun := roughResolventH2Fun hc
      map_add' := by
        intro f h
        ext i
        change tensorL2Coeff hc (tensorResolventL2 g r s (f + h)) i =
          tensorL2Coeff hc (tensorResolventL2 g r s f) i +
            tensorL2Coeff hc (tensorResolventL2 g r s h) i
        rw [map_add, tensorL2Coeff_add]
      map_smul' := by
        intro c f
        ext i
        change tensorL2Coeff hc (tensorResolventL2 g r s (c • f)) i =
          c * tensorL2Coeff hc (tensorResolventL2 g r s f) i
        rw [map_smul, tensorL2Coeff_smul] }
    1 (fun f => by
      change ‖roughResolventH2Fun hc f‖ ≤ 1 * ‖f‖
      rw [roughResolventH2Fun_norm, one_mul])

/-- The spectral H² lift has precisely the original variational L² realization. -/
theorem tensorResolventToH2_toL2_apply (f : TensorL2 r s g) :
    tensorHsToL2
        (DifferentialGeometry.Analysis.Spectral.tensorResolventL2_isCompactOperator g r s)
        (by norm_num : (0 : ℝ) ≤ 2) (tensorResolventToH2 g r s f) =
      tensorResolventL2 g r s f := by
  apply (tensorResolventHilbertEigenbasisSigma
    (DifferentialGeometry.Analysis.Spectral.tensorResolventL2_isCompactOperator g r s)).repr.injective
  ext i
  change tensorL2Coeff _ (tensorHsToL2 _ _ (tensorResolventToH2 g r s f)) i = _
  rw [tensorHsToL2_tensorL2Coeff]
  rfl

/-- The canonical spectral-to-L² inclusion commutes with the resolvent lift. -/
theorem tensorResolventToH2_toL2 :
    (tensorHsToL2
        (DifferentialGeometry.Analysis.Spectral.tensorResolventL2_isCompactOperator g r s)
        (by norm_num : (0 : ℝ) ≤ 2)).comp (tensorResolventToH2 g r s) =
      tensorResolventL2 g r s := by
  ext f
  exact tensorResolventToH2_toL2_apply g r s f

/-- The rough resolvent preserves the norm from L² to its spectral H² scale. -/
@[simp] theorem tensorResolventToH2_norm (f : TensorL2 r s g) :
    ‖tensorResolventToH2 g r s f‖ = ‖f‖ :=
  roughResolventH2Fun_norm _ f

end IndexTheory.Analysis
