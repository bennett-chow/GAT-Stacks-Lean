import Continuation.SignatureSmoothRoughScale.SmoothRange
import Continuation.SignatureRoughSobolev.H2

/-! All smooth covariant tensors belong to the actual rough spectral scale at every real order. -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff RealInnerProductSpace
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
variable (g : SmoothRiemannianMetric I M) (k : ℕ)

omit [BoundarylessManifold I M] in
private theorem one_add_rate_mul_val (i : TensorEigenIdx g 0 k) :
    (1 + TensorEigenIdx.lambda i) * i.1.val = 1 := by
  dsimp only [TensorEigenIdx.lambda, tensorLaplacianEigenvalueOf]
  field_simp [i.1.val_ne_zero]
  ring

private theorem smooth_preimage_coeff (S T : SmoothCcTensor g 0 k)
    (h : tensorResolventL2 g 0 k (SmoothCcTensor.toL2 T) = SmoothCcTensor.toL2 S)
    (i : TensorEigenIdx g 0 k) :
    let hc := tensorResolventL2_covariant_isCompactOperator g k
    tensorL2Coeff hc (SmoothCcTensor.toL2 T) i =
      (1 + TensorEigenIdx.lambda i) * tensorL2Coeff hc (SmoothCcTensor.toL2 S) i := by
  dsimp only
  rw [← h, tensorL2Coeff_eq_inner, tensorL2Coeff_eq_inner, ← tensorResolventL2_symm,
    tensorResolventHilbertEigenbasisSigma_ofCompact_isEigenvector, real_inner_smul_left,
    ← mul_assoc, one_add_rate_mul_val, one_mul]

private theorem even_weight_summable (n : ℕ) (S : SmoothCcTensor g 0 k) :
    let hc := tensorResolventL2_covariant_isCompactOperator g k
    Summable fun i => tensorSobolevWeight i (2 * (n : ℝ)) *
      tensorL2Coeff hc (SmoothCcTensor.toL2 S) i ^ 2 := by
  induction n generalizing S with
  | zero =>
    simpa only [Nat.cast_zero, mul_zero, tensorSobolevWeight_zero, one_mul] using
      tensorL2Coeff_summable_sq (tensorResolventL2_covariant_isCompactOperator g k)
        (SmoothCcTensor.toL2 S)
  | succ n ih =>
    obtain ⟨T, hT⟩ := exists_smooth_tensorResolventL2_preimage g k S
    refine (ih T).congr fun i => ?_
    rw [smooth_preimage_coeff g k S T hT, mul_pow, ← mul_assoc]
    simp only [tensorSobolevWeight, Nat.cast_succ]
    rw [show (2 : ℝ) * (n + 1) = 2 * n + 2 by ring,
      Real.rpow_add (lt_of_lt_of_le zero_lt_one (one_le_one_add_lambda i)), Real.rpow_two]

/-- Decay of the original rough spectral coefficients of a smooth ordered covariant tensor
in every real Sobolev order. No regularity assumption on the eigenvectors enters the proof. -/
theorem smoothCovariantTensor_weighted_summable (σ : ℝ) (S : SmoothCcTensor g 0 k) :
    let hc := tensorResolventL2_covariant_isCompactOperator g k
    Summable fun i => tensorSobolevWeight i σ * tensorL2Coeff hc (SmoothCcTensor.toL2 S) i ^ 2 := by
  obtain ⟨n, hn⟩ := exists_nat_ge σ
  have hn' : σ ≤ 2 * (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (tensorSobolevWeight_nonneg i σ)
    (sq_nonneg _)) _ (even_weight_summable g k n S)
  intro i
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_lambda i) hn') (sq_nonneg _)

/-- The original coefficient realization of smooth covariant data at any spectral order. -/
def smoothCovariantTensorHs (σ : ℝ) (S : SmoothCcTensor g 0 k) : TensorHs g 0 k σ where
  coeff := tensorL2Coeff (tensorResolventL2_covariant_isCompactOperator g k) (SmoothCcTensor.toL2 S)
  weighted_summable := smoothCovariantTensor_weighted_summable g k σ S

/-- At every nonnegative order the realization recovers the same original smooth tensor in L². -/
theorem smoothCovariantTensorHs_toL2 {σ : ℝ} (hσ : 0 ≤ σ) (S : SmoothCcTensor g 0 k) :
    tensorHsToL2 (tensorResolventL2_covariant_isCompactOperator g k) hσ
        (smoothCovariantTensorHs g k σ S) = SmoothCcTensor.toL2 S := by
  let hc := tensorResolventL2_covariant_isCompactOperator g k
  apply (tensorResolventHilbertEigenbasisSigma hc).repr.injective
  ext i
  change tensorL2Coeff hc _ i = tensorL2Coeff hc _ i
  rw [tensorHsToL2_tensorL2Coeff]
  rfl

end IndexTheory.Analysis
